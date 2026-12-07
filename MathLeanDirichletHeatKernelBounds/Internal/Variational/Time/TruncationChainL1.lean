/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NegativeChainL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.LevelChainL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChainL1

/-! Positive, negative and level tests for paths with an L¹ pivot forcing.
The pivot maps are genuine L² contractions; the energy maps require only the
proved full-energy continuity and bounds on individual values. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology Interval InnerProductSpace

private theorem positivePartL2_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} : positivePartL2 (0 : Lp ℝ 2 μ) = 0 :=
  Lp.lipschitzWith_pos_part.compLp_zero (max_eq_right le_rfl)

private theorem negativePartGradientL2_lipschitz {α : Type*} [MeasurableSpace α]
    {μ : Measure α} : LipschitzWith 1 (fun u : Lp ℝ 2 μ => -Lp.negPart u) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [Lp.negPart, positivePartL2, dist_neg_neg, one_mul] using
    positivePartL2_lipschitz.dist_le_mul (-u) (-v)

private theorem negativePartGradientL2_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} : -(Lp.negPart (0 : Lp ℝ 2 μ)) = 0 := by
  change -(positivePartL2 (-(0 : Lp ℝ 2 μ))) = 0
  rw [neg_zero, positivePartL2_zero, neg_zero]

private theorem levelPositivePartL2_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {k : ℝ} (hk : 0 ≤ k) :
    levelPositivePartL2 hk (0 : Lp ℝ 2 μ) = 0 :=
  (levelPositivePart_lipschitz k).compLp_zero (levelPositivePart_zero hk)

private theorem inclusion_bound_of_continuous_trace {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (a b : ℝ)
    (u : Lp V 2 (volume.restrict (Ioo a b))) (h : ℝ → H)
    (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)] (fun t => Q (u t))) :
    ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖Q (u t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  refine ⟨M, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [← ht]
  exact hM _ ⟨t, Ioo_subset_Icc_self htI, rfl⟩

/-- Positive-part testing for an actual L²-dual plus L¹-pivot derivative.
The genuine continuous trace determines both endpoint values. -/
theorem energy_positivePart_chain_rule_l1H {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (a b : ℝ) (hab : a < b)
    (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD) a b u g k)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun τ => (energyTriple hd s hs0 hs1 D hD).inclusion (u τ)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ τ in r..t, g τ (HsZero.positivePart s D (u τ)) +
      ⟪k τ, positivePartL2 (h τ)⟫_ℝ) =
      (1 / 2 : ℝ) * ‖positivePartL2 (h t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖positivePartL2 (h r)‖ ^ 2 := by
  let T := energyTriple hd s hs0 hs1 D hD
  have hbnd := inclusion_bound_of_continuous_trace T.inclusion a b u h hc hae
  let M : ℝ := Classical.choose hbnd
  have hM := Classical.choose_spec hbnd
  exact energy_potential_chain_rule_l1H T (HsZero.positivePart s D)
    (hsZero_positivePart_continuous s D) (hsZero_positivePart_norm_le s D)
    positivePartL2 positivePartL2_lipschitz positivePartL2_zero positivePartPotential
    contDiff_positivePartPotential.continuous hasFDerivAt_positivePartPotential
    (energyTriple_inclusion_positivePart hd s hs0 hs1 D hD)
    a b hab u g k hk hw M hM h hc hae r t hr ht hrt

/-- The negative-part identity retains the negative sign of both the dual
and L¹-pivot pairings. No pivot derivative of the original path is assumed. -/
theorem energy_negativePart_chain_rule_l1H {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (a b : ℝ) (hab : a < b)
    (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD) a b u g k)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun τ => (energyTriple hd s hs0 hs1 D hD).inclusion (u τ)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    -(∫ τ in r..t, g τ (HsZero.negativePart s D (u τ)) +
      ⟪k τ, Lp.negPart (h τ)⟫_ℝ) =
      (1 / 2 : ℝ) * ‖Lp.negPart (h t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖Lp.negPart (h r)‖ ^ 2 := by
  let T := energyTriple hd s hs0 hs1 D hD
  have hbnd := inclusion_bound_of_continuous_trace T.inclusion a b u h hc hae
  let M : ℝ := Classical.choose hbnd
  have hM := Classical.choose_spec hbnd
  have hbound (v : HsZero d s D) : ‖-HsZero.negativePart s D v‖ ≤ ‖v‖ :=
    (norm_neg _).trans_le (hsZero_negativePart_norm_le s D v)
  have hcompat (v : HsZero d s D) :
      T.inclusion (-HsZero.negativePart s D v) = -Lp.negPart (T.inclusion v) :=
    (T.inclusion.map_neg _).trans
      (congrArg Neg.neg (energyTriple_inclusion_negativePart hd s hs0 hs1 D hD v))
  have hgrad (x : Lp ℝ 2 (volume.restrict D)) :
      HasFDerivAt negativePartPotential (innerSL ℝ (-Lp.negPart x)) x := by
    simpa only [map_neg] using hasFDerivAt_negativePartPotential x
  have hi := energy_potential_chain_rule_l1H T (fun v => -HsZero.negativePart s D v)
    (hsZero_negativePart_continuous s D).neg hbound
    (fun x => -Lp.negPart x) negativePartGradientL2_lipschitz
    negativePartGradientL2_zero negativePartPotential
    contDiff_negativePartPotential.continuous hgrad hcompat
    a b hab u g k hk hw M hM h hc hae r t hr ht hrt
  simpa only [map_neg, inner_neg_right, ← neg_add, intervalIntegral.integral_neg,
    negativePartPotential_eq_norm] using hi

/-- Nonnegative level testing uses a zero-preserving scalar map, so no
constant nonzero function on the whole space is inserted into L². -/
theorem energy_levelPositivePart_chain_rule_l1H {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a b : ℝ) (hab : a < b)
    (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD) a b u g k)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun τ => (energyTriple hd s hs0 hs1 D hD).inclusion (u τ)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ τ in r..t, g τ (HsZero.levelPositivePart s D (u τ) hℓ) +
      ⟪k τ, levelPositivePartL2 hℓ (h τ)⟫_ℝ) =
      (1 / 2 : ℝ) * ‖levelPositivePartL2 hℓ (h t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖levelPositivePartL2 hℓ (h r)‖ ^ 2 := by
  let T := energyTriple hd s hs0 hs1 D hD
  have hbnd := inclusion_bound_of_continuous_trace T.inclusion a b u h hc hae
  let M : ℝ := Classical.choose hbnd
  have hM := Classical.choose_spec hbnd
  exact energy_potential_chain_rule_l1H T
    (fun v => HsZero.levelPositivePart s D v hℓ)
    (hsZero_levelPositivePart_continuous s D hℓ) (hsZero_levelPositivePart_norm_le s D hℓ)
    (levelPositivePartL2 hℓ) (levelPositivePartL2_lipschitz hℓ)
    (levelPositivePartL2_zero hℓ) (levelPositivePartPotential hℓ)
    (contDiff_levelPositivePartPotential hℓ).continuous
    (hasFDerivAt_levelPositivePartPotential hℓ)
    (energyTriple_inclusion_levelPositivePart hd s hs0 hs1 D hD hℓ)
    a b hab u g k hk hw M hM h hc hae r t hr ht hrt

end MathLeanDirichletHeatKernelBounds.Internal.Variational
