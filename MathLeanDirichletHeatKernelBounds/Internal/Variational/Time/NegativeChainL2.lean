/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChainL2

/-! Negative-part testing applies the proved reflected potential to the actual
energy path and its continuous trace. The sign of the dual pairing is retained. This remains
the L²-dual, zero-exterior substep of the nonlinear testing contract. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology Interval InnerProductSpace

/-- Negation preserves the actual distributional energy derivative. -/
theorem HasEnergyTimeDerivative.neg {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ)
    {u : Lp V 2 (volume.restrict I)}
    {g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)}
    (hw : HasEnergyTimeDerivative T I u g) :
    HasEnergyTimeDerivative T I (-u) (-g) := by
  simpa only [neg_one_smul] using hw.smul T I (-1)

/-- At each trace time the canonical representative respects reflection. -/
theorem energyTraceRep_neg {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (p : energyTimeSubmodule T a b) (t : ℝ) (ht : t ∈ Icc a b) :
    energyTraceRep T a b hab (-p) t = -energyTraceRep T a b hab p t :=
  (energyTraceAtLinear T a b hab t ht).map_neg p

/-- The genuine negative-part spatial map is continuous in the full energy norm. -/
theorem hsZero_negativePart_continuous {d : ℕ} (s : ℝ) (D : Set (Space d)) :
    Continuous (HsZero.negativePart s D) := by
  change Continuous (fun v : HsZero d s D => HsZero.comp_lipschitz s D v
    negativePart_lipschitz (by simp only [negativePart, neg_zero, max_self]))
  exact hsZero_comp_lipschitz_continuous s D negativePart_lipschitz
    (by simp only [negativePart, neg_zero, max_self])

/-- The negative part decreases the norm of each energy element. -/
theorem hsZero_negativePart_norm_le {d : ℕ} (s : ℝ) (D : Set (Space d))
    (v : HsZero d s D) : ‖HsZero.negativePart s D v‖ ≤ ‖v‖ :=
  hsZero_comp_lipschitz_norm_le s D negativePart_lipschitz
    (by simp only [negativePart, neg_zero, max_self]) v

/-- Restriction identifies the actual negative part with the domain L² map. -/
theorem hsZero_toL2Domain_negativePart {d : ℕ} (s : ℝ) (D : Set (Space d))
    (v : HsZero d s D) :
    HsZero.toL2Domain s D (HsZero.negativePart s D v) =
      Lp.negPart (HsZero.toL2Domain s D v) := by
  apply Lp.ext
  have hp := LpToLpRestrictCLM_coeFn ℝ D
    (Hs.toL2 s (HsZero.negativePart s D v : Hs d s))
  have hv := LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
  have hn : (Hs.toL2 s (HsZero.negativePart s D v : Hs d s) : Space d → ℝ)
      =ᵐ[volume] negativePart ∘ (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    HsZero.comp_lipschitz_ae s D v negativePart_lipschitz
      (by simp only [negativePart, neg_zero, max_self])
  have hmax : (fun x => max (-(HsZero.toL2Domain s D v x)) 0)
      =ᵐ[volume.restrict D]
      (fun x => negativePart (Hs.toL2 s (v : Hs d s) x)) := by
    filter_upwards [hv] with x hx
    exact congrArg (fun a : ℝ => max (-a) 0) hx
  have hneg : (Lp.negPart (HsZero.toL2Domain s D v) : Space d → ℝ)
      =ᵐ[volume.restrict D] (fun x => max (-(HsZero.toL2Domain s D v x)) 0) :=
    Lp.coeFn_negPart_eq_max (HsZero.toL2Domain s D v)
  exact (hp.trans (ae_restrict_of_ae hn)).trans (hneg.trans hmax).symm

/-- Compatibility of the actual negative-part energy test and pivot. -/
theorem energyTriple_inclusion_negativePart {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (v : HsZero d s D) :
    (energyTriple hd s hs0 hs1 D hD).inclusion (HsZero.negativePart s D v) =
      Lp.negPart ((energyTriple hd s hs0 hs1 D hD).inclusion v) :=
  (energyTriple_inclusion_apply hd s hs0 hs1 D hD (HsZero.negativePart s D v)).trans
    ((hsZero_toL2Domain_negativePart s D v).trans
      (congrArg Lp.negPart (energyTriple_inclusion_apply hd s hs0 hs1 D hD v).symm))

/-- The negative-part dual pairing is integrable in its actual energy norm. -/
theorem energy_negativePart_pair_integrable {d : ℕ} (s : ℝ) (D : Set (Space d))
    {μ : Measure ℝ} (u : Lp (HsZero d s D) 2 μ)
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ) :
    Integrable (fun t => g t (HsZero.negativePart s D (u t))) μ :=
  normDecreasingComposition_pair_integrable (HsZero.negativePart s D)
    (hsZero_negativePart_continuous s D) (hsZero_negativePart_norm_le s D) u g

private theorem negative_potential_gradient {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u : Lp ℝ 2 μ) :
    HasFDerivAt negativePartPotential (innerSL ℝ (-Lp.negPart u)) u := by
  simpa only [map_neg] using hasFDerivAt_negativePartPotential u

/-- The genuine negative-part chain rule at every admissible pair of trace
endpoints. The derivative is only in L² of the energy dual. -/
theorem energy_negativePart_chain_rule {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (a b : ℝ) (hab : a < b)
    (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD) (Ioo a b) u g)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    -(∫ τ in r..t, g τ (HsZero.negativePart s D (u τ))) =
      (1 / 2 : ℝ) * ‖Lp.negPart
        (energyTraceRep (energyTriple hd s hs0 hs1 D hD) a b hab ⟨(u, g), hw⟩ t)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖Lp.negPart
        (energyTraceRep (energyTriple hd s hs0 hs1 D hD) a b hab ⟨(u, g), hw⟩ r)‖ ^ 2 := by
  let T := energyTriple hd s hs0 hs1 D hD
  have hbound (v : HsZero d s D) : ‖-HsZero.negativePart s D v‖ ≤ ‖v‖ :=
    (norm_neg _).trans_le (hsZero_negativePart_norm_le s D v)
  have hcompat (v : HsZero d s D) :
      T.inclusion (-HsZero.negativePart s D v) = -Lp.negPart (T.inclusion v) :=
    (T.inclusion.map_neg _).trans
      (congrArg Neg.neg (energyTriple_inclusion_negativePart hd s hs0 hs1 D hD v))
  have hi := energy_potential_chain_rule T (fun v => -HsZero.negativePart s D v)
    (hsZero_negativePart_continuous s D).neg hbound
    (fun h => -Lp.negPart h) negativePartPotential
    contDiff_negativePartPotential.continuous negative_potential_gradient hcompat
    a b hab u g hw r t hr ht hrt
  simpa only [map_neg, intervalIntegral.integral_neg,
    negativePartPotential_eq_norm] using hi

end MathLeanDirichletHeatKernelBounds.Internal.Variational
