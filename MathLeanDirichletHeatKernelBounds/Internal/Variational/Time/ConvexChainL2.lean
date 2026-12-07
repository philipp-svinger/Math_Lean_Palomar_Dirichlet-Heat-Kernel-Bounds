/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChain
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationPaths

/-! Positive-part time testing for a zero-exterior energy path with an L² dual derivative. Smooth
graph approximations give convergence of positive parts in the energy norm and convergence of
traces at both endpoints. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ContDiff Interval RealInnerProductSpace InnerProductSpace

/-- Spatial restriction commutes with the actual zero-exterior positive part. -/
theorem hsZero_toL2Domain_positivePart {d : ℕ} (s : ℝ) (D : Set (Space d))
    (v : HsZero d s D) :
    HsZero.toL2Domain s D (HsZero.positivePart s D v) =
      positivePartL2 (HsZero.toL2Domain s D v) := by
  apply Lp.ext
  have hp := LpToLpRestrictCLM_coeFn ℝ D
    (Hs.toL2 s (HsZero.positivePart s D v : Hs d s))
  have hv := LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
  have hpos := ae_restrict_of_ae (s := D) (HsZero.positivePart_ae s D v)
  have hmax : (fun x => max (HsZero.toL2Domain s D v x) 0) =ᵐ[volume.restrict D]
      (fun x => positivePart (Hs.toL2 s (v : Hs d s) x)) := by
    filter_upwards [hv] with x hx
    exact congrArg (fun a : ℝ => max a 0) hx
  exact (hp.trans hpos).trans ((positivePartL2_ae _).trans hmax).symm

/-- The canonical inclusion has the required positive-part compatibility;
this is a proved identity, rather than an extra chain-rule hypothesis. -/
theorem energyTriple_inclusion_positivePart {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (v : HsZero d s D) :
    (energyTriple hd s hs0 hs1 D hD).inclusion (HsZero.positivePart s D v) =
      positivePartL2 ((energyTriple hd s hs0 hs1 D hD).inclusion v) :=
  (energyTriple_inclusion_apply hd s hs0 hs1 D hD (HsZero.positivePart s D v)).trans
    ((hsZero_toL2Domain_positivePart s D v).trans
      (congrArg positivePartL2 (energyTriple_inclusion_apply hd s hs0 hs1 D hD v).symm))

/-- Fold the concrete construction once, before using generic temporal APIs.
The proof arguments in the two constructions are propositionally irrelevant. -/
theorem hsZero_positivePart_eq_comp {d : ℕ} (s : ℝ) (D : Set (Space d)) :
    HsZero.positivePart s D = (fun v : HsZero d s D =>
      HsZero.comp_lipschitz s D v positivePart_lipschitz
        (by simp only [positivePart, max_self])) := rfl

/-- Continuity in the full energy norm; no difference contraction is asserted. -/
theorem hsZero_positivePart_continuous {d : ℕ} (s : ℝ) (D : Set (Space d)) :
    Continuous (HsZero.positivePart s D) := by
  rw [hsZero_positivePart_eq_comp]
  exact hsZero_comp_lipschitz_continuous s D positivePart_lipschitz
    (by simp only [positivePart, max_self])

/-- The positive part decreases the norm of an individual energy element. -/
theorem hsZero_positivePart_norm_le {d : ℕ} (s : ℝ) (D : Set (Space d))
    (v : HsZero d s D) : ‖HsZero.positivePart s D v‖ ≤ ‖v‖ := by
  rw [hsZero_positivePart_eq_comp]
  exact hsZero_comp_lipschitz_norm_le s D positivePart_lipschitz
    (by simp only [positivePart, max_self]) v

/-- The actual nonlinear test retains the full L²-time energy norm. -/
theorem hsZero_positivePart_memLp {d : ℕ} (s : ℝ) (D : Set (Space d))
    {μ : Measure ℝ} {U : ℝ → HsZero d s D} (hU : MemLp U 2 μ) :
    MemLp (fun t => HsZero.positivePart s D (U t)) 2 μ :=
  memLp_comp_of_continuous_norm_le hU (hsZero_positivePart_continuous s D)
    (hsZero_positivePart_norm_le s D)

/-- The positive-part test as an actual temporal L² energy-space element. -/
def hsZero_positivePartLp {d : ℕ} (s : ℝ) (D : Set (Space d))
    {μ : Measure ℝ} (u : Lp (HsZero d s D) 2 μ) : Lp (HsZero d s D) 2 μ :=
  normDecreasingCompositionLp (HsZero.positivePart s D)
    (hsZero_positivePart_continuous s D) (hsZero_positivePart_norm_le s D) u

theorem hsZero_positivePartLp_ae {d : ℕ} (s : ℝ) (D : Set (Space d))
    {μ : Measure ℝ} (u : Lp (HsZero d s D) 2 μ) :
    (hsZero_positivePartLp s D u : ℝ → HsZero d s D) =ᵐ[μ]
      (fun t => HsZero.positivePart s D (u t)) :=
  normDecreasingCompositionLp_ae (HsZero.positivePart s D)
    (hsZero_positivePart_continuous s D) (hsZero_positivePart_norm_le s D) u

/-- Strong convergence of positive-part tests uses the full Hˢ truncation
convergence theorem, including the Gagliardo component. -/
theorem hsZero_positivePartLp_tendsto {d : ℕ} (s : ℝ) (D : Set (Space d))
    {μ : Measure ℝ} {U : ℕ → Lp (HsZero d s D) 2 μ}
    {u : Lp (HsZero d s D) 2 μ} (hU : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => hsZero_positivePartLp s D (U n)) atTop
      (𝓝 (hsZero_positivePartLp s D u)) :=
  ((normDecreasingCompositionLp_continuous (μ := μ) (HsZero.positivePart s D)
    (hsZero_positivePart_continuous s D) (hsZero_positivePart_norm_le s D)).tendsto u).comp hU

/-- Integrability of the literal positive-part dual pairing. -/
theorem energy_positivePart_pair_integrable {d : ℕ} (s : ℝ) (D : Set (Space d))
    {μ : Measure ℝ} (u : Lp (HsZero d s D) 2 μ)
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ) :
    Integrable (fun t => g t (HsZero.positivePart s D (u t))) μ :=
  normDecreasingComposition_pair_integrable (HsZero.positivePart s D)
    (hsZero_positivePart_continuous s D) (hsZero_positivePart_norm_le s D) u g

/-- The pairing is interval integrable on every closed subinterval, even
though no energy-space values are prescribed at its endpoints. -/
theorem energy_positivePart_pair_intervalIntegrable {d : ℕ}
    (s : ℝ) (D : Set (Space d)) (a b : ℝ)
    (u : Lp (HsZero d s D) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    IntervalIntegrable (fun τ => g τ (HsZero.positivePart s D (u τ))) volume r t := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
  have hi : IntegrableOn (fun τ => g τ (HsZero.positivePart s D (u τ)))
      (Ioo a b) (volume : Measure ℝ) := energy_positivePart_pair_integrable s D u g
  exact hi.mono_set
    (fun τ hτ => ⟨lt_of_le_of_lt hr.1 hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩)

section Smooth

variable {V α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace α] {μ : Measure α}

/-- The smooth positive-part chain rule in a triple with real L² pivot.
Compatibility is explicit here and proved for the canonical triple below. -/
theorem smooth_positivePart_chain_rule_local
    (T : HilbertTriple V (Lp ℝ 2 μ)) (P : V → V) (hP : Continuous P)
    (hcompat : ∀ v, T.inclusion (P v) = positivePartL2 (T.inclusion v))
    (a b : ℝ) (U : ℝ → V) (G : ℝ → V →L[ℝ] ℝ)
    (hU : ContDiff ℝ ∞ U) (hG : Continuous G)
    (hderiv : ∀ s ∈ Ioo a b,
      HasDerivAt (fun x => T.pivot (T.inclusion (U x))) (G s) s)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, G s (P (U s))) =
      positivePartPotential (T.inclusion (U t)) -
        positivePartPotential (T.inclusion (U r)) :=
  smooth_potential_chain_rule_local T P hP positivePartL2 positivePartPotential
    contDiff_positivePartPotential.continuous hasFDerivAt_positivePartPotential
    hcompat a b U G hU hG hderiv r t hr ht hrt

end Smooth

/-- The integrated positive-part identity on the original full interval for
the canonical zero-exterior energy path and its genuine L² dual derivative. -/
theorem energy_positivePart_chain_rule_full {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (a b : ℝ) (hab : a < b)
    (u : Lp (HsZero d s D) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD) (Ioo a b) u g) :
    (∫ τ in Ioo a b, g τ (HsZero.positivePart s D (u τ))) =
      (1 / 2 : ℝ) * ‖positivePartL2
        (energyTraceRep (energyTriple hd s hs0 hs1 D hD) a b hab ⟨(u, g), hw⟩ b)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖positivePartL2
        (energyTraceRep (energyTriple hd s hs0 hs1 D hD) a b hab ⟨(u, g), hw⟩ a)‖ ^ 2 := by
  have hi := energy_potential_chain_rule_full (energyTriple hd s hs0 hs1 D hD)
    (HsZero.positivePart s D) (hsZero_positivePart_continuous s D)
    (hsZero_positivePart_norm_le s D) positivePartL2 positivePartPotential
    contDiff_positivePartPotential.continuous hasFDerivAt_positivePartPotential
    (energyTriple_inclusion_positivePart hd s hs0 hs1 D hD) a b hab u g hw
  simpa only [positivePartPotential] using hi

/-- Exact positive-part time testing on every admissible closed subinterval,
including the two original endpoints. -/
theorem energy_positivePart_chain_rule {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (a b : ℝ) (hab : a < b)
    (u : Lp (HsZero d s D) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD) (Ioo a b) u g)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ τ in r..t, g τ (HsZero.positivePart s D (u τ))) =
      (1 / 2 : ℝ) * ‖positivePartL2
        (energyTraceRep (energyTriple hd s hs0 hs1 D hD) a b hab ⟨(u, g), hw⟩ t)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖positivePartL2
        (energyTraceRep (energyTriple hd s hs0 hs1 D hD) a b hab ⟨(u, g), hw⟩ r)‖ ^ 2 := by
  have hi := energy_potential_chain_rule (energyTriple hd s hs0 hs1 D hD)
    (HsZero.positivePart s D) (hsZero_positivePart_continuous s D)
    (hsZero_positivePart_norm_le s D) positivePartL2 positivePartPotential
    contDiff_positivePartPotential.continuous hasFDerivAt_positivePartPotential
    (energyTriple_inclusion_positivePart hd s hs0 hs1 D hD)
    a b hab u g hw r t hr ht hrt
  simpa only [positivePartPotential] using hi

end MathLeanDirichletHeatKernelBounds.Internal.Variational
