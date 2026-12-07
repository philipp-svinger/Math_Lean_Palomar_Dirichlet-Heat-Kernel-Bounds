/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.RegionalKernelDual
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedIntervalSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! The frozen-kernel correction has zero initial and exterior data. Its residual is represented
in the energy dual, with the form convention `A = -L`. See `eq:DefinitionW` in
`DirichletHeatKernelBounds.tex`. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem frozenResidual_add_zero_congr {a b c p : ℝ}
    (hab : a = b) (hc : c = 0) : (a + c) + p = b + p := by
  rw [hab, hc, add_zero]

private theorem frozenResidual_restrict_source
    {d : ℕ} (q r : ℝ≥0∞) (I : Set ℝ) {E N : Set (Space d)}
    {f : SpaceTime d → ℝ} (hEN : E ⊆ N)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ N)))
    (hN : mixedLpNorm q r I N f < ∞) :
    AEStronglyMeasurable f (volume.restrict (I ×ˢ E)) ∧ mixedLpNorm q r I E f < ∞ := by
  have hm : (volume : Measure (SpaceTime d)).restrict (I ×ˢ E) ≤
      volume.restrict (I ×ˢ N) := Measure.restrict_mono (prod_mono_right hEN) le_rfl
  refine ⟨hf.mono_measure hm, ?_⟩
  calc
    mixedLpNorm q r I E f = mixedLpNorm q r I E (hf.mk f) :=
      mixedLpNorm_congr_ae q r I E (hf.ae_eq_mk.filter_mono (ae_mono hm))
    _ ≤ mixedLpNorm q r I N (hf.mk f) :=
      mixedLpNorm_mono_space q r I hEN _ hf.measurable_mk
    _ = mixedLpNorm q r I N f := (mixedLpNorm_congr_ae q r I N hf.ae_eq_mk).symm
    _ < ∞ := hN

/-- Regional weak data yield a zero-data correction for the frozen kernel on the quarter-radius
domain. The residual lives in the energy dual, and the concrete correction represents its
continuous interior L² trace at every time. -/
theorem frozenResidual_zeroData_tensor_solution
    {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source : ℝ, 0 < C_source ∧
    ∀ (a b : ℝ) (_hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
      (x₀ : Space d) (R : ℝ) (_hR : 0 < R),
    let I := Ioo a b
    let E := Ω ∩ Metric.ball x₀ (R / 4)
    let V := HsZero d s E
    ∃ ρ : ℝ, 0 < ρ ∧ E ⊆ Metric.ball 0 ρ ∧ b - a < ρ ^ (2 * s) ∧
    ∀ (lambda Lambda : ℝ) (K : Kernel d)
      (_hK : IsEllipticKernel s lambda Lambda K)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      (tstar : ℝ) (xstar : Space d),
    let K₀ := frozenKernel K tstar xstar
    let T := energyTriple hd s hs0 hs1 E (hΩ.inter Metric.isOpen_ball)
    ∃ C_energy : ℝ, 0 < C_energy ∧
    ∀ (u f : SpaceTime d → ℝ)
      (_hu : IsWeakSolution s K I (Ω ∩ Metric.ball x₀ R) u f)
      (_hzero : u =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R \ Ω))] 0)
      (_hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
        (volume.restrict I))
      (_hN : mixedLpNorm q r I (Ω ∩ Metric.ball x₀ R) f < ∞),
      ∃ (GK G₀ Gdiff : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
        (W : Lp V 2 (volume.restrict I))
        (h : ℝ → Lp ℝ 2 (volume.restrict E))
        (P : ParabolicEnergy d s E I →L[ℝ] ℝ) (w : SpaceTime d → ℝ),
        Gdiff = G₀ - GK ∧
        (∀ᵐ t ∂volume.restrict I, ∀ v : V,
          Integrable (energyIntegrand K t (fun x => u (t, x))
            (energyTestRep v)) volume ∧
          Integrable (energyIntegrand K₀ t (fun x => u (t, x))
            (energyTestRep v)) volume ∧
          GK t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) ∧
          G₀ t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) ∧
          Gdiff t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
            energyForm K t (fun x => u (t, x)) (energyTestRep v)) ∧
        ContinuousOn h (Icc a b) ∧
        h =ᵐ[volume.restrict I] (fun t => T.inclusion ((W : ℝ → V) t)) ∧
        h a = 0 ∧
        (‖W‖ ^ 2 ≤ C_energy * (‖Gdiff‖ ^ 2 +
          (C_source * ρ ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r I E f).toReal) ^ 2)) ∧
        (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C_energy * (‖Gdiff‖ ^ 2 +
          (C_source * ρ ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r I E f).toReal) ^ 2)) ∧
        ‖P‖ ≤ C_source * ρ ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r I E f).toReal ∧
        (∀ (U : ParabolicEnergy d s E I) (φ : SpaceTime d → ℝ),
          ParabolicEnergy.Represents U φ →
          Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ E)) ∧
          P U = ∫ z in I ×ˢ E, f z * φ z) ∧
        (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
          (hc : HasCompactSupport η) (_hηI : tsupport η ⊆ I), ∀ v : V,
          -(∫ t in I, deriv η t * T.pivot (T.inclusion ((W : ℝ → V) t)) v) +
            (∫ t in I, η t * energyForm K₀ t
              (Hs.toL2 s (((W : ℝ → V) t) : Hs d s))
              (Hs.toL2 s (v : Hs d s))) =
            (∫ t in I, η t *
              (energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
                energyForm K t (fun x => u (t, x)) (energyTestRep v))) +
              P (EnergyIntersection.smoothTensor (V := V)
                (parabolicEnergyInclusion d s E) I η hη.continuous hc v)) ∧
        AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧
        (∀ t x, x ∉ E → w (t, x) = 0) ∧
        (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict E),
          hm.toLp (fun x => w (t, x)) = h t) ∧
        (∀ᵐ t ∂volume.restrict I,
          (fun x => w (t, x)) =ᵐ[volume]
            ⇑(Hs.toL2 s (((W : ℝ → V) t) : Hs d s))) ∧
        (∀ᵐ t ∂volume.restrict I, MemHs s (fun x => w (t, x))) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        mixedLpNorm ∞ 2 I E w < ∞ ∧ mixedLpNorm 2 2 I E w < ∞ ∧
        (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) ≤
          mixedLpNorm 2 2 I E w * (volume I) ^ (1 / 2 : ℝ) *
            (volume E) ^ (1 / 2 : ℝ) ∧
        (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ ∧
        (∀ D : Set (Space d), D ⊆ E →
          Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
            (volume.restrict D)) (𝓝[>] a) (𝓝 (0 : ℝ≥0∞))) := by
  obtain ⟨C_source, hCs, hsolver⟩ :=
    mixedSource_exists_bounded_tensor_solution_interval ⟨hs0, hs1⟩ hds q r hq hr hgap
  refine ⟨C_source, hCs, ?_⟩
  intro a b hab Ω hΩ x₀ R hR
  let I := Ioo a b
  let E := Ω ∩ Metric.ball x₀ (R / 4)
  let V := HsZero d s E
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hbE : Bornology.IsBounded E :=
    Metric.isBounded_ball.subset inter_subset_right
  obtain ⟨ρ, hρ, hEρ, htime, hgeometry⟩ := hsolver a b hab E hE.measurableSet hbE
  refine ⟨ρ, hρ, hEρ, htime, ?_⟩
  intro lambda Lambda K hK hlambda hLambda tstar xstar
  let K₀ := frozenKernel K tstar xstar
  let T : HilbertTriple V (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  have hK₀ : IsEllipticKernel s lambda Lambda K₀ :=
    frozenKernel_isElliptic hK tstar xstar
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 E hE hbE hK₀ hlambda hLambda
  have hA : ∀ t (v z : V), A.formOperator t v z =
      energyForm K₀ t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)) :=
    kernelEnergyForm_apply hd hs0 hs1 E hE hbE hK₀ hlambda hLambda
  obtain ⟨C_energy, hCe, henergy⟩ := hgeometry T A hT
  refine ⟨C_energy, hCe, ?_⟩
  intro u f hu hzero hTail2 hN
  -- Restrict the original physical source, retaining both infinite exponents.
  have hEN : E ⊆ Ω ∩ Metric.ball x₀ R :=
    inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith only [hR]))
  obtain ⟨hf, hNE⟩ := frozenResidual_restrict_source q r I hEN hu.2.2.2.2.1 hN
  -- The two raw forms and their signed difference come from original hu.
  obtain ⟨GK, G₀, Gdiff, hGdiff⟩ :=
    publicWeak_ballCutoff_rawEnergy_difference_dual hd hs0 hs1
      a b hab Ω hΩ x₀ R hR K hK hlambda hLambda u f hu hzero hTail2
      K₀ hK₀ hlambda hLambda
  let k : ℝ → Lp ℝ 2 (volume.restrict E) := fun _ => 0
  have hk : Integrable k (volume.restrict I) :=
    integrable_zero ℝ (Lp ℝ 2 (volume.restrict E)) (volume.restrict I)
  obtain ⟨W, h, P, hp⟩ := henergy f hf hNE Gdiff k hk 0
  have hcont : ContinuousOn h (Icc a b) := hp.2.2.1
  have hcompat : h =ᵐ[volume.restrict I]
      (fun t => T.inclusion ((W : ℝ → V) t)) := hp.2.2.2.1
  have hinit : h a = 0 := hp.2.2.2.2.1
  have hpair := hp.2.2.2.2.2.1
  have heq := hp.2.2.2.2.2.2
  have hsd : 0 ≤ (d : ℝ) + 2 * s :=
    add_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hs0.le)
  have hcompatDomain : h =ᵐ[volume.restrict I]
      (fun t => HsZero.toL2Domain s E ((W : ℝ → V) t)) := hcompat
  obtain ⟨w, hw⟩ := energyRepresentative_zeroExterior hsd E hE.measurableSet
    hbE (W : ℝ → V) (Lp.memLp W) h hcont hcompatDomain
  have hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => w (t, x)) = h t := hw.2.2.1
  -- Simplify only the scalar cost, without rewriting predicates under the
  -- chosen solution and trace witnesses.
  have hcost (X Y Z B : ℝ) (hX : X = 0) (hY : Y = 0) :
      X + Z + Y + B = Z + B := by
    rw [hX, hY, zero_add, add_zero]
  have hzeroNorm : ‖(0 : Lp ℝ 2 (volume.restrict E))‖ ^ 2 = (0 : ℝ) := by
    rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hzeroIntegral : (∫ τ in I, ‖k τ‖) ^ 2 = (0 : ℝ) := by
    simp only [k, norm_zero, integral_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hzeroCost := hcost _ _ (‖Gdiff‖ ^ 2)
    ((C_source * ρ ^ ((d : ℝ) / 2 + 2 * s -
      (d : ℝ) * invExponent r - 2 * s * invExponent q) *
        (mixedLpNorm q r I E f).toReal) ^ 2) hzeroNorm hzeroIntegral
  refine ⟨GK, G₀, Gdiff, W, h, P, w, hGdiff.1, hGdiff.2,
    hcont, hcompat, hinit, ?_, ?_, hp.2.1, hpair, ?_,
    hw.1, hw.2.1, hsections, hw.2.2.2.1, hw.2.2.2.2.1,
    hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2, ?_⟩
  · exact hp.1.1.trans_eq (congrArg (fun z : ℝ => C_energy * z) hzeroCost)
  · intro t ht
    exact (hp.1.2 t ht).trans_eq (congrArg (fun z : ℝ => C_energy * z) hzeroCost)
  · intro η hη hc hηI v
    have hform : (∫ t in I, η t * A.formOperator t ((W : ℝ → V) t) v) =
        ∫ t in I, η t * energyForm K₀ t
          (Hs.toL2 s (((W : ℝ → V) t) : Hs d s))
          (Hs.toL2 s (v : Hs d s)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => congrArg (fun z : ℝ => η t * z)
        (hA t ((W : ℝ → V) t) v)
    have hresidual : (∫ t in I, η t * Gdiff t v) =
        ∫ t in I, η t *
          (energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
            energyForm K t (fun x => u (t, x)) (energyTestRep v)) := by
      apply integral_congr_ae
      filter_upwards [hGdiff.2] with t ht
      exact congrArg (fun z : ℝ => η t * z) (ht v).2.2.2.2
    have hkzero : (∫ t in I, η t * T.pivot (k t) v) = 0 := by
      simp only [k, HilbertTriple.pivot_apply, inner_zero_left, mul_zero, integral_zero]
    calc
      _ = -(∫ t in I,
            deriv η t * T.pivot (T.inclusion ((W : ℝ → V) t)) v) +
          (∫ t in I, η t * A.formOperator t ((W : ℝ → V) t) v) :=
        congrArg (fun z : ℝ => -(∫ t in I,
          deriv η t * T.pivot (T.inclusion ((W : ℝ → V) t)) v) + z) hform.symm
      _ = (∫ t in I, η t * Gdiff t v) +
          (∫ t in I, η t * T.pivot (k t) v) +
          P (EnergyIntersection.smoothTensor (V := V)
            (parabolicEnergyInclusion d s E) I η hη.continuous hc v) :=
        heq η hη hc hηI v
      _ = _ := frozenResidual_add_zero_congr hresidual hkzero
  · intro D hDE
    have hz : MemLp (0 : Space d → ℝ) 2 (volume.restrict E) := MemLp.zero
    have hza : hz.toLp (0 : Space d → ℝ) = h a := hz.toLp_zero.trans hinit.symm
    exact energyRepresentative_shiftedInitialTrace E hab w h hcont hsections
      (0 : Space d → ℝ) hz hza D hDE

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
