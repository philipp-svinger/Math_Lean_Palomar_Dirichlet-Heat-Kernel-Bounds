/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ExtendedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy

/-! Passing tensor weak equations without convergence of dual derivatives. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal

namespace EnergyIntersection

/-- A scalar time test times an arbitrary spatial energy vector is a genuine
compatible energy path. No spatial smoothness or time derivative is imposed. -/
def tensorPath {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ)
    (hη₂ : MemLp η 2 (volume.restrict I))
    (hηTop : MemLp η ∞ (volume.restrict I)) (v : V) : EnergyIntersection Q I := by
  let hv : MemLp (fun t => η t • v) 2 (volume.restrict I) :=
    hη₂.smul (memLp_top_const v)
  let hh : MemLp (fun t => η t • Q v) ∞ (volume.restrict I) :=
    hηTop.smul (memLp_top_const (Q v))
  refine ⟨(hv.toLp (fun t => η t • v), hh.toLp (fun t => η t • Q v)), ?_⟩
  filter_upwards [hv.coeFn_toLp, hh.coeFn_toLp] with t ht hs
  rw [ht, hs, map_smul]

theorem tensorPath_fst_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ)
    (hη₂ : MemLp η 2 (volume.restrict I))
    (hηTop : MemLp η ∞ (volume.restrict I)) (v : V) :
    ((tensorPath Q I η hη₂ hηTop v).val.1 : ℝ → V) =ᵐ[volume.restrict I]
      (fun t => η t • v) :=
  (hη₂.smul (memLp_top_const v)).coeFn_toLp

/-- Compact continuous scalar tests define compatible energy tensors. -/
def smoothTensor {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ)
    (hη : Continuous η) (hc : HasCompactSupport η) (v : V) : EnergyIntersection Q I :=
  tensorPath Q I η
    ((hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self)
    (hη.memLp_top_of_hasCompactSupport hc (volume.restrict I)) v

theorem smoothTensor_fst_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ)
    (hη : Continuous η) (hc : HasCompactSupport η) (v : V) :
    ((smoothTensor Q I η hη hc v).val.1 : ℝ → V) =ᵐ[volume.restrict I]
      (fun t => η t • v) :=
  tensorPath_fst_ae Q I η _ _ v

end EnergyIntersection

/-- Strong L² convergence passes scalar tests of any fixed spatial dual. -/
theorem energyPath_scalarTest_tendsto {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : Set ℝ) (η : ℝ → ℝ) (hη : MemLp η 2 (volume.restrict I))
    (L : V →L[ℝ] ℝ) (U : ℕ → Lp V 2 (volume.restrict I))
    (u : Lp V 2 (volume.restrict I)) (hU : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => ∫ t in I, η t * L (U n t)) atTop
      (𝓝 (∫ t in I, η t * L (u t))) := by
  let hW : MemLp (fun t => η t • L) 2 (volume.restrict I) :=
    hη.smul (memLp_top_const L)
  let W := hW.toLp (fun t => η t • L)
  have heq (w : Lp V 2 (volume.restrict I)) :
      (∫ t in I, W t (w t)) = ∫ t in I, η t * L (w t) := by
    apply integral_congr_ae
    filter_upwards [hW.coeFn_toLp] with t ht
    simp only [W, ht, _root_.smul_apply, smul_eq_mul]
  simpa only [heq] using dualPair_integral_tendsto (fun _ : ℕ => W) U W u
    tendsto_const_nhds hU

/-- Pass the actual measurable-form equation using only strong L²V convergence
and convergence of its scalar source pairings. The derivatives and sources
need not converge in L²V*. -/
theorem parabolic_tensor_equation_limit
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (a b : ℝ)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (h₀ : H)
    (G : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (U : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
    (g : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (h : ℕ → ℝ → H)
    (hsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (U n) (g n) (h n))
    (u : Lp V 2 (volume.restrict (Ioo a b))) (hU : Tendsto U atTop (𝓝 u))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ Ioo a b) (v : V) (source : ℝ)
    (hsource : Tendsto (fun n => ∫ t in Ioo a b, η t * G n t v) atTop (𝓝 source)) :
    -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) +
      (∫ t in Ioo a b, η t * A.formOperator t (u t) v) =
      (∫ t in Ioo a b, η t * F₀ t v) +
      (∫ t in Ioo a b, η t * T.pivot (k t) v) + source := by
  let μ := volume.restrict (Ioo a b)
  have hη₂ : MemLp η 2 μ :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure Measure.restrict_le_self
  have hdη₂ : MemLp (deriv η) 2 μ :=
    ((contDiff_infty_iff_deriv.mp hη).2.continuous.memLp_of_hasCompactSupport
      hηc.deriv).mono_measure Measure.restrict_le_self
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hi (D : Lp (V →L[ℝ] ℝ) 2 μ) : Integrable (fun t => η t * D t v) μ :=
    memLp_one_iff_integrable.mp (hη₂.mul (E.comp_memLp' (Lp.memLp D)))
  have hki : Integrable (fun t => η t * T.pivot (k t) v) μ := by
    have hηtop := hη.continuous.memLp_top_of_hasCompactSupport hηc μ
    exact memLp_one_iff_integrable.mp (hηtop.mul (memLp_one_iff_integrable.mpr
      ((E.comp T.pivotCLM).integrable_comp (hsol 0).1)))
  have heq (n : ℕ) :
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (U n t)) v) +
        (∫ t in Ioo a b, η t * (A.timeAction μ (U n)) t v) =
      (∫ t in Ioo a b, η t * F₀ t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t) v) +
        (∫ t in Ioo a b, η t * G n t v) := by
    have hpoint : (fun t => η t * (g n t + T.pivot (k t)) v) =ᵐ[μ]
        (fun t => η t * F₀ t v + η t * G n t v -
          η t * (A.timeAction μ (U n)) t v + η t * T.pivot (k t) v) := by
      have hadd := Lp.coeFn_add (g n) (A.timeAction μ (U n))
      rw [(hsol n).2.2.1] at hadd
      filter_upwards [hadd, Lp.coeFn_add F₀ (G n)] with t ht hs
      have hv := congrArg (fun D : V →L[ℝ] ℝ => D v) (ht.symm.trans hs)
      simp only [Pi.add_apply, _root_.add_apply] at hv ⊢
      have hg : g n t v = F₀ t v + G n t v - (A.timeAction μ (U n)) t v := by
        linarith
      rw [hg]
      ring
    have ha := integral_add
      (((hi F₀).add (hi (G n))).sub (hi (A.timeAction μ (U n)))) hki
    have hs := integral_sub ((hi F₀).add (hi (G n))) (hi (A.timeAction μ (U n)))
    have hf := integral_add (hi F₀) (hi (G n))
    simp only [Pi.add_apply, Pi.sub_apply] at ha hs hf
    rw [(hsol n).2.1 η hη hηc hηI v, integral_congr_ae hpoint, ha, hs, hf]
    ring
  have hleft := (energyPath_scalarTest_tendsto (Ioo a b) (deriv η) hdη₂
    (E.comp (T.pivotCLM.comp T.inclusion)) U u hU).neg
  let hW : MemLp (fun t => η t • v) 2 μ := hη₂.smul (memLp_top_const v)
  let W := hW.toLp (fun t => η t • v)
  have heval (D : Lp (V →L[ℝ] ℝ) 2 μ) :
      (∫ t in Ioo a b, D t (W t)) = ∫ t in Ioo a b, η t * D t v := by
    apply integral_congr_ae
    filter_upwards [hW.coeFn_toLp] with t ht
    simp only [W, ht, map_smul, smul_eq_mul]
  have hform := dualPair_integral_tendsto
    (fun n => A.timeAction μ (U n)) (fun _ : ℕ => W) (A.timeAction μ u) W
    ((A.timeAction μ).continuous.tendsto u |>.comp hU) tendsto_const_nhds
  change Tendsto (fun n => ∫ t in Ioo a b, (A.timeAction μ (U n)) t (W t))
    atTop (𝓝 (∫ t in Ioo a b, (A.timeAction μ u) t (W t))) at hform
  simp only [heval] at hform
  have hlim := tendsto_nhds_unique (hleft.add hform)
    ((tendsto_const_nhds.add hsource).congr (fun n => (heq n).symm))
  have hformeq : (∫ t in Ioo a b, η t * (A.timeAction μ u) t v) =
      ∫ t in Ioo a b, η t * A.formOperator t (u t) v := by
    apply integral_congr_ae
    filter_upwards [A.timeAction_apply_ae u] with t ht
    rw [ht]
  change -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) +
    (∫ t in Ioo a b, η t * (A.timeAction μ u) t v) =
    (∫ t in Ioo a b, η t * F₀ t v) +
    (∫ t in Ioo a b, η t * T.pivot (k t) v) + source at hlim
  rw [hformeq] at hlim
  exact hlim

/-- Convergence in the energy dual passes every smooth-time/spatial-energy
tensor equation. No dual-source or dual-derivative convergence is required. -/
theorem parabolic_energyDual_tensor_equation_limit
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (Q : V →L[ℝ] K) (a b : ℝ)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (h₀ : H)
    (G : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (U : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
    (g : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (h : ℕ → ℝ → H)
    (hsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (U n) (g n) (h n))
    (u : Lp V 2 (volume.restrict (Ioo a b))) (hU : Tendsto U atTop (𝓝 u))
    (Fₙ : ℕ → EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (F : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ) (hF : Tendsto Fₙ atTop (𝓝 F))
    (hpair : ∀ n (W : EnergyIntersection Q (Ioo a b)),
      (∫ t in Ioo a b, G n t (W.val.1 t)) = Fₙ n W)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hI : tsupport η ⊆ Ioo a b) (v : V) :
    -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) +
      (∫ t in Ioo a b, η t * A.formOperator t (u t) v) =
      (∫ t in Ioo a b, η t * F₀ t v) +
      (∫ t in Ioo a b, η t * T.pivot (k t) v) +
        F (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v) := by
  let W := EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v
  have heq (n : ℕ) : (∫ t in Ioo a b, η t * G n t v) = Fₙ n W := by
    rw [← hpair n W]
    apply integral_congr_ae
    filter_upwards [EnergyIntersection.smoothTensor_fst_ae Q (Ioo a b)
      η hη.continuous hc v] with t ht
    simp only [W, ht, map_smul, smul_eq_mul]
  have hval := (ContinuousLinearMap.apply ℝ ℝ W).continuous.tendsto F |>.comp hF
  change Tendsto (fun n => Fₙ n W) atTop (𝓝 (F W)) at hval
  exact parabolic_tensor_equation_limit T A a b F₀ k h₀ G U g h hsol u hU
    η hη hc hI v (F W) (hval.congr (fun n => (heq n).symm))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
