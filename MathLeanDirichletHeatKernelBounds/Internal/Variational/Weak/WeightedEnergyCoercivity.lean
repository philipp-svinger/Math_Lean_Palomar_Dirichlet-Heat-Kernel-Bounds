/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! Weighted ellipticity estimates for actual representatives of zero-exterior
parabolic energy paths. These are path-level statements and do not assume a
weak equation, time derivative, or trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem actual_fractionalEnergy_aemeasurable {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ}
    (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ)
    (hw : ParabolicEnergy.Represents U w) :
    AEMeasurable
      (fun t => fractionalEnergy s univ univ (fun x => w (t, x)))
      (volume.restrict I) := by
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => hw.1.mk w (t, x)) := by
    simpa only [Filter.EventuallyEq, Measure.restrict_univ] using
      ae_slices_of_ae_spacetime_restrict hw.1.ae_eq_mk
  have hm : Measurable (fun t =>
      fractionalEnergy s univ univ (fun x => hw.1.mk w (t, x))) := by
    unfold fractionalEnergy
    have hF : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((hw.1.mk w (z.1, z.2.1) -
          hw.1.mk w (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hF.lintegral_prod_right
  apply (hm.aemeasurable.mono_measure Measure.restrict_le_self).congr
  filter_upwards [hsections] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht.symm

/-- Actual elliptic form pairings along a represented energy path are
integrable. The proof uses the bounded-domain kernel form's time action and
the path's actual `L²_t(Hˢ_0)` representative. -/
private theorem actual_energyForm_integrable
    {d : ℕ} {s lambda Λ : ℝ} {K : Kernel d}
    {D : Set (Space d)} {I : Set ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Λ K) (hlambda : 0 < lambda) (hΛ : lambda ≤ Λ) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w →
      Integrable
        (fun t => energyForm K t (fun x => w (t, x)) (fun x => w (t, x)))
        (volume.restrict I) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw
  let μ : Measure ℝ := volume.restrict I
  let A := kernelEnergyForm hd hs0 hs1 D hD hDb hK hlambda hΛ
  let v : Lp (HsZero d s D) 2 μ := U.val.1
  let T := A.timeAction μ v
  have hpair : Integrable (fun t => T t (v t)) μ := dualPair_integrable T v
  have htime := kernelEnergyForm_timeAction_apply_ae
    hd hs0 hs1 D hD hDb hK hlambda hΛ v
  have hformEq : (fun t => T t (v t)) =ᵐ[μ]
      (fun t => energyForm K t (fun x => w (t, x))
        (fun x => w (t, x))) := by
    filter_upwards [htime, hw.2] with t htime ht
    calc
      T t (v t) = energyForm K t
          (Hs.toL2 s (v t : Hs d s)) (Hs.toL2 s (v t : Hs d s)) :=
        htime (v t)
      _ = energyForm K t (fun x => w (t, x)) (fun x => w (t, x)) :=
        energyForm_congr_ae K t ht ht
  exact hpair.congr hformEq

/-- The represented path yields measurable and finite sectional energy. Its
real energy density, its physical form, and every measurable unit-weighted
version are integrable. The weighted ENNReal integral is identified with the
literal real integral before taking `toReal`. -/
theorem parabolicEnergy_weighted_energy_data
    {d : ℕ} {s lambda Λ : ℝ} {K : Kernel d}
    {D : Set (Space d)} {I : Set ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Λ K) (hlambda : 0 < lambda) (hΛ : lambda ≤ Λ) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ)
      (_hw : ParabolicEnergy.Represents U w)
      (θ : ℝ → ℝ) (_hθ : Measurable θ)
      (_hθ0 : ∀ t, 0 ≤ θ t) (_hθ1 : ∀ t, θ t ≤ 1),
      Integrable
        (fun t => energyForm K t (fun x => w (t, x)) (fun x => w (t, x)))
        (volume.restrict I) ∧
      AEMeasurable
        (fun t => fractionalEnergy s univ univ (fun x => w (t, x)))
        (volume.restrict I) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
      Integrable
        (fun t => (fractionalEnergy s univ univ
          (fun x => w (t, x))).toReal) (volume.restrict I) ∧
      Integrable
        (fun t => θ t * energyForm K t (fun x => w (t, x))
          (fun x => w (t, x))) (volume.restrict I) ∧
      Integrable
        (fun t => θ t * (fractionalEnergy s univ univ
          (fun x => w (t, x))).toReal) (volume.restrict I) ∧
      (∫⁻ t in I, ENNReal.ofReal (θ t) *
        fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
      ((∫⁻ t in I, ENNReal.ofReal (θ t) *
        fractionalEnergy s univ univ (fun x => w (t, x))).toReal =
          ∫ t in I, θ t * (fractionalEnergy s univ univ
            (fun x => w (t, x))).toReal) ∧
      (∀ᵐ t ∂volume.restrict I,
        (lambda / 2) * (fractionalEnergy s univ univ
          (fun x => w (t, x))).toReal ≤
            energyForm K t (fun x => w (t, x)) (fun x => w (t, x))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw θ hθ hθ0 hθ1
  let μ : Measure ℝ := volume.restrict I
  let E : ℝ → ℝ≥0∞ := fun t =>
    fractionalEnergy s univ univ (fun x => w (t, x))
  let e : ℝ → ℝ := fun t => (E t).toReal
  let F : ℝ → ℝ := fun t =>
    energyForm K t (fun x => w (t, x)) (fun x => w (t, x))
  have hEmeas : AEMeasurable E μ := actual_fractionalEnergy_aemeasurable U w hw
  have hEtotal : (∫⁻ t in I, E t) < ∞ :=
    parabolicEnergy_fractionalEnergy_lintegral_lt_top U w hw
  have hForm : Integrable F μ :=
    actual_energyForm_integrable hd hs0 hs1 hD hDb hK hlambda hΛ U w hw
  let c : ℝ := lambda / 2
  have hc : 0 < c := div_pos hlambda (by norm_num)
  have hrep : ∀ᵐ t ∂μ,
      (Hs.toL2 s (U.val.1 t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => w (t, x)) := hw.2
  have hmem : ∀ᵐ t ∂μ, MemHs s (fun x => w (t, x)) := by
    filter_upwards [hrep] with t ht
    have hpath : MemHs s
        (Hs.toL2 s (U.val.1 t : Hs d s) : Space d → ℝ) :=
      Hs.memHs_rep s (U.val.1 t : Hs d s)
    refine ⟨(memLp_congr_ae ht).mp hpath.1, ?_⟩
    calc
      fractionalEnergy s univ univ (fun x => w (t, x)) =
          fractionalEnergy s univ univ
            (Hs.toL2 s (U.val.1 t : Hs d s) : Space d → ℝ) :=
        (fractionalEnergy_congr_ae s univ univ ht).symm
      _ < ∞ := hpath.2
  have hlower : ∀ᵐ t ∂μ, c * e t ≤ F t := by
    filter_upwards [hmem] with t ht
    exact energyForm_lower_bound hd hK hlambda hΛ t (fun x => w (t, x)) ht
  have hdiv : Integrable (fun t => F t / c) μ := by
    simpa only [div_eq_mul_inv, mul_comm] using hForm.const_mul c⁻¹
  have he : Integrable e μ := by
    apply Integrable.mono hdiv hEmeas.ennreal_toReal.aestronglyMeasurable
    filter_upwards [hlower] with t ht
    have he0 : 0 ≤ e t := ENNReal.toReal_nonneg
    have hF0 : 0 ≤ F t :=
      le_trans (mul_nonneg hc.le he0) ht
    have hdiv0 : 0 ≤ F t / c := div_nonneg hF0 hc.le
    have hbound : e t ≤ F t / c := by
      apply (le_div_iff₀ hc).2
      nlinarith [ht]
    change ‖e t‖ ≤ ‖F t / c‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg he0,
      abs_of_nonneg hdiv0] using hbound
  have hθabs : ∀ t, |θ t| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (hθ0 t)]
    exact hθ1 t
  have hθLp : MemLp θ ∞ μ := boundedTimeWeight_memLp θ hθ hθabs
  have hθsm : AEStronglyMeasurable θ μ := hθLp.aestronglyMeasurable
  have hθbound : ∀ᵐ t ∂μ, ‖θ t‖ ≤ 1 := by
    filter_upwards [] with t
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hθ0 t)] using hθ1 t
  have hFormWeight : Integrable (fun t => θ t * F t) μ :=
    hForm.bdd_mul hθsm hθbound
  have hEnergyWeight : Integrable (fun t => θ t * e t) μ :=
    he.bdd_mul hθsm hθbound
  have hEnergyWeightNonneg : ∀ᵐ t ∂μ, 0 ≤ θ t * e t := by
    filter_upwards [] with t
    exact mul_nonneg (hθ0 t) (ENNReal.toReal_nonneg)
  have hOfReal := ofReal_integral_eq_lintegral_ofReal
    hEnergyWeight hEnergyWeightNonneg
  have hEfinite : ∀ᵐ t ∂μ, E t < ∞ := by
    filter_upwards [hmem] with t ht
    exact ht.2
  have hweightedEq :
      (∫⁻ t in I, ENNReal.ofReal (θ t) * E t) =
        ENNReal.ofReal (∫ t in I, θ t * e t) := by
    calc
      _ = ∫⁻ t in I, ENNReal.ofReal (θ t * e t) := by
        apply lintegral_congr_ae
        filter_upwards [hEfinite] with t hEt
        dsimp [e, E]
        rw [ENNReal.ofReal_mul (hθ0 t), ENNReal.ofReal_toReal hEt.ne]
      _ = _ := hOfReal.symm
  have hweightedFinite : (∫⁻ t in I, ENNReal.ofReal (θ t) * E t) < ∞ := by
    rw [hweightedEq]
    exact ENNReal.ofReal_lt_top
  have hweightedToReal :
      (∫⁻ t in I, ENNReal.ofReal (θ t) * E t).toReal =
        ∫ t in I, θ t * e t := by
    have hnonneg : 0 ≤ ∫ t in I, θ t * e t :=
      integral_nonneg (fun t => mul_nonneg (hθ0 t) (ENNReal.toReal_nonneg))
    rw [hweightedEq, ENNReal.toReal_ofReal hnonneg]
  refine ⟨hForm, hEmeas, hEtotal, he, hFormWeight, hEnergyWeight,
    hweightedFinite, hweightedToReal, ?_⟩
  filter_upwards [hlower] with t ht
  exact ht

/-- Ellipticity absorbs the weighted full fractional energy of an actual
represented path. This general measurable unit weight includes indicator
weights, so the result restricts to any subinterval without a new finiteness
hypothesis. -/
theorem parabolicEnergy_weighted_energy_coercivity
    {d : ℕ} {s lambda Λ : ℝ} {K : Kernel d}
    {D : Set (Space d)} {I : Set ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Λ K) (hlambda : 0 < lambda) (hΛ : lambda ≤ Λ) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ)
      (_hw : ParabolicEnergy.Represents U w)
      (θ : ℝ → ℝ) (_hθ : Measurable θ)
      (_hθ0 : ∀ t, 0 ≤ θ t) (_hθ1 : ∀ t, θ t ≤ 1),
      (lambda / 2) *
        (∫⁻ t in I, ENNReal.ofReal (θ t) *
          fractionalEnergy s univ univ (fun x => w (t, x))).toReal ≤
        ∫ t in I, θ t * energyForm K t
          (fun x => w (t, x)) (fun x => w (t, x)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw θ hθ hθ0 hθ1
  obtain ⟨_, _, _, _, hFormWeight, hEnergyWeight, _, hweightedToReal, hlower⟩ :=
    parabolicEnergy_weighted_energy_data hd hs0 hs1 hD hDb hK hlambda hΛ
      U w hw θ hθ hθ0 hθ1
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      (lambda / 2) * (θ t *
        (fractionalEnergy s univ univ (fun x => w (t, x))).toReal) ≤
          θ t * energyForm K t (fun x => w (t, x)) (fun x => w (t, x)) := by
    filter_upwards [hlower] with t ht
    calc
      _ = θ t * ((lambda / 2) *
          (fractionalEnergy s univ univ (fun x => w (t, x))).toReal) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (hθ0 t)
  have hreal :
      (lambda / 2) * (∫ t in I, θ t *
        (fractionalEnergy s univ univ (fun x => w (t, x))).toReal) ≤
        ∫ t in I, θ t * energyForm K t
          (fun x => w (t, x)) (fun x => w (t, x)) := by
    calc
      _ = ∫ t in I, (lambda / 2) * (θ t *
          (fractionalEnergy s univ univ (fun x => w (t, x))).toReal) :=
        (integral_const_mul (lambda / 2) _).symm
      _ ≤ _ := integral_mono_ae (hEnergyWeight.const_mul (lambda / 2))
        hFormWeight hpoint
  calc
    _ = (lambda / 2) * (∫ t in I, θ t *
        (fractionalEnergy s univ univ (fun x => w (t, x))).toReal) := by
      rw [hweightedToReal]
    _ ≤ _ := hreal

private theorem unitInterval_sq_le_one (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]

/-- The actual time-weighted path has the exact quadratic ENNReal energy law;
in particular its weighted full energy is finite for every represented path. -/
theorem parabolicEnergy_chi_squared_full_energy_law
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w →
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => χ t * w (t, x))) =
          ∫⁻ t in I, ENNReal.ofReal ((χ t) ^ 2) *
            fractionalEnergy s univ univ (fun x => w (t, x)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => χ t * w (t, x))) < ∞ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw
  have hχabs : ∀ t, |χ t| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (hχ0 t)]
    exact hχ1 t
  exact parabolicEnergy_timeScalar_fullEnergy_law U w hw χ hχ hχabs

/-- Coercivity of the cutoff-squared energy on represented time intervals, with the
half-normalized energy constant. -/
theorem parabolicEnergy_chi_squared_weighted_energy_coercivity
    {d : ℕ} {s lambda Λ : ℝ} {K : Kernel d}
    {D : Set (Space d)} {a b : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Λ K) (hlambda : 0 < lambda) (hΛ : lambda ≤ Λ)
    (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w →
      (lambda / 2) *
        (∫⁻ t in Ioo a b, ENNReal.ofReal ((χ t) ^ 2) *
          fractionalEnergy s univ univ (fun x => w (t, x))).toReal ≤
        ∫ t in Ioo a b, (χ t) ^ 2 * energyForm K t
          (fun x => w (t, x)) (fun x => w (t, x)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw
  have hsqmeas : Measurable (fun t => (χ t) ^ 2) := hχ.pow_const 2
  have hsq0 : ∀ t, 0 ≤ (χ t) ^ 2 := fun t => sq_nonneg (χ t)
  have hsq1 : ∀ t, (χ t) ^ 2 ≤ 1 := fun t =>
    unitInterval_sq_le_one (χ t) (hχ0 t) (hχ1 t)
  have hcoercive := parabolicEnergy_weighted_energy_coercivity
    hd hs0 hs1 hD hDb hK hlambda hΛ U w hw (fun t => (χ t) ^ 2)
      hsqmeas hsq0 hsq1
  exact hcoercive

end MathLeanDirichletHeatKernelBounds.Internal.Variational
