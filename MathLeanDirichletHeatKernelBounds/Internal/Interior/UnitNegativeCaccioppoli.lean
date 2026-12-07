module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCaccioppoliInputs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnforcedTruncatedMixedBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PositiveWeightedEndpoint
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! Pure real coefficient bookkeeping for the negative-level unit estimate. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open scoped ENNReal

/-- The derivative, near, and radial-tail errors from a unit weighted balance
are all paid for by the same actual low-set volume. -/
theorem negativeLevel_unit_weighted_error_bound
    {d : ℕ} (s delta rho sigma Cnear Ctime Lambda Ctail M low Jderiv Jnear Jfar : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1)
    (hnear0 : 0 ≤ Cnear) (htime0 : 0 ≤ Ctime) (hLambda0 : 0 ≤ Lambda)
    (htail0 : 0 ≤ Ctail) (_hM0 : 0 ≤ M) (hlow0 : 0 ≤ low)
    (hJderiv : Jderiv ≤ Ctime / (delta * (sigma - rho) ^ 2) * M ^ 2 * low)
    (hJnear : Jnear ≤ M ^ 2 * low)
    (hJfar : Jfar ≤ M ^ 2 *
      ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) * low) :
    Jderiv + Cnear * Lambda * (sigma - rho) ^ (-2 * s) * Jnear +
      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) * Jfar ≤
      (Ctime + Cnear * Lambda + Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail))) *
        delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * low := by
  have hgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hgp := unit_positiveLevel_gap_powers_le (d := d) s hs1 rho sigma hhalf hrs hsigma
  have htimeInv : 1 ≤ delta ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hdelta.le, Real.rpow_one]
    exact (one_le_inv₀ hdelta).2 hdelta1
  let gapPow : ℝ := (sigma - rho) ^ (-((d : ℝ) + 2))
  let scale : ℝ := M ^ 2 * low
  have hgapPow : 0 ≤ gapPow := by dsimp [gapPow]; positivity
  have hscale0 : 0 ≤ scale := by dsimp [scale]; positivity
  have hderivCoeff :
      Ctime / (delta * (sigma - rho) ^ 2) ≤ Ctime * delta ^ (-1 : ℝ) * gapPow := by
    dsimp [gapPow]
    calc
      _ = Ctime * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hdelta.le, Real.rpow_one,
          Real.rpow_neg hgap.le, Real.rpow_two]
        field_simp [hdelta.ne', hgap.ne']
      _ ≤ Ctime * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hgp.1 (mul_nonneg htime0 (by positivity))
  have hnearCoeff :
      Cnear * Lambda * (sigma - rho) ^ (-2 * s) ≤
        Cnear * Lambda * delta ^ (-1 : ℝ) * gapPow := by
    have hbase0 : 0 ≤ Cnear * Lambda := mul_nonneg hnear0 hLambda0
    dsimp [gapPow]
    calc
      _ ≤ Cnear * Lambda * (sigma - rho) ^ (-((d : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hgp.2.1 hbase0
      _ = (Cnear * Lambda * (sigma - rho) ^ (-((d : ℝ) + 2))) * 1 := by ring
      _ ≤ (Cnear * Lambda * (sigma - rho) ^ (-((d : ℝ) + 2))) *
          delta ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left htimeInv
          (mul_nonneg hbase0 (by positivity))
      _ = Cnear * Lambda * delta ^ (-1 : ℝ) *
          (sigma - rho) ^ (-((d : ℝ) + 2)) := by ring
  have hsigma0 : 0 < sigma := by linarith only [hhalf, hrs]
  have hp0 : 0 < (d : ℝ) + 2 * s := by positivity
  have hratio : 0 < 2 * sigma / (sigma - rho) := div_pos (by positivity) hgap
  have hratioBound : 2 * sigma / (sigma - rho) ≤ 2 / (sigma - rho) := by
    apply (div_le_div_iff₀ hgap hgap).2
    nlinarith only [hsigma, hgap]
  have hpower := Real.rpow_le_rpow hratio.le hratioBound hp0.le
  have hpowEq : (2 / (sigma - rho)) ^ ((d : ℝ) + 2 * s) =
      (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        (sigma - rho) ^ (-((d : ℝ) + 2 * s)) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hgap.le,
      Real.rpow_neg hgap.le, div_eq_mul_inv]
  have hfarBase :
      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) ≤
        Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * gapPow := by
    calc
      _ ≤ Lambda * (2 / (sigma - rho)) ^ ((d : ℝ) + 2 * s) :=
        mul_le_mul_of_nonneg_left hpower hLambda0
      _ = Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
          (sigma - rho) ^ (-((d : ℝ) + 2 * s)) := by rw [hpowEq]; ring
      _ ≤ _ := by
        dsimp [gapPow]
        exact mul_le_mul_of_nonneg_left hgp.2.2 (by positivity)
  let tailCoeff : ℝ := (1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)
  have htailCoeff : 0 ≤ tailCoeff := by dsimp [tailCoeff]; positivity
  have hfarCoeff :
      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) * tailCoeff ≤
        Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * tailCoeff *
          delta ^ (-1 : ℝ) * gapPow := by
    have hbase0 : 0 ≤ Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * tailCoeff :=
      mul_nonneg (by positivity) htailCoeff
    calc
      _ ≤ (Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * gapPow) * tailCoeff :=
        mul_le_mul_of_nonneg_right hfarBase htailCoeff
      _ = (Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * tailCoeff * gapPow) * 1 := by ring
      _ ≤ (Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * tailCoeff * gapPow) *
          delta ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left htimeInv (mul_nonneg hbase0 hgapPow)
      _ = _ := by ring
  have hscaleDeriv := mul_le_mul_of_nonneg_right hderivCoeff hscale0
  have hscaleNear := mul_le_mul_of_nonneg_right hnearCoeff hscale0
  have hscaleFar := mul_le_mul_of_nonneg_right hfarCoeff hscale0
  calc
    _ ≤ Ctime * delta ^ (-1 : ℝ) * gapPow * scale +
        Cnear * Lambda * delta ^ (-1 : ℝ) * gapPow * scale +
        Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * tailCoeff *
          delta ^ (-1 : ℝ) * gapPow * scale := by
      have hJderiv' : Jderiv ≤ Ctime * delta ^ (-1 : ℝ) * gapPow * scale := by
        apply hJderiv.trans
        simpa only [scale, mul_assoc] using hscaleDeriv
      have hJnear' : Cnear * Lambda * (sigma - rho) ^ (-2 * s) * Jnear ≤
          Cnear * Lambda * delta ^ (-1 : ℝ) * gapPow * scale := by
        exact (mul_le_mul_of_nonneg_left hJnear
          (mul_nonneg (mul_nonneg hnear0 hLambda0)
            (Real.rpow_nonneg hgap.le _))).trans hscaleNear
      have hJfar' : Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) * Jfar ≤
          Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * tailCoeff *
            delta ^ (-1 : ℝ) * gapPow * scale := by
        calc
          _ ≤ Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
              (M ^ 2 * tailCoeff * low) :=
            mul_le_mul_of_nonneg_left (by simpa [tailCoeff] using hJfar) (by positivity)
          _ = (Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
              tailCoeff) * scale := by dsimp [scale]; ring
          _ ≤ (Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * tailCoeff *
              delta ^ (-1 : ℝ) * gapPow) * scale := hscaleFar
          _ = _ := by dsimp [scale]
      exact add_le_add (add_le_add hJderiv' hJnear') hJfar'
    _ = _ := by dsimp [gapPow, scale, tailCoeff]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! Unit negative-level Caccioppoli estimate with fixed spatial and rising time cutoffs. The
errors are controlled by the low-set measure on the outer time cylinder. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace ContDiff

private theorem negativeLevel_lowset_section_fubini
    {d : ℕ} (I : Set ℝ) (N : Set (Space d))
    (hI : (volume : Measure ℝ) I < (⊤ : ℝ≥0∞))
    (hN : (volume : Measure (Space d)) N < (⊤ : ℝ≥0∞))
    (U : SpaceTime d → ℝ) (hU : Measurable U) (k : ℝ) :
    let S : Set (SpaceTime d) := {z | U z < k}
    let F : ℝ → ℝ := fun t =>
      ∫ x, S.indicator (fun _ : SpaceTime d => (1 : ℝ)) (t, x)
        ∂(volume : Measure (Space d)).restrict N
    Integrable F (volume.restrict I) ∧
      (∫ t, F t ∂(volume.restrict I)) =
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ N) S).toReal := by
  classical
  let S : Set (SpaceTime d) := {z | U z < k}
  let g : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  let μI : Measure ℝ := volume.restrict I
  let μN : Measure (Space d) := volume.restrict N
  let μ : Measure (SpaceTime d) := μI.prod μN
  let F : ℝ → ℝ := fun t => ∫ x, g (t, x) ∂μN
  have hS : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_lt hU measurable_const
  have hg : Measurable g := by
    dsimp [g]
    exact measurable_const.indicator hS
  have hI' : μI Set.univ < (⊤ : ℝ≥0∞) := by
    simpa [μI] using hI
  have hN' : μN Set.univ < (⊤ : ℝ≥0∞) := by
    simpa [μN] using hN
  let : IsFiniteMeasure μI := ⟨hI'⟩
  let : IsFiniteMeasure μN := ⟨hN'⟩
  let : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hgBound : ∀ᵐ z ∂μ, ‖g z‖ ≤ 1 := by
    filter_upwards [] with z
    by_cases hz : z ∈ S <;> simp [g, hz]
  have hgLp : MemLp g 2 μ :=
    MemLp.of_bound hg.aestronglyMeasurable 1 hgBound
  have hgInt : Integrable g μ := MemLp.integrable (by norm_num) hgLp
  have hFint : Integrable F μI := by
    dsimp [F, μI, μN]
    exact hgInt.integral_prod_left
  have hmeasure : (∫ z, g z ∂μ) = (μ S).toReal := by
    change (∫ z, S.indicator (1 : SpaceTime d → ℝ) z ∂μ) = (μ S).toReal
    exact integral_indicator_one hS
  have hprod : (∫ z, g z ∂μ) = ∫ t, F t ∂μI := by
    dsimp [F, μ, μI, μN]
    exact integral_prod g hgInt
  refine ⟨?_, ?_⟩
  · simpa only [F, μI, μN] using hFint
  · calc
      (∫ t, F t ∂μI) = ∫ z, g z ∂μ := hprod.symm
      _ = (μ S).toReal := hmeasure
      _ = ((volume : Measure (SpaceTime d)).restrict (I ×ˢ N) S).toReal := by
        rw [spacetime_restrict_eq_prod I N]

/-- Real endpoint values have finite extended norm, without invoking the default finiteness search.
-/
private theorem negativeLevel_interval_integrable_iff_of_le
    {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) :
    IntervalIntegrable f volume a b ↔ IntegrableOn f (Ioo a b) volume :=
  intervalIntegrable_iff_integrableOn_Ioo_of_le hab eNorm_ne_top eNorm_ne_top

private theorem negativeLevel_interval_integral_mono_ae
    {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b)
    (hfg : ∀ᵐ t ∂volume.restrict (Ioo a b), f t ≤ g t) :
    (∫ t in a..b, f t) ≤ ∫ t in a..b, g t := by
  have hfi := (negativeLevel_interval_integrable_iff_of_le hab).1 hf
  have hgi := (negativeLevel_interval_integrable_iff_of_le hab).1 hg
  have hi := integral_mono_ae hfi hgi hfg
  simpa only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] using hi

/-- Local L² and L¹ deficits are controlled by sections of the actual low set.
The measurable representative is constructed here and its set measure is restored. -/
private theorem negativeLevel_lowset_density_data
    {d : ℕ} (I Iouter : Set ℝ) (N : Set (Space d))
    (hIouterSubset : Iouter ⊆ I)
    (hIouterFinite : (volume : Measure ℝ) Iouter < (⊤ : ℝ≥0∞))
    (hNfinite : (volume : Measure (Space d)) N < (⊤ : ℝ≥0∞))
    (u : SpaceTime d → ℝ) (hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hNonnegN : ∀ᵐ z ∂volume.restrict (I ×ˢ N), 0 ≤ u z)
    (M : ℝ) (hM : 0 < M) (k : ℝ) (hkle : k ≤ M) :
    let v : SpaceTime d → ℝ := fun z => levelPositivePart (-k) (-u z)
    (∀ᵐ t ∂volume.restrict I, MemLp (fun x => v (t, x)) 2 (volume.restrict N)) ∧
    ∃ F : ℝ → ℝ, (∀ t, 0 ≤ F t) ∧ Integrable F (volume.restrict Iouter) ∧
      (∫ t, F t ∂volume.restrict Iouter) =
        ((volume.restrict (Iouter ×ˢ N)) {z | u z < k}).toReal ∧
      (∀ᵐ t ∂volume.restrict I, (∫ x in N, v (t, x) ^ 2) ≤ M ^ 2 * F t) ∧
      (∀ᵐ t ∂volume.restrict I, (∫ x in N, |v (t, x)|) ≤ M * F t) := by
  let w : SpaceTime d → ℝ := fun z => -u z
  let v : SpaceTime d → ℝ := fun z => levelPositivePart (-k) (w z)
  have hvEq (z : SpaceTime d) : v z = positivePart (k - u z) := by
    change max (w z - (-k)) 0 = max (k - u z) 0
    dsimp [w]
    congr 1
    ring
  let U : SpaceTime d → ℝ := hum.mk u
  have hUmeas : Measurable U := hum.measurable_mk
  have hUeq : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ univ)] U := hum.ae_eq_mk
  have hwMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := by
    change AEStronglyMeasurable (fun z => -u z) _
    exact hum.neg
  have hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz (-k)).continuous.comp_aestronglyMeasurable hwMeas
  have hvMeasN : AEStronglyMeasurable v
      ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod I N]
    exact hvMeas.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Subset.refl I) (subset_univ N)) le_rfl)
  have hBoundN : ∀ᵐ z ∂volume.restrict (I ×ˢ N), v z ≤ M := by
    filter_upwards [hNonnegN] with z hz
    rw [hvEq]
    change max (k - u z) 0 ≤ M
    exact max_le (le_trans (sub_le_self k hz) hkle) hM.le
  have hNonnegProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict N)), 0 ≤ u z := by
    rw [← spacetime_restrict_eq_prod I N]
    exact hNonnegN
  have hBoundProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict N)), v z ≤ M := by
    rw [← spacetime_restrict_eq_prod I N]
    exact hBoundN
  let : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr hNfinite.ne
  have hvSlices := hvMeasN.prodMk_left
  have hBoundSlices := Measure.ae_ae_of_ae_prod hBoundProd
  have hlocal : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => v (t, x)) 2 (volume.restrict N) := by
    filter_upwards [hvSlices, hBoundSlices] with t hmeas hbound
    apply MemLp.of_bound hmeas M
    filter_upwards [hbound] with x hx
    have hv0 : 0 ≤ v (t, x) := by
      rw [hvEq]
      exact le_max_right _ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hv0] using hx
  let S : Set (SpaceTime d) := {z | U z < k}
  let g : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  let F : ℝ → ℝ := fun t =>
    ∫ x, g (t, x) ∂(volume : Measure (Space d)).restrict N
  have hFdata := negativeLevel_lowset_section_fubini Iouter N hIouterFinite
    hNfinite U hUmeas k
  have hFInt : Integrable F (volume.restrict Iouter) := by
    simpa only [F, S, g] using hFdata.1
  have hFubini : (∫ t, F t ∂volume.restrict Iouter) =
      ((volume.restrict (Iouter ×ˢ N)) {z | U z < k}).toReal := by
    simpa only [F, S, g] using hFdata.2
  have hUeqOuter : u =ᵐ[volume.restrict (Iouter ×ˢ N)] U :=
    hUeq.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono hIouterSubset (subset_univ N)) le_rfl))
  have hLowEq :
      (volume.restrict (Iouter ×ˢ N)) {z | u z < k} =
        (volume.restrict (Iouter ×ˢ N)) {z | U z < k} := by
    apply measure_congr
    filter_upwards [hUeqOuter] with z hz
    simp only [hz]
  let lowVolume : ℝ := ((volume.restrict (Iouter ×ˢ N)) {z | u z < k}).toReal
  have hLowReal : (∫ t, F t ∂volume.restrict Iouter) = lowVolume := by
    calc
      _ = ((volume.restrict (Iouter ×ˢ N)) {z | U z < k}).toReal := hFubini
      _ = lowVolume := by
        dsimp [lowVolume]
        exact congrArg ENNReal.toReal hLowEq.symm
  have hFnonneg (t : ℝ) : 0 ≤ F t :=
    integral_nonneg (fun x => by by_cases hx : (t, x) ∈ S <;> simp [g, hx])
  have hGmeas : Measurable g := by
    dsimp [g, S]
    exact measurable_const.indicator (measurableSet_lt hUmeas measurable_const)
  have hGsection (t : ℝ) :
      AEStronglyMeasurable (fun x => g (t, x)) (volume.restrict N) :=
    (hGmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hGsectionLp (t : ℝ) :
      MemLp (fun x => g (t, x)) 2 (volume.restrict N) := by
    apply MemLp.of_bound (hGsection t) 1
    filter_upwards [] with x
    by_cases hx : (t, x) ∈ S <;> simp [g, hx]
  have hUeqN : u =ᵐ[((volume.restrict I).prod (volume.restrict N))] U := by
    rw [← spacetime_restrict_eq_prod I N]
    exact hUeq.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono (Subset.rfl) (subset_univ N)) le_rfl))
  have hLowSq : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict N)),
      v z ^ 2 ≤ M ^ 2 * g z := by
    filter_upwards [hUeqN, hNonnegProd] with z hEq hnonneg
    by_cases hlow : U z < k
    · have hval : v z = k - u z := by
        rw [hvEq, positivePart, hEq]
        exact max_eq_left (sub_nonneg.mpr hlow.le)
      have hvnonneg : 0 ≤ v z := le_max_right _ _
      have hvle : v z ≤ M := by
        rw [hval]
        exact le_trans (sub_le_self k hnonneg) hkle
      have hsq := pow_le_pow_left₀ hvnonneg hvle 2
      simpa [g, S, hlow] using hsq
    · have huge : k ≤ u z := by
        rw [hEq]
        exact le_of_not_gt hlow
      have hzero : v z = 0 := by
        rw [hvEq, positivePart, max_eq_right (sub_nonpos.mpr huge)]
      simp [g, S, hlow, hzero]
  have hLowOne : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict N)),
      |v z| ≤ M * g z := by
    filter_upwards [hUeqN, hNonnegProd] with z hEq hnonneg
    by_cases hlow : U z < k
    · have hval : v z = k - u z := by
        rw [hvEq, positivePart, hEq]
        exact max_eq_left (sub_nonneg.mpr hlow.le)
      have hv0 : 0 ≤ v z := by
        rw [hvEq]
        exact le_max_right _ _
      rw [abs_of_nonneg hv0, hval]
      change k - u z ≤ M * S.indicator (fun _ => (1 : ℝ)) z
      rw [Set.indicator_of_mem (show z ∈ S from hlow), mul_one]
      exact le_trans (sub_le_self k hnonneg) hkle
    · have huge : k ≤ u z := by rw [hEq]; exact le_of_not_gt hlow
      have hzero : v z = 0 := by
        rw [hvEq, positivePart, max_eq_right (sub_nonpos.mpr huge)]
      simp [g, S, hlow, hzero]
  let mass : ℝ → ℝ := fun t => ∫ x in N, v (t, x) ^ 2
  let l1 : ℝ → ℝ := fun t => ∫ x in N, |v (t, x)|
  have hMassLow : ∀ᵐ t ∂volume.restrict I,
      mass t ≤ M ^ 2 * F t := by
    have hLowSqSlices : ∀ᵐ t ∂volume.restrict I,
        ∀ᵐ x ∂volume.restrict N, v (t, x) ^ 2 ≤ M ^ 2 * g (t, x) :=
      Measure.ae_ae_of_ae_prod hLowSq
    filter_upwards [hlocal, hLowSqSlices] with t hvt hsq
    have hvSqInt : Integrable (fun x => v (t, x) ^ 2) (volume.restrict N) :=
      hvt.integrable_sq
    have hgInt : Integrable (fun x => g (t, x)) (volume.restrict N) :=
      MemLp.integrable (by norm_num) (hGsectionLp t)
    have hpoint : ∀ᵐ x ∂volume.restrict N,
        v (t, x) ^ 2 ≤ M ^ 2 * g (t, x) := hsq
    have hi := integral_mono_ae hvSqInt (hgInt.const_mul (M ^ 2)) hpoint
    simpa only [mass, F, integral_const_mul] using hi
  have hL1Low : ∀ᵐ t ∂volume.restrict I,
      l1 t ≤ M * F t := by
    have hLowOneSlices : ∀ᵐ t ∂volume.restrict I,
        ∀ᵐ x ∂volume.restrict N, |v (t, x)| ≤ M * g (t, x) :=
      Measure.ae_ae_of_ae_prod hLowOne
    filter_upwards [hlocal, hLowOneSlices] with t hvt hone
    have hvOne : MemLp (fun x => v (t, x)) 1 (volume.restrict N) :=
      hvt.mono_exponent (by norm_num)
    have hvAbsInt : Integrable (fun x => |v (t, x)|) (volume.restrict N) :=
      by simpa only [Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hvOne).norm
    have hgInt : Integrable (fun x => g (t, x)) (volume.restrict N) :=
      MemLp.integrable (by norm_num) (hGsectionLp t)
    have hpoint : ∀ᵐ x ∂volume.restrict N,
        |v (t, x)| ≤ M * g (t, x) := hone
    have hi := integral_mono_ae hvAbsInt (hgInt.const_mul M) hpoint
    simpa only [l1, F, integral_const_mul] using hi
  exact ⟨hlocal, F, hFnonneg, hFInt, hLowReal, hMassLow, hL1Low⟩

/-- Localize the three scalar error integrals to the support interval of the time cutoff. -/
private theorem negativeLevel_weighted_error_integrals
    (s delta rho sigma Ctime Ctail M : ℝ)
    (hdelta : 0 < delta) (hgap : 0 < sigma - rho) (hCtime : 0 < Ctime) (_hM : 0 < M)
    (a_le_sigmaStart : -delta ≤ -delta * sigma ^ (2 * s))
    (zeta : ℝ → ℝ) (hzetaSmooth : ContDiff ℝ 1 zeta)
    (hzetaRange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (hzetaZero : ∀ t, t ≤ -delta * sigma ^ (2 * s) → zeta t = 0)
    (hzetaDeriv : ∀ t, |deriv zeta t| ≤ Ctime / (delta * (sigma - rho) ^ 2))
    (pot mass far F : ℝ → ℝ)
    (hpotCont : ContinuousOn pot (Icc (-delta) 0)) (hPotNonneg : ∀ t, 0 ≤ pot t)
    (hMassInt : Integrable mass (volume.restrict (Ioo (-delta) 0)))
    (hFarInt : Integrable far (volume.restrict (Ioo (-delta) 0)))
    (hMassNonneg : ∀ t, 0 ≤ mass t) (hFarNonneg : ∀ t, 0 ≤ far t)
    (hFInt : Integrable F (volume.restrict (Ioo (-delta * sigma ^ (2 * s)) 0)))
    (_hFnonneg : ∀ t, 0 ≤ F t)
    (hPotentialLow : ∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
      pot t ≤ (1 / 2 : ℝ) * (M ^ 2 * F t))
    (hMassLow : ∀ᵐ t ∂volume.restrict (Ioo (-delta) 0), mass t ≤ M ^ 2 * F t)
    (hFarLow : ∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
      far t ≤ M ^ 2 * F t * ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail))) :
    let chi : ℝ → ℝ := fun t => zeta t ^ 2
    let low : ℝ := ∫ t in Ioo (-delta * sigma ^ (2 * s)) 0, F t ∂volume
    (∫ t in -delta..0, |deriv chi t| * pot t) ≤
        Ctime / (delta * (sigma - rho) ^ 2) * M ^ 2 * low ∧
    (∫ t in -delta..0, chi t * mass t) ≤ M ^ 2 * low ∧
    (∫ t in -delta..0, chi t * far t) ≤
      M ^ 2 * ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) * low := by
  let I : Set ℝ := Ioo (-delta) 0
  let Iouter : Set ℝ := Ioo (-delta * sigma ^ (2 * s)) 0
  let lowVolume : ℝ := ∫ t in Iouter, F t ∂volume
  have hIouterSubset : Iouter ⊆ I := Ioo_subset_Ioo a_le_sigmaStart le_rfl
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  have hchiC1 : ContDiff ℝ 1 chi := hzetaSmooth.pow 2
  have hChiRange (t : ℝ) : 0 ≤ chi t ∧ chi t ≤ 1 := by
    constructor
    · exact sq_nonneg _
    · exact (sq_le_one_iff₀ (hzetaRange t).1).2 (hzetaRange t).2
  have hChiDeriv (t : ℝ) :
      deriv chi t = 2 * zeta t * deriv zeta t := by
    have hd := (hzetaSmooth.differentiable (by norm_num) t).hasDerivAt.pow 2
    change HasDerivAt (fun t => zeta t ^ 2) _ t at hd
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd.deriv
  have hChiDerivBound (t : ℝ) :
      |deriv chi t| ≤ 2 * Ctime / (delta * (sigma - rho) ^ 2) := by
    rw [hChiDeriv, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hzetaRange t).1)]
    calc
      (2 * zeta t) * |deriv zeta t| ≤
          (2 * zeta t) * (Ctime / (delta * (sigma - rho) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hzetaDeriv t)
          (mul_nonneg (by norm_num) (hzetaRange t).1)
      _ ≤ 2 * (Ctime / (delta * (sigma - rho) ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (by nlinarith only [(hzetaRange t).2])
          (div_nonneg hCtime.le (mul_nonneg hdelta.le (sq_nonneg _)))
      _ = 2 * Ctime / (delta * (sigma - rho) ^ 2) := by ring
  have hChiDerivZero (t : ℝ) (ht : t < -delta * sigma ^ (2 * s)) :
      deriv chi t = 0 := by
    rw [hChiDeriv, hzetaZero t ht.le, mul_zero, zero_mul]
  have hIouterMeas : MeasurableSet Iouter := measurableSet_Ioo
  let H : ℝ → ℝ := Iouter.indicator F
  have hHInt : Integrable H volume := (integrable_indicator_iff hIouterMeas).2 hFInt
  have hHinterval : (∫ t in -delta..0, H t) = lowVolume := by
    rw [intervalIntegral.integral_of_le (by linarith : -delta ≤ (0 : ℝ)),
      integral_Ioc_eq_integral_Ioo]
    dsimp only [H]
    rw [setIntegral_indicator hIouterMeas]
    have hinter : Ioo (-delta) 0 ∩ Iouter = Iouter := by
      apply Set.inter_eq_right.mpr
      exact hIouterSubset
    rw [hinter]
  have hDerivativeBound : ∀ᵐ t ∂volume.restrict I,
      |deriv chi t| * pot t ≤
        (Ctime / (delta * (sigma - rho) ^ 2)) * M ^ 2 * H t := by
    have hnotStart : ∀ᵐ t ∂volume.restrict I,
        t ≠ -delta * sigma ^ (2 * s) := Measure.ae_ne _ _
    filter_upwards [hPotentialLow, hnotStart,
      ae_restrict_mem measurableSet_Ioo] with t hp htNot htI
    by_cases htin : t ∈ Iouter
    · dsimp only [H]
      rw [Set.indicator_of_mem htin]
      have hpot0 : 0 ≤ pot t := hPotNonneg t
      have hCoeff0 : 0 ≤ 2 * Ctime / (delta * (sigma - rho) ^ 2) := by
        positivity
      calc
        |deriv chi t| * pot t ≤
            (2 * Ctime / (delta * (sigma - rho) ^ 2)) *
              ((1 / 2 : ℝ) * (M ^ 2 * F t)) :=
          mul_le_mul (hChiDerivBound t) hp hpot0 hCoeff0
        _ = (Ctime / (delta * (sigma - rho) ^ 2)) * M ^ 2 * F t := by ring
    · have hlt : t < -delta * sigma ^ (2 * s) := by
        have ht0 : t < 0 := htI.2
        have hle : t ≤ -delta * sigma ^ (2 * s) :=
          le_of_not_gt (fun h => htin ⟨h, ht0⟩)
        exact lt_of_le_of_ne hle htNot
      rw [hChiDerivZero t hlt]
      simp [H, htin]
  have hMassPoint : ∀ᵐ t ∂volume.restrict I,
      chi t * mass t ≤ M ^ 2 * H t := by
    have hnotStart : ∀ᵐ t ∂volume.restrict I,
        t ≠ -delta * sigma ^ (2 * s) := Measure.ae_ne _ _
    filter_upwards [hMassLow, hnotStart,
      ae_restrict_mem measurableSet_Ioo] with t hm htNot htI
    by_cases htin : t ∈ Iouter
    · dsimp only [H]
      rw [Set.indicator_of_mem htin]
      have hmass0 : 0 ≤ mass t := hMassNonneg t
      calc
        chi t * mass t ≤ 1 * mass t :=
          mul_le_mul_of_nonneg_right (hChiRange t).2 hmass0
        _ = mass t := one_mul _
        _ ≤ M ^ 2 * F t := hm
    · have hlt : t < -delta * sigma ^ (2 * s) := by
        have ht0 : t < 0 := htI.2
        have hle : t ≤ -delta * sigma ^ (2 * s) :=
          le_of_not_gt (fun h => htin ⟨h, ht0⟩)
        exact lt_of_le_of_ne hle htNot
      have hz : zeta t = 0 := hzetaZero t hlt.le
      dsimp only [H]
      rw [Set.indicator_of_notMem htin]
      simp [chi, hz]
  have hFarPoint : ∀ᵐ t ∂volume.restrict I,
      chi t * far t ≤ M ^ 2 * H t *
        ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) := by
    have hnotStart : ∀ᵐ t ∂volume.restrict I,
        t ≠ -delta * sigma ^ (2 * s) := Measure.ae_ne _ _
    filter_upwards [hFarLow, hnotStart,
      ae_restrict_mem measurableSet_Ioo] with t hf htNot htI
    by_cases htin : t ∈ Iouter
    · dsimp only [H]
      rw [Set.indicator_of_mem htin]
      have hfar0 : 0 ≤ far t := hFarNonneg t
      calc
        chi t * far t ≤ 1 * far t :=
          mul_le_mul_of_nonneg_right (hChiRange t).2 hfar0
        _ = far t := one_mul _
        _ ≤ M ^ 2 * F t *
            ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) := hf
    · have hlt : t < -delta * sigma ^ (2 * s) := by
        have ht0 : t < 0 := htI.2
        have hle : t ≤ -delta * sigma ^ (2 * s) :=
          le_of_not_gt (fun h => htin ⟨h, ht0⟩)
        exact lt_of_le_of_ne hle htNot
      have hz : zeta t = 0 := hzetaZero t hlt.le
      dsimp only [H]
      rw [Set.indicator_of_notMem htin]
      simp [chi, hz]
  have hnearInt : IntervalIntegrable (fun t => chi t * mass t) volume (-delta) 0 := by
    apply (negativeLevel_interval_integrable_iff_of_le (by linarith : -delta ≤ (0 : ℝ))).2
    exact IntegrableOn.continuousOn_mul_of_subset
      ((hzetaSmooth.pow 2).continuous.continuousOn) hMassInt
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hfarInt : IntervalIntegrable (fun t => chi t * far t) volume (-delta) 0 := by
    apply (negativeLevel_interval_integrable_iff_of_le (by linarith : -delta ≤ (0 : ℝ))).2
    exact IntegrableOn.continuousOn_mul_of_subset
      ((hzetaSmooth.pow 2).continuous.continuousOn) hFarInt
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hderivPotInt : IntervalIntegrable
      (fun t => |deriv chi t| * pot t) volume (-delta) 0 := by
    apply (negativeLevel_interval_integrable_iff_of_le
      (by linarith : -delta ≤ (0 : ℝ))).2
    have hproduct : ContinuousOn
        (fun t => |deriv chi t| * pot t)
        (Icc (-delta) 0) :=
      hchiC1.continuous_deriv_one.abs.continuousOn.mul hpotCont
    exact (hproduct.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hHInterval : IntervalIntegrable H volume (-delta) 0 := hHInt.intervalIntegrable
  let Cderiv : ℝ := Ctime / (delta * (sigma - rho) ^ 2) * M ^ 2
  let Cmass : ℝ := M ^ 2
  let Cfar : ℝ := M ^ 2 * ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail))
  have hderivIntH : IntervalIntegrable (fun t => Cderiv * H t) volume (-delta) 0 :=
    hHInterval.const_mul _
  have hmassIntH : IntervalIntegrable (fun t => Cmass * H t) volume (-delta) 0 :=
    hHInterval.const_mul _
  have hfarIntH : IntervalIntegrable (fun t => Cfar * H t) volume (-delta) 0 :=
    hHInterval.const_mul _
  have hDderiv :
      (∫ t in -delta..0, |deriv chi t| * pot t) ≤
        Cderiv * lowVolume := by
    have h := negativeLevel_interval_integral_mono_ae
      (by linarith : -delta ≤ (0 : ℝ)) _ _ hderivPotInt hderivIntH hDerivativeBound
    rw [intervalIntegral.integral_const_mul, hHinterval] at h
    simpa only [Cderiv, mul_assoc] using h
  have hDmass : (∫ t in -delta..0, chi t * mass t) ≤ Cmass * lowVolume := by
    have h := negativeLevel_interval_integral_mono_ae
      (by linarith : -delta ≤ (0 : ℝ)) _ _ hnearInt hmassIntH hMassPoint
    rw [intervalIntegral.integral_const_mul, hHinterval] at h
    simpa only [Cmass, mul_assoc] using h
  have hDfar : (∫ t in -delta..0, chi t * far t) ≤ Cfar * lowVolume := by
    have h := negativeLevel_interval_integral_mono_ae
      (by linarith : -delta ≤ (0 : ℝ)) _ _ hfarInt hfarIntH
        (by
          filter_upwards [hFarPoint] with t ht
          calc
            chi t * far t ≤ M ^ 2 * H t *
                ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) := ht
            _ = Cfar * H t := by dsimp only [Cfar]; ring)
    rw [intervalIntegral.integral_const_mul, hHinterval] at h
    simpa only [Cfar, mul_assoc] using h
  exact ⟨hDderiv, hDmass, hDfar⟩

/-- Remove a nonnegative mixed density and identify the actual potential and energy functions. -/
private theorem negativeLevel_drop_mixed_endpoint
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b alpha A B : ℝ) (h : ℝ → H) (zeta pot energyV energy mass far mixed : ℝ → ℝ)
    (hpotEq : ∀ t, pot t = ‖h t‖ ^ 2 / 2) (hEnergyEq : ∀ t, energyV t = energy t)
    (hMixedNonneg : ∀ t, 0 ≤ mixed t)
    (hRaw : ∀ e ∈ Icc a b,
      zeta e ^ 2 * pot e - zeta a ^ 2 * pot a +
        alpha * (∫ t in a..e, zeta t ^ 2 * energyV t) +
        (∫ t in a..e, zeta t ^ 2 * mixed t) ≤
      (∫ t in a..e, deriv (fun t => zeta t ^ 2) t * pot t) +
        A * (∫ t in a..e, zeta t ^ 2 * mass t) +
        B * (∫ t in a..e, zeta t ^ 2 * far t)) :
    ∀ e ∈ Icc a b,
      zeta e ^ 2 * ‖h e‖ ^ 2 / 2 - zeta a ^ 2 * ‖h a‖ ^ 2 / 2 +
        alpha * (∫ t in a..e, zeta t ^ 2 * energy t) ≤
      (∫ t in a..e, deriv (fun t => zeta t ^ 2) t * (‖h t‖ ^ 2 / 2)) +
        A * (∫ t in a..e, zeta t ^ 2 * mass t) +
        B * (∫ t in a..e, zeta t ^ 2 * far t) := by
  intro e he
  have hraw := hRaw e he
  have hmix0 : 0 ≤ ∫ t in a..e, zeta t ^ 2 * mixed t :=
    intervalIntegral.integral_nonneg he.1 (fun t _ => mul_nonneg (sq_nonneg _) (hMixedNonneg t))
  have hweightedPot (t : ℝ) : zeta t ^ 2 * pot t = zeta t ^ 2 * ‖h t‖ ^ 2 / 2 := by
    rw [hpotEq]; ring
  rw [hweightedPot e, hweightedPot a] at hraw
  have hEFun : (fun t => zeta t ^ 2 * energyV t) =
      (fun t => zeta t ^ 2 * energy t) := by
    funext t
    rw [hEnergyEq t]
  have hDFun : (fun t => deriv (fun t => zeta t ^ 2) t * pot t) =
      (fun t => deriv (fun t => zeta t ^ 2) t * (‖h t‖ ^ 2 / 2)) := by
    funext t
    rw [hpotEq t]
  rw [hEFun, hDFun] at hraw
  exact (le_add_of_nonneg_right hmix0).trans hraw

/-- Convert the actual weighted endpoint balance into closed inner trace and inner energy bounds.
No upper error budget or desired response is an input. -/
private theorem negativeLevel_endpoint_inner_bounds
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b inner alpha A B : ℝ) (hab : a ≤ b) (hai : a ≤ inner) (_hib : inner ≤ b)
    (halpha : 0 < alpha) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ 1 zeta)
    (hzetaRange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1) (hzetaA : zeta a = 0)
    (hzetaOne : ∀ t, inner ≤ t → zeta t = 1)
    (pot energy mass far : ℝ → ℝ) (hpotentialEq : ∀ t, pot t = ‖h t‖ ^ 2 / 2)
    (hEnergyInt : IntegrableOn energy (Ioo a b) volume)
    (hMassInt : IntegrableOn mass (Ioo a b) volume)
    (hFarInt : IntegrableOn far (Ioo a b) volume)
    (hEnergyNonneg : ∀ t, 0 ≤ energy t) (hMassNonneg : ∀ t, 0 ≤ mass t)
    (hFarNonneg : ∀ t, 0 ≤ far t)
    (hbalanceForEndpoint : ∀ e ∈ Icc a b,
      zeta e ^ 2 * ‖h e‖ ^ 2 / 2 - zeta a ^ 2 * ‖h a‖ ^ 2 / 2 +
        alpha * (∫ t in a..e, zeta t ^ 2 * energy t) ≤
      (∫ t in a..e, deriv (fun t => zeta t ^ 2) t * (‖h t‖ ^ 2 / 2)) +
        A * (∫ t in a..e, zeta t ^ 2 * mass t) +
        B * (∫ t in a..e, zeta t ^ 2 * far t)) :
    let chi : ℝ → ℝ := fun t => zeta t ^ 2
    let D : ℝ := (∫ t in a..b, |deriv chi t| * pot t) +
      A * (∫ t in a..b, chi t * mass t) + B * (∫ t in a..b, chi t * far t)
    (∀ t ∈ Icc inner b, pot t ≤ D) ∧
      (∫ t in Ioo inner b, energy t ∂volume) ≤ D / alpha ∧
      IntegrableOn energy (Ioo inner b) volume := by
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  let Dbound : ℝ := (∫ t in a..b, |deriv chi t| * pot t) +
    A * (∫ t in a..b, chi t * mass t) + B * (∫ t in a..b, chi t * far t)
  have hendpoint := positiveWeightedEndpoint_sup_energy_le a b hab h hh
    zeta hzeta hzetaRange hzetaA alpha A B halpha hA hB
    energy mass far (fun _ => 0) hEnergyInt hMassInt hFarInt
    (integrable_zero ℝ ℝ (volume.restrict (Ioo a b)))
    (fun t _ => hEnergyNonneg t) (fun t _ => hMassNonneg t) (fun t _ => hFarNonneg t)
    (by simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using hbalanceForEndpoint)
  let Dactual : ℝ :=
    (∫ t in a..b, |deriv (fun t => zeta t ^ 2) t| * (‖h t‖ ^ 2 / 2)) +
      A * (∫ t in a..b, zeta t ^ 2 * mass t) +
      B * (∫ t in a..b, zeta t ^ 2 * far t) + ∫ t in a..b, |zeta t ^ 2 * (0 : ℝ)|
  have hDactualEq : Dactual = Dbound := by
    have hfun : (fun t => |deriv (fun t => zeta t ^ 2) t| * (‖h t‖ ^ 2 / 2)) =
        (fun t => |deriv chi t| * pot t) := by
      funext t
      rw [hpotentialEq t]
    dsimp only [Dactual, Dbound]
    rw [hfun]
    simp only [chi, mul_zero, abs_zero, intervalIntegral.integral_zero, add_zero]
  change 0 ≤ Dactual ∧ traceWeightedSup a b zeta h ≤ Dactual ∧
    alpha * (∫ t in a..b, chi t * energy t) ≤ Dactual ∧
    IntervalIntegrable (fun t => chi t * energy t) volume a b at hendpoint
  rw [hDactualEq] at hendpoint
  have hTraceSup := hendpoint.2.1
  have hWeightedEnergy := hendpoint.2.2.1
  have hWeightedIntegrable := hendpoint.2.2.2
  have htraceSpec := traceWeightedSup_spec hab zeta hzeta.continuous h hh
  have hPotentialFinal : ∀ t ∈ Icc inner b, pot t ≤ Dbound := by
    intro t ht
    have hsup := htraceSpec.2.1 t ⟨hai.trans ht.1, ht.2⟩
    rw [hpotentialEq t]
    simpa only [hzetaOne t ht.1, one_pow, one_mul] using hsup.trans hTraceSup
  have hIinnerSubset : Ioo inner b ⊆ Ioo a b := fun t ht => ⟨hai.trans_lt ht.1, ht.2⟩
  have hWeightedInner : (∫ t in Ioo inner b, energy t ∂volume) ≤
      ∫ t in a..b, chi t * energy t := by
    have hchiEOn : IntegrableOn (fun t => chi t * energy t) (Ioo a b) volume :=
      (negativeLevel_interval_integrable_iff_of_le hab).1 hWeightedIntegrable
    have hsmall : (∫ t in Ioo inner b, energy t ∂volume) =
        ∫ t in Ioo inner b, chi t * energy t ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [chi, hzetaOne t ht.1.le, one_pow, one_mul]
    rw [hsmall, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hchiEOn
      (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg (zeta t)) (hEnergyNonneg t)))
      hIinnerSubset.eventuallySubset
  have hratio : (∫ t in a..b, chi t * energy t) ≤ Dbound / alpha := by
    apply (le_div_iff₀ halpha).2
    simpa only [mul_comm] using hWeightedEnergy
  exact ⟨hPotentialFinal, hWeightedInner.trans hratio, hEnergyInt.mono_set hIinnerSubset⟩

private theorem negativeLevel_scale_time_cutoff {s delta rho sigma Ctime : ℝ}
    (hdelta : 0 < delta) (zeta0 : ℝ → ℝ)
    (hzeta0Smooth : ContDiff ℝ ∞ zeta0) (hzeta0Range : ∀ t, zeta0 t ∈ Icc (0 : ℝ) 1)
    (hzeta0Zero : ∀ t, t ≤ -sigma ^ (2 * s) → zeta0 t = 0)
    (hzeta0One : ∀ t, -rho ^ (2 * s) ≤ t → zeta0 t = 1)
    (hzeta0Deriv : ∀ t, |deriv zeta0 t| ≤ Ctime / (sigma - rho) ^ 2) :
    let zeta := fun t => zeta0 (t / delta)
    ContDiff ℝ ∞ zeta ∧
    (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t, t ≤ -delta * sigma ^ (2 * s) → zeta t = 0) ∧
    (∀ t, -delta * rho ^ (2 * s) ≤ t → zeta t = 1) ∧
    (∀ t, |deriv zeta t| ≤ Ctime / (delta * (sigma - rho) ^ 2)) := by
  intro zeta
  have hzetaSmooth : ContDiff ℝ ∞ zeta := by
    dsimp only [zeta]
    exact hzeta0Smooth.comp (contDiff_id.div_const delta)
  have hzetaRange (t : ℝ) : zeta t ∈ Icc (0 : ℝ) 1 := hzeta0Range (t / delta)
  have hzetaZero (t : ℝ) (ht : t ≤ -delta * sigma ^ (2 * s)) : zeta t = 0 := by
    dsimp [zeta]
    apply hzeta0Zero
    rw [div_le_iff₀ hdelta]
    nlinarith only [ht, hdelta]
  have hzetaOne (t : ℝ) (ht : -delta * rho ^ (2 * s) ≤ t) : zeta t = 1 := by
    dsimp [zeta]
    apply hzeta0One
    rw [le_div_iff₀ hdelta]
    nlinarith only [ht, hdelta]
  have hzetaDerivEq (t : ℝ) : deriv zeta t = deriv zeta0 (t / delta) / delta := by
    have hlinear : HasDerivAt (fun t : ℝ => t / delta) (1 / delta) t :=
      (hasDerivAt_id t).div_const delta
    have hstep : HasDerivAt zeta0 (deriv zeta0 (t / delta)) (t / delta) :=
      (hzeta0Smooth.differentiable (by norm_num) (t / delta)).hasDerivAt
    change deriv (fun t : ℝ => zeta0 (t / delta)) t = _
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm,
      mul_assoc, mul_one, one_mul] using (hstep.comp t hlinear).deriv
  have hzetaDeriv (t : ℝ) :
      |deriv zeta t| ≤ Ctime / (delta * (sigma - rho) ^ 2) := by
    rw [hzetaDerivEq, abs_div, abs_of_pos hdelta]
    have hb : |deriv zeta0 (t / delta)| ≤ Ctime / (sigma - rho) ^ 2 := by
      simpa only [Real.one_rpow, mul_one] using hzeta0Deriv (t / delta)
    have hb' : |deriv zeta0 (t / delta)| / delta ≤
        (Ctime / (sigma - rho) ^ 2) / delta :=
      div_le_div_of_nonneg_right hb hdelta.le
    calc
      |deriv zeta0 (t / delta)| / delta ≤
          (Ctime / (sigma - rho) ^ 2) / delta := hb'
      _ = Ctime / (delta * (sigma - rho) ^ 2) := by
        rw [div_div, mul_comm ((sigma - rho) ^ 2) delta]
  exact ⟨hzetaSmooth, hzetaRange, hzetaZero, hzetaOne, hzetaDeriv⟩

private theorem negativeLevel_time_geometry {s delta rho sigma : ℝ}
    (hs0 : 0 < s) (hdelta : 0 < delta) (hhalf : 1 / 2 ≤ rho)
    (hrs : rho < sigma) (hsigma : sigma ≤ 1) :
    0 < rho ∧ -delta ≤ -delta * sigma ^ (2 * s) ∧ -delta ≤ -delta * rho ^ (2 * s) := by
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hhalf.trans hrs.le)
  have hrho0 : 0 < rho := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
  have hrhoPow : rho ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hrho0.le (hrs.le.trans hsigma) (by linarith only [hs0])
  have hsigmaPow : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by linarith only [hs0])
  have a_le_sigmaStart : -delta ≤ -delta * sigma ^ (2 * s) := by
    have hmul := mul_le_mul_of_nonneg_left hsigmaPow hdelta.le
    linarith only [hmul]
  have a_le_rhoStart : -delta ≤ -delta * rho ^ (2 * s) := by
    have hmul := mul_le_mul_of_nonneg_left hrhoPow hdelta.le
    linarith only [hmul]
  exact ⟨hrho0, a_le_sigmaStart, a_le_rhoStart⟩

private theorem negativeLevel_actual_weighted_errors
    {d : ℕ} {s delta rho sigma Ctime Ctail k M : ℝ} {E : Set (Space d)}
    (hdelta : 0 < delta) (hgap : 0 < sigma - rho) (hCtime : 0 < Ctime)
    (hCtail : 0 < Ctail) (hM : 0 < M) (hkle : k ≤ M)
    (a_le_sigmaStart : -delta ≤ -delta * sigma ^ (2 * s))
    (eta : Space d → ℝ) (hetaRange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (zeta : ℝ → ℝ) (hzetaC1 : ContDiff ℝ 1 zeta)
    (hzetaRange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (hzetaZero : ∀ t, t ≤ -delta * sigma ^ (2 * s) → zeta t = 0)
    (hzetaDeriv : ∀ t, |deriv zeta t| ≤ Ctime / (delta * (sigma - rho) ^ 2))
    (u : SpaceTime d → ℝ) (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
    (hcont : ContinuousOn hlevel (Icc (-delta) 0)) :
    let I := Ioo (-delta) 0
    let N := Metric.ball (0 : Space d) sigma
    let Iouter := Ioo (-delta * sigma ^ (2 * s)) 0
    let w := fun z => -u z
    let v := fun z => levelPositivePart (-k) (w z)
    let mass := fun t => ∫ x in N, v (t, x) ^ 2
    let l1 := fun t => ∫ x in N, |v (t, x)|
    let far := fun t => l1 t * ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) 0 v t).toReal)
    let lowVolume := ((volume.restrict (Iouter ×ˢ N)) {z | u z < k}).toReal
    let chi := fun t => zeta t ^ 2
    E ⊆ N → AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ N), 0 ≤ u z) →
    (∀ z, v z = positivePart (k - u z)) →
    (∀ᵐ t ∂volume.restrict I, (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => eta x * v (t, x))) →
    (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d)
      (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
    (∀ t, tail s (1 / 2) (0 : Space d) (fun z => positivePart (k - u z)) t ≤
      tail s (1 / 2) (0 : Space d) (fun z => negativePart (u z)) t + ENNReal.ofReal (Ctail * k)) →
    Integrable mass (volume.restrict I) → Integrable far (volume.restrict I) →
    (∫ t in -delta..0, |deriv chi t| * positivePartPotential (hlevel t)) ≤
      Ctime / (delta * (sigma - rho) ^ 2) * M ^ 2 * lowVolume ∧
    (∫ t in -delta..0, chi t * mass t) ≤ M ^ 2 * lowVolume ∧
    (∫ t in -delta..0, chi t * far t) ≤
      M ^ 2 * ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) * lowVolume := by
  intro I N Iouter w v mass l1 far lowVolume chi hEN hum hNonnegN hvEq hpositive
    hTailMinus hTailShift hMassData hFarData
  have hIouterSubset : Iouter ⊆ I := fun t ht => ⟨a_le_sigmaStart.trans_lt ht.1, ht.2⟩
  have hdensity := negativeLevel_lowset_density_data I Iouter N hIouterSubset
    measure_Ioo_lt_top measure_ball_lt_top u hum hNonnegN M hM k hkle
  have hlocal := hdensity.1
  let F : ℝ → ℝ := Classical.choose hdensity.2
  have hFfacts := Classical.choose_spec hdensity.2
  have hFnonneg := hFfacts.1
  have hFInt := hFfacts.2.1
  have hLowReal := hFfacts.2.2.1
  have hMassLow := hFfacts.2.2.2.1
  have hL1Low := hFfacts.2.2.2.2
  have hpotMass := positiveLevel_cutoff_trace_potential_le_mass
    I E N hEN eta hetaRange (fun z => -u z) (-k) hlevel hpositive hlocal
  have hPotentialLow : ∀ᵐ t ∂volume.restrict I,
      positivePartPotential (hlevel t) ≤ (1 / 2 : ℝ) * (M ^ 2 * F t) := by
    filter_upwards [hpotMass, hMassLow] with t hpot hmass
    exact hpot.trans (mul_le_mul_of_nonneg_left hmass (by norm_num))
  have hTailVBound : ∀ᵐ t ∂volume.restrict I,
      tail s (1 / 2) (0 : Space d) v t ≤
        ENNReal.ofReal ((1 + Ctail) * M) := by
    filter_upwards [hTailMinus] with t ht
    calc
      _ = tail s (1 / 2) (0 : Space d)
          (fun z => positivePart (k - u z)) t := by
            apply congrArg (fun f => tail s (1 / 2) (0 : Space d) f t)
            funext z
            exact hvEq z
      _ ≤ tail s (1 / 2) (0 : Space d)
          (fun z => negativePart (u z)) t + ENNReal.ofReal (Ctail * k) :=
            hTailShift t
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal (Ctail * M) :=
            add_le_add ht (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hkle hCtail.le))
      _ = ENNReal.ofReal ((1 + Ctail) * M) := by
            rw [← ENNReal.ofReal_add hM.le (mul_nonneg hCtail.le hM.le)]
            congr 1
            ring
  have hTailVReal : ∀ᵐ t ∂volume.restrict I,
      (tail s (1 / 2) (0 : Space d) v t).toReal ≤ (1 + Ctail) * M := by
    filter_upwards [hTailVBound] with t ht
    have hfinite : tail s (1 / 2) (0 : Space d) v t < (⊤ : ℝ≥0∞) :=
      ht.trans_lt ENNReal.ofReal_lt_top
    have hr := (ENNReal.toReal_le_toReal hfinite.ne ENNReal.ofReal_ne_top).2 ht
    have hb : 0 ≤ (1 + Ctail) * M := mul_nonneg (by positivity) hM.le
    rw [ENNReal.toReal_ofReal hb] at hr
    exact hr
  have hFarLow : ∀ᵐ t ∂volume.restrict I,
      far t ≤ M ^ 2 * F t *
        ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) := by
    have hRad : 0 ≤ (1 / 2 : ℝ) ^ (-2 * s) := Real.rpow_nonneg (by norm_num) _
    filter_upwards [hL1Low, hTailVReal] with t hl ht
    dsimp [far]
    have hl0 : 0 ≤ M * F t := mul_nonneg hM.le (hFnonneg t)
    have ht0 : 0 ≤ (1 / 2 : ℝ) ^ (-2 * s) *
        (tail s (1 / 2) (0 : Space d) v t).toReal :=
      mul_nonneg hRad ENNReal.toReal_nonneg
    calc
      _ ≤ (M * F t) * ((1 / 2 : ℝ) ^ (-2 * s) * ((1 + Ctail) * M)) :=
        mul_le_mul hl (mul_le_mul_of_nonneg_left ht hRad)
          ht0 hl0
      _ = _ := by ring
  have hMassInt : Integrable mass (volume.restrict I) := by
    simpa only [mass, N, v] using hMassData
  have hFarInt : Integrable far (volume.restrict I) := by
    simpa only [far, l1, N, v, one_div] using hFarData
  have hpotCont : ContinuousOn (fun t => positivePartPotential (hlevel t))
      (Icc (-delta) 0) := contDiff_positivePartPotential.continuous.comp_continuousOn hcont
  have hMassNonneg (t : ℝ) : 0 ≤ mass t := integral_nonneg (fun x => sq_nonneg (v (t, x)))
  have hFarNonneg (t : ℝ) : 0 ≤ far t :=
    mul_nonneg (integral_nonneg (fun x => abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) ENNReal.toReal_nonneg)
  have herrors := negativeLevel_weighted_error_integrals s delta rho sigma Ctime Ctail M
    hdelta hgap hCtime hM a_le_sigmaStart zeta hzetaC1 hzetaRange hzetaZero hzetaDeriv
    (fun t => positivePartPotential (hlevel t)) mass far F hpotCont
    (fun t => by unfold positivePartPotential; positivity)
    hMassInt hFarInt hMassNonneg hFarNonneg hFInt hFnonneg hPotentialLow hMassLow hFarLow
  have hDderiv : (∫ t in -delta..0, |deriv chi t| * positivePartPotential (hlevel t)) ≤
      Ctime / (delta * (sigma - rho) ^ 2) * M ^ 2 * lowVolume := by
    have hb := herrors.1
    rw [hLowReal] at hb
    exact hb
  have hDmass : (∫ t in -delta..0, chi t * mass t) ≤ M ^ 2 * lowVolume := by
    have hb := herrors.2.1
    rw [hLowReal] at hb
    exact hb
  have hDfar : (∫ t in -delta..0, chi t * far t) ≤
      M ^ 2 * ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) * lowVolume := by
    have hb := herrors.2.2
    rw [hLowReal] at hb
    exact hb
  exact ⟨hDderiv, hDmass, hDfar⟩

private theorem negativeLevel_unit_endpoint_result
    (d : ℕ) {s delta rho sigma Cnear Ctime Lambda Ctail M lowVolume lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1)
    (hlambda : 0 < lambda) (hCnear : 0 < Cnear) (hCtime : 0 < Ctime)
    (hLambda0 : 0 ≤ Lambda) (hCtail : 0 < Ctail) (hM : 0 < M)
    (hLowVolumeNonneg : 0 ≤ lowVolume)
    (a_le_sigmaStart : -delta ≤ -delta * sigma ^ (2 * s))
    (a_le_rhoStart : -delta ≤ -delta * rho ^ (2 * s)) (hrho0 : 0 < rho)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (htrace : ℝ → X) (hpotentialCont : ContinuousOn htrace (Icc (-delta) 0))
    (zeta : ℝ → ℝ) (hzetaC1 : ContDiff ℝ 1 zeta)
    (hzetaRange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (hzetaZero : ∀ t, t ≤ -delta * sigma ^ (2 * s) → zeta t = 0)
    (hzetaOne : ∀ t, -delta * rho ^ (2 * s) ≤ t → zeta t = 1)
    (pot energyV energy mass far mixed : ℝ → ℝ)
    (hpotentialEq : ∀ t, pot t = ‖htrace t‖ ^ 2 / 2)
    (hEnergyEq : ∀ t, energyV t = energy t)
    (hMixedNonneg : ∀ t, 0 ≤ mixed t)
    (hEnergyNonneg : ∀ t, 0 ≤ energy t)
    (hMassNonneg : ∀ t, 0 ≤ mass t) (hFarNonneg : ∀ t, 0 ≤ far t) :
    let I := Ioo (-delta) 0
    let Iinner := Ioo (-delta * rho ^ (2 * s)) 0
    let chi := fun t => zeta t ^ 2
    let nearCoeff := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let farCoeff := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    let Cbase := Ctime + Cnear * Lambda +
      Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)
    let C := Cbase * (1 + 2 / lambda)
    Integrable energy (volume.restrict I) →
    Integrable mass (volume.restrict I) → Integrable far (volume.restrict I) →
    (∀ e ∈ Icc (-delta) 0,
      zeta e ^ 2 * pot e - zeta (-delta) ^ 2 * pot (-delta) +
        (lambda / 2) * (∫ t in -delta..e, zeta t ^ 2 * energyV t) +
        (∫ t in -delta..e, zeta t ^ 2 * mixed t) ≤
      (∫ t in -delta..e, deriv (fun t => zeta t ^ 2) t * pot t) +
        nearCoeff * (∫ t in -delta..e, zeta t ^ 2 * mass t) +
        farCoeff * (∫ t in -delta..e, zeta t ^ 2 * far t)) →
    ((∫ t in -delta..0, |deriv chi t| * pot t) ≤
      Ctime / (delta * (sigma - rho) ^ 2) * M ^ 2 * lowVolume) →
    ((∫ t in -delta..0, chi t * mass t) ≤ M ^ 2 * lowVolume) →
    ((∫ t in -delta..0, chi t * far t) ≤
      M ^ 2 * ((1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)) * lowVolume) →
    IntegrableOn energy Iinner volume ∧
    (∀ t ∈ Icc (-delta * rho ^ (2 * s)) 0,
      pot t ≤ C * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume) ∧
    (∫ t in Iinner, energy t ∂volume) ≤
      C * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume := by
  intro I Iinner chi nearCoeff farCoeff Cbase C
    hFracActual hMassInt hFarInt hRaw hDderiv hDmass hDfar
  have hab : (-delta : ℝ) < 0 := neg_lt_zero.mpr hdelta
  have hgap := sub_pos.mpr hrs
  have hsigma0 := hrho0.trans hrs
  have hnear0 : 0 ≤ nearCoeff := by dsimp [nearCoeff]; positivity
  have hfar0 : 0 ≤ farCoeff := by dsimp [farCoeff]; positivity
  have hCbase : 0 < Cbase := by dsimp [Cbase]; positivity
  have hbalanceForEndpoint := negativeLevel_drop_mixed_endpoint (-delta) 0 (lambda / 2)
    nearCoeff farCoeff htrace zeta pot
    energyV energy mass far mixed hpotentialEq
    hEnergyEq
    hMixedNonneg hRaw
  let Dbound : ℝ :=
    (∫ t in -delta..0, |deriv chi t| * pot t) +
      nearCoeff * (∫ t in -delta..0, chi t * mass t) +
      farCoeff * (∫ t in -delta..0, chi t * far t)
  have hInnerStartLe : -delta * rho ^ (2 * s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdelta.le) (Real.rpow_nonneg hrho0.le _)
  have hendpoint := negativeLevel_endpoint_inner_bounds (-delta) 0 (-delta * rho ^ (2 * s))
    (lambda / 2) nearCoeff farCoeff hab.le a_le_rhoStart hInnerStartLe (by positivity) hnear0 hfar0
    htrace hpotentialCont zeta hzetaC1 hzetaRange (hzetaZero (-delta) a_le_sigmaStart) hzetaOne
    pot energy mass far hpotentialEq
    hFracActual hMassInt hFarInt hEnergyNonneg hMassNonneg hFarNonneg
    hbalanceForEndpoint
  have hDleRaw := negativeLevel_unit_weighted_error_bound
    (d := d) s delta rho sigma Cnear Ctime Lambda Ctail M lowVolume
    (∫ t in -delta..0, |deriv chi t| * pot t)
    (∫ t in -delta..0, chi t * mass t)
    (∫ t in -delta..0, chi t * far t)
    hs0 hs1 hdelta hdelta1 hhalf hrs (by linarith only [hsigma])
    hCnear.le hCtime.le hLambda0 hCtail.le hM.le hLowVolumeNonneg
    hDderiv hDmass hDfar
  have hDle : Dbound ≤
      Cbase * delta ^ (-1 : ℝ) *
        (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume := by
    simpa only [Dbound, Cbase, nearCoeff, farCoeff, mul_assoc] using hDleRaw
  have hPotentialFinal : ∀ t ∈ Icc (-delta * rho ^ (2 * s)) 0,
      pot t ≤
        C * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume := by
    intro t ht
    have hbound : pot t ≤ Dbound := hendpoint.1 t ht
    have hCfactor : Cbase ≤ C := by
      dsimp [C]
      calc
        Cbase = Cbase * 1 := (mul_one _).symm
        _ ≤ Cbase * (1 + 2 / lambda) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hCbase.le
    have htarget : Dbound ≤ C * delta ^ (-1 : ℝ) *
        (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume := by
      apply hDle.trans
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCfactor
        (mul_nonneg (Real.rpow_nonneg hdelta.le _) (mul_nonneg
          (Real.rpow_nonneg hgap.le _) (mul_nonneg (sq_nonneg M) hLowVolumeNonneg)))
    exact hbound.trans htarget
  have hEnergyBound :
      (∫ t in Iinner, energy t ∂volume) ≤
        C * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume := by
    have hinner : (∫ t in Iinner, energy t ∂volume) ≤ Dbound / (lambda / 2) := hendpoint.2.1
    have hconvert : Dbound / (lambda / 2) ≤
        C * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume := by
      have hscale : 1 / (lambda / 2) = 2 / lambda := by field_simp [hlambda.ne']
      rw [div_eq_mul_inv, show (lambda / 2)⁻¹ = 2 / lambda by simpa only [one_div] using hscale]
      dsimp [C]
      have hfactor : 2 / lambda ≤ 1 + 2 / lambda := by linarith
      calc
        Dbound * (2 / lambda) ≤
            Cbase * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume *
              (2 / lambda) :=
          mul_le_mul_of_nonneg_right hDle (by positivity)
        _ ≤ Cbase * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume *
              (1 + 2 / lambda) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = _ := by ring
    exact hinner.trans hconvert
  exact ⟨hendpoint.2.2, hPotentialFinal, hEnergyBound⟩

private theorem negativeLevel_trace_transfer {d : ℕ} {s k : ℝ}
    {I : Set ℝ} {E : Set (Space d)} (eta : Space d → ℝ) (u : SpaceTime d → ℝ)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)) (P : ParabolicEnergy d s E I) :
    let v := fun z => levelPositivePart (-k) (-u z)
    (∀ z, v z = positivePart (k - u z)) →
    (∀ᵐ t ∂volume.restrict I, (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => eta x * (-u (t, x) - (-k)))) →
    (∀ᵐ t ∂volume.restrict I, (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => eta x * v (t, x))) →
    ParabolicEnergy.Represents P (fun z => eta z.2 * v z) →
    (∀ᵐ t ∂volume.restrict I, (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => eta x * (k - u (t, x)))) ∧
    (∀ᵐ t ∂volume.restrict I, (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => eta x * positivePart (k - u (t, x)))) ∧
    ParabolicEnergy.Represents P (fun z => eta z.2 * positivePart (k - u z)) := by
  intro v hvEq hshift hpositive hPrep
  have hshiftRaw : ∀ᵐ t ∂volume.restrict I,
      (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * (k - u (t, x))) := by
    filter_upwards [hshift] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg (fun y : ℝ => eta x * y) (by ring))
  have hpositiveActual : ∀ᵐ t ∂volume.restrict I,
      (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * positivePart (k - u (t, x))) := by
    filter_upwards [hpositive] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg (fun y : ℝ => eta x * y) (hvEq (t, x)))
  have hPrepV : ParabolicEnergy.Represents P (fun z => eta z.2 * v z) := hPrep
  have hPrepActual : ParabolicEnergy.Represents P
      (fun z => eta z.2 * positivePart (k - u z)) := by
    simpa only [hvEq] using hPrepV
  exact ⟨hshiftRaw, hpositiveActual, hPrepActual⟩

private theorem negativeLevel_actual_bounds {d : ℕ}
    {s delta rho sigma Cnear Ctime Lambda Ctail M lambda k : ℝ} {E : Set (Space d)}
    (hs0 : 0 < s) (hs1 : s < 1) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1)
    (hlambda : 0 < lambda) (hCnear : 0 < Cnear) (hCtime : 0 < Ctime)
    (hLambda0 : 0 ≤ Lambda) (hCtail : 0 < Ctail) (hM : 0 < M) (hkle : k ≤ M)
    (a_le_sigmaStart : -delta ≤ -delta * sigma ^ (2 * s))
    (a_le_rhoStart : -delta ≤ -delta * rho ^ (2 * s)) (hrho0 : 0 < rho)
    (eta : Space d → ℝ) (hetaRange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (zeta : ℝ → ℝ) (hzetaSmooth : ContDiff ℝ ∞ zeta)
    (hzetaRange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (hzetaZero : ∀ t, t ≤ -delta * sigma ^ (2 * s) → zeta t = 0)
    (hzetaOne : ∀ t, -delta * rho ^ (2 * s) ≤ t → zeta t = 1)
    (hzetaDeriv : ∀ t, |deriv zeta t| ≤ Ctime / (delta * (sigma - rho) ^ 2))
    (K : Kernel d) (u : SpaceTime d → ℝ) (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
    (hcont : ContinuousOn hlevel (Icc (-delta) 0)) :
    let I := Ioo (-delta) 0
    let Iinner := Ioo (-delta * rho ^ (2 * s)) 0
    let Iouter := Ioo (-delta * sigma ^ (2 * s)) 0
    let N := Metric.ball (0 : Space d) sigma
    let B := Metric.ball (0 : Space d) 1
    let w := fun z => -u z
    let v := fun z => levelPositivePart (-k) (w z)
    let mass := fun t => ∫ x in N, v (t, x) ^ 2
    let l1 := fun t => ∫ x in N, |v (t, x)|
    let far := fun t => l1 t * ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) 0 v t).toReal)
    let lowVolume := ((volume.restrict (Iouter ×ˢ N)) {z | u z < k}).toReal
    let energy := fun t => (fractionalEnergy s univ univ
      (fun x => eta x * positivePart (k - u (t, x)))).toReal
    let energyV := fun t => (fractionalEnergy s univ univ (fun x => eta x * v (t, x))).toReal
    let nearCoeff := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let farCoeff := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    let mixed := fun t => (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
      (∫ x in Metric.ball 0 rho, v (t, x)) *
      (∫ y in Metric.ball 0 rho, negativePart (w (t, y) - (-k)))
    let Cbase := Ctime + Cnear * Lambda +
      Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)
    let C := Cbase * (1 + 2 / lambda)
    E ⊆ N → IsWeakSolution s K I B u 0 →
    (∀ᵐ z ∂volume.restrict (I ×ˢ B), 0 ≤ u z) →
    (∀ z, v z = positivePart (k - u z)) →
    (∀ᵐ t ∂volume.restrict I, (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => eta x * v (t, x))) →
    (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d)
      (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
    (∀ t, tail s (1 / 2) (0 : Space d) (fun z => positivePart (k - u z)) t ≤
      tail s (1 / 2) (0 : Space d) (fun z => negativePart (u z)) t + ENNReal.ofReal (Ctail * k)) →
    Integrable energyV (volume.restrict I) →
    Integrable mass (volume.restrict I) → Integrable far (volume.restrict I) →
    (∀ t, 0 ≤ mixed t) →
    (∀ e ∈ Icc (-delta) 0,
      zeta e ^ 2 * positivePartPotential (hlevel e) -
        zeta (-delta) ^ 2 * positivePartPotential (hlevel (-delta)) +
        (lambda / 2) * (∫ t in -delta..e, zeta t ^ 2 * energyV t) +
        (∫ t in -delta..e, zeta t ^ 2 * mixed t) ≤
      (∫ t in -delta..e, deriv (fun t => zeta t ^ 2) t * positivePartPotential (hlevel t)) +
        nearCoeff * (∫ t in -delta..e, zeta t ^ 2 * mass t) +
        farCoeff * (∫ t in -delta..e, zeta t ^ 2 * far t)) →
    Integrable energy (volume.restrict I) ∧ IntegrableOn energy Iinner volume ∧
    (∀ t ∈ Icc (-delta * rho ^ (2 * s)) 0,
      positivePartPotential (hlevel t) ≤
        C * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume) ∧
    (∫ t in Iinner, energy t ∂volume) ≤
      C * delta ^ (-1 : ℝ) * (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 * lowVolume := by
  intro I Iinner Iouter N B w v mass l1 far lowVolume energy energyV nearCoeff farCoeff mixed
    Cbase C
    hEN hu hnonneg hvEq hpositive hTailMinus hTailShift hFracIntegrable hMassData hFarData
    hMixedNonneg hRaw
  have hgap := sub_pos.mpr hrs
  have hNB : N ⊆ B := Metric.ball_subset_ball hsigma
  have hCutEq (t : ℝ) : (fun x => eta x * v (t, x)) =
      (fun x => eta x * positivePart (k - u (t, x))) := by
    funext x
    exact congrArg (fun y : ℝ => eta x * y) (hvEq (t, x))
  have hFracActual : Integrable (fun t =>
      (fractionalEnergy s univ univ
        (fun x => eta x * positivePart (k - u (t, x)))).toReal)
      (volume.restrict I) := by
    exact hFracIntegrable.congr (Filter.Eventually.of_forall fun t =>
      congrArg (fun f : Space d → ℝ => (fractionalEnergy s univ univ f).toReal) (hCutEq t))
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have hNonnegN : ∀ᵐ z ∂volume.restrict (I ×ˢ N), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono (Subset.refl I) hNB) hnonneg
  have hLowVolumeNonneg : 0 ≤ lowVolume := ENNReal.toReal_nonneg
  let htrace : ℝ → Lp ℝ 2 (volume.restrict E) := fun t => positivePartL2 (hlevel t)
  have hpotentialEq (t : ℝ) :
      positivePartPotential (hlevel t) = ‖htrace t‖ ^ 2 / 2 := by
    dsimp [positivePartPotential, htrace]
    ring
  have hMassInt : Integrable mass (volume.restrict I) := by
    simpa only [mass, N, v] using hMassData
  have hFarInt : Integrable far (volume.restrict I) := by
    simpa only [far, l1, N, v, one_div] using hFarData
  have hzetaC1 : ContDiff ℝ 1 zeta := hzetaSmooth.of_le (by simp)
  have hMassNonneg (t : ℝ) : 0 ≤ mass t := integral_nonneg (fun x => sq_nonneg (v (t, x)))
  have hFarNonneg (t : ℝ) : 0 ≤ far t :=
    mul_nonneg (integral_nonneg (fun x => abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) ENNReal.toReal_nonneg)
  obtain ⟨hDderiv, hDmass, hDfar⟩ := negativeLevel_actual_weighted_errors
    hdelta hgap hCtime hCtail hM hkle a_le_sigmaStart eta hetaRange zeta hzetaC1
    hzetaRange hzetaZero hzetaDeriv u hlevel hcont hEN hum hNonnegN hvEq hpositive
    hTailMinus hTailShift hMassInt hFarInt
  have hpotentialCont : ContinuousOn htrace (Icc (-delta) 0) :=
    positivePartL2_continuous.comp_continuousOn hcont
  obtain ⟨hEnergyActual, hPotentialFinal, hEnergyBound⟩ :=
    negativeLevel_unit_endpoint_result d hs0 hs1 hdelta hdelta1 hhalf hrs hsigma
      hlambda hCnear hCtime hLambda0 hCtail hM hLowVolumeNonneg a_le_sigmaStart a_le_rhoStart
      hrho0 htrace hpotentialCont zeta hzetaC1 hzetaRange hzetaZero hzetaOne
      (fun t => positivePartPotential (hlevel t)) energyV energy mass far mixed hpotentialEq
      (fun t => congrArg (fun f : Space d → ℝ =>
        (fractionalEnergy s univ univ f).toReal) (hCutEq t))
      hMixedNonneg (fun _ => ENNReal.toReal_nonneg) hMassNonneg hFarNonneg
      hFracActual hMassInt hFarInt hRaw hDderiv hDmass hDfar
  exact ⟨hFracActual, hEnergyActual, hPotentialFinal, hEnergyBound⟩

theorem publicWeak_unit_negative_level_caccioppoli_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C Cchi Ctime : ℝ, 0 < C ∧ 0 < Cchi ∧ 0 < Ctime ∧
      ∀ (delta rho sigma : ℝ), 0 < delta → delta ≤ 1 →
        1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      ∃ eta : Space d → ℝ, ∃ zeta : ℝ → ℝ,
        ContDiff ℝ ∞ eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) ∧
        LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ContDiff ℝ ∞ zeta ∧
        (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ -delta * sigma ^ (2 * s) → zeta t = 0) ∧
        (∀ t, -delta * rho ^ (2 * s) ≤ t → zeta t = 1) ∧
        (∀ t, |deriv zeta t| ≤ Ctime / (delta * (sigma - rho) ^ 2)) ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-delta) 0) (Metric.ball (0 : Space d) 1)
          u (fun _ => 0) →
        MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
          (volume.restrict (Ioo (-delta) 0)) →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 1), 0 ≤ u z) →
      ∀ M : ℝ, 0 < M →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          tail s (1 / 2) (0 : Space d) (fun z => negativePart (u z)) t ≤
            ENNReal.ofReal M) →
      ∀ k : ℝ, 0 ≤ k → k ≤ M →
        let a : ℝ := -delta
        let b : ℝ := 0
        let I : Set ℝ := Ioo a b
        let Iinner : Set ℝ := Ioo (-delta * rho ^ (2 * s)) b
        let Iouter : Set ℝ := Ioo (-delta * sigma ^ (2 * s)) b
        let theta : ℝ := (rho + 3 * sigma) / 4
        let E : Set (Space d) := Metric.ball (0 : Space d) theta
        let N : Set (Space d) := Metric.ball (0 : Space d) sigma
        letI : NormedAddCommGroup (HsZero d s E) := inferInstance
        letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
        ∃ hlevel : ℝ → Lp ℝ 2 (volume.restrict E),
        ∃ P : ParabolicEnergy d s E I,
        ∃ hdef : ℝ → Lp ℝ 2 (volume.restrict E),
          ContinuousOn hlevel (Icc a b) ∧
          (∀ᵐ t ∂volume.restrict I,
            (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
              (fun x => eta x * (k - u (t, x)))) ∧
          hdef = (fun t => positivePartL2 (hlevel t)) ∧
          ContinuousOn hdef (Icc a b) ∧
          (∀ᵐ t ∂volume.restrict I,
            (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
              (fun x => eta x * positivePart (k - u (t, x)))) ∧
          ParabolicEnergy.Represents P
            (fun z => eta z.2 * positivePart (k - u z)) ∧
          (∀ᵐ t ∂volume.restrict I,
            HsZero.toL2Domain s E (P.val.1 t) = hdef t) ∧
          AbsolutelyContinuousOnInterval
            (fun t => positivePartPotential (hlevel t)) a b ∧
          Integrable (fun t =>
            (fractionalEnergy s univ univ
              (fun x => eta x * positivePart (k - u (t, x)))).toReal)
            (volume.restrict I) ∧
          IntegrableOn (fun t =>
            (fractionalEnergy s univ univ
              (fun x => eta x * positivePart (k - u (t, x)))).toReal)
            Iinner volume ∧
          (∀ t ∈ Icc (-delta * rho ^ (2 * s)) b,
            positivePartPotential (hlevel t) ≤
              C * delta ^ (-1 : ℝ) *
                (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 *
                  ((volume.restrict (Iouter ×ˢ N)) {z | u z < k}).toReal) ∧
          (∫ t in Iinner,
            (fractionalEnergy s univ univ
              (fun x => eta x * positivePart (k - u (t, x)))).toReal ∂volume) ≤
            C * delta ^ (-1 : ℝ) *
              (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 *
                ((volume.restrict (Iouter ×ˢ N)) {z | u z < k}).toReal := by
  -- Select independent constants without an existential elimination over the PDE target.
  have hTimeData := exists_nested_parabolic_time_cutoff s hs0 hs1
  let Ctime : ℝ := Classical.choose hTimeData
  have hCtime : 0 < Ctime := (Classical.choose_spec hTimeData).1
  have hTime := (Classical.choose_spec hTimeData).2
  have hTailData := ordinaryTail_positivePart_sub_le_negativePart_add_constant hd hs0
  let Ctail : ℝ := Classical.choose hTailData
  have hCtail : 0 < Ctail := (Classical.choose_spec hTailData).1
  have hTailShift := (Classical.choose_spec hTailData).2
  have hSpatial :=
    publicWeak_unforced_interiorCutoff_arbitraryLevel_truncated_mixed_weighted_balance_exists
      hd hs0 hs1
  rcases hSpatial with ⟨Cchi, hCchi, Cnear, hCnear, _, hCutoff⟩
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  let Cbase : ℝ := Ctime + Cnear * Lambda +
    Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
      (1 / 2 : ℝ) ^ (-2 * s) * (1 + Ctail)
  let C : ℝ := Cbase * (1 + 2 / lambda)
  have hCbase : 0 < Cbase := by
    dsimp [Cbase]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, Cchi, Ctime, hC, hCchi, hCtime, ?_⟩
  intro delta rho sigma hdelta hdelta1 hhalf hrs hsigma
  obtain ⟨hrho0, a_le_sigmaStart, a_le_rhoStart⟩ :=
    negativeLevel_time_geometry hs0 hdelta hhalf hrs hsigma
  have hgeometry := hCutoff (0 : Space d) 1 rho sigma (by norm_num)
    hhalf hrs (by linarith only [hsigma])
  rcases hgeometry with ⟨eta, hetaSmooth, hetaRange, hetaOne, hetaCompact,
    _hetaSupport, hetaSupportMid, hetaLip, hpaths⟩
  have htime := hTime 1 (by norm_num) rho sigma hhalf hrs (by linarith only [hsigma]) 0
  rcases htime with ⟨zeta0, hzeta0Smooth, hzeta0Range, hzeta0Zero, hzeta0One,
    hzeta0Deriv⟩
  let zeta : ℝ → ℝ := fun t => zeta0 (t / delta)
  obtain ⟨hzetaSmooth, hzetaRange, hzetaZero, hzetaOne, hzetaDeriv⟩ :=
    negativeLevel_scale_time_cutoff hdelta zeta0 hzeta0Smooth hzeta0Range
      (by simpa only [Real.one_rpow, mul_one, zero_add, zero_sub] using hzeta0Zero)
      (by simpa only [Real.one_rpow, mul_one, zero_add, zero_sub] using hzeta0One)
      (by simpa only [Real.one_rpow, mul_one] using hzeta0Deriv)
  refine ⟨eta, zeta, hetaSmooth, hetaRange, hetaOne, hetaCompact,
    hetaSupportMid, hetaLip, hzetaSmooth, hzetaRange, hzetaZero, hzetaOne,
    hzetaDeriv, ?_⟩
  intro K hK u hu htail2 hnonneg M hM hTailMinus k hk hkle
  dsimp only
  have hab : (-delta : ℝ) < 0 := neg_lt_zero.mpr hdelta
  let I : Set ℝ := Ioo (-delta) 0
  let theta : ℝ := (rho + 3 * sigma) / 4
  let E : Set (Space d) := Metric.ball 0 theta
  let N : Set (Space d) := Metric.ball 0 sigma
  let B : Set (Space d) := Metric.ball 0 1
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hthetaN : theta ≤ sigma := by
    dsimp [theta]
    linarith only [hhalf, hrs]
  have hEN : E ⊆ N := Metric.ball_subset_ball hthetaN
  have hweakNeg : IsWeakSolution s K I B (fun z => -u z) (fun _ => 0) := by
    simpa only [neg_zero] using publicWeak_neg s K I B u (fun _ => 0) hu
  have hTailNeg (t : ℝ) :
      tail s (1 / 2) (0 : Space d) (fun z => -u z) t =
        tail s (1 / 2) (0 : Space d) u t := by
    unfold tail
    simp only [abs_neg]
  have hTail2Neg : MemLp (fun t =>
      (tail s (1 / 2) (0 : Space d) (fun z => -u z) t).toReal) 2
      (volume.restrict I) := by
    simpa only [I, hTailNeg] using htail2
  have paths := hpaths (-delta) 0 hab lambda Lambda K hK hlambda hLambda
    (fun z => -u z) hweakNeg hTail2Neg
  -- Project only the consumed fields; no elimination motive contains the final PDE target.
  have hlevels := (Classical.choose_spec paths).2.2
  have levelData := hlevels (-k)
  have levelAfterConstant := Classical.choose_spec levelData
  let hlevel : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose levelAfterConstant
  have levelAfterTrace := Classical.choose_spec levelAfterConstant
  let P : ParabolicEnergy d s E I := Classical.choose levelAfterTrace
  have levelFacts := Classical.choose_spec levelAfterTrace
  -- Fields 1--4 are tail membership/finiteness, cE's representative, and the shift equality.
  have traceFacts := levelFacts.2.2.2.2
  have hcont := traceFacts.1
  have hshift := traceFacts.2.1
  have hpositive := traceFacts.2.2.1
  have hPrep := traceFacts.2.2.2.1
  have hPdomain := traceFacts.2.2.2.2.1
  -- Skip the pair/form and fractional-energy-finiteness fields to the integrated densities.
  have densityFacts := traceFacts.2.2.2.2.2.2.2.2
  have hFracIntegrable := densityFacts.1
  have hMassData := densityFacts.2.1
  have hFarData := densityFacts.2.2.1
  have hMixedNonneg := densityFacts.2.2.2.1
  have hAC := densityFacts.2.2.2.2.2.1
  have hweighted := densityFacts.2.2.2.2.2.2.2.2
  let w : SpaceTime d → ℝ := fun z => -u z
  let v : SpaceTime d → ℝ := fun z => levelPositivePart (-k) (w z)
  have hvEq (z : SpaceTime d) : v z = positivePart (k - u z) := by
    change max (w z - (-k)) 0 = max (k - u z) 0
    dsimp [w]
    congr 1
    ring
  obtain ⟨hshiftRaw, hpositiveActual, hPrepActual⟩ :=
    negativeLevel_trace_transfer eta u hlevel P hvEq hshift hpositive hPrep
  let htrace : ℝ → Lp ℝ 2 (volume.restrict E) := fun t => positivePartL2 (hlevel t)
  have hpotentialCont : ContinuousOn htrace (Icc (-delta) 0) :=
    positivePartL2_continuous.comp_continuousOn hcont
  have hzetaC1 : ContDiff ℝ 1 zeta := hzetaSmooth.of_le (by simp)
  have hchiC1 : ContDiff ℝ 1 (fun t => zeta t ^ 2) := hzetaC1.pow 2
  obtain ⟨hFracActual, hEnergyActual, hPotentialFinal, hEnergyBound⟩ :=
    negativeLevel_actual_bounds hs0 hs1 hdelta hdelta1 hhalf hrs hsigma hlambda
      hCnear hCtime hLambda0 hCtail hM hkle a_le_sigmaStart a_le_rhoStart hrho0
      eta hetaRange zeta hzetaSmooth hzetaRange hzetaZero hzetaOne hzetaDeriv K u hlevel hcont
      hEN hu hnonneg hvEq hpositive hTailMinus (hTailShift (1 / 2) (by norm_num) 0 k hk u)
      hFracIntegrable hMassData (by simpa only [one_div] using hFarData) hMixedNonneg
      (fun e he => (hweighted (-delta) e ⟨le_rfl, hab.le⟩ he he.1
        (fun t => zeta t ^ 2) hchiC1 (fun t _ => sq_nonneg _)).2.2.2.2)
  exact ⟨hlevel, P, htrace, hcont, hshiftRaw, rfl, hpotentialCont,
    hpositiveActual, hPrepActual, hPdomain, hAC, hFracActual,
    hEnergyActual, hPotentialFinal, hEnergyBound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
