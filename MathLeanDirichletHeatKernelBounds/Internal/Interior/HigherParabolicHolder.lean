/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HigherSpatialHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ContinuousAEBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderRepresentativePairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SquaredCutoffMoment
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.TimeHolderFromMoments
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NormalizedSpatialMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Higher parabolic Hölder continuity on a small data-selected closed-top
cylinder. The spatial representative is selected once from the original PDE.
Its time regularity follows from actual squared-cutoff moment increments and
the actual pairing estimate, by the gluing/means argument in Byun2023,
lines 1390–1656. No raw endpoint value of the solution is used. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Interval

private theorem higherParabolic_aux_exponent {s gamma : ℝ}
    (_hs0 : 0 < s) (hs1 : s < 1) (hg : 0 < gamma)
    (hgmax : gamma < min (2 * s) 1) :
    ∃ alpha : ℝ, gamma < alpha ∧ max 0 (2 * s - 1) < alpha ∧
      alpha < min (2 * s) 1 := by
  have hlow : max gamma (2 * s - 1) < min (2 * s) 1 := by
    apply max_lt hgmax
    exact lt_min (sub_lt_self _ zero_lt_one) (by linarith only [hs1])
  obtain ⟨alpha, ha, hb⟩ := exists_between hlow
  have hga : gamma < alpha := (le_max_left _ _).trans_lt ha
  exact ⟨alpha, hga, max_lt (hg.trans hga) ((le_max_right _ _).trans_lt ha), hb⟩

private theorem higherParabolic_rpow_lower_exponent {r alpha gamma : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hg : 0 ≤ gamma) (hga : gamma ≤ alpha) :
    r ^ alpha ≤ r ^ gamma :=
  Real.rpow_le_rpow_of_exponent_ge' hr hr1 hg hga

/-- Derive the absolute bound on the chosen representative using the actual
open/closed-top volume identity before transporting to the subtype. -/
private theorem higherParabolic_representative_bound
    {d : ℕ} {tau rho : ℝ} (htau : 0 < tau) (htau1 : tau ≤ 1 / 4)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1 / 4)
    (u : SpaceTime d → ℝ)
    (v : {z : SpaceTime d // z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho} → ℝ)
    (hv : Continuous v)
    (hAE : ∀ᵐ z : {z : SpaceTime d // z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho}
      ∂(volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d //
          z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho} → SpaceTime d),
      u z.val = v z)
    (hu : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) :
    ∀ z, |v z| ≤ 1 := by
  let E : Set (SpaceTime d) := Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho
  have hOpen : Ioo (-tau) 0 ×ˢ ball (0 : Space d) rho ⊆
      Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2 := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1, htau1], hz.1.2⟩,
      ball_subset_ball (by linarith only [hrho1]) hz.2⟩
  have hBound := ae_mono (Measure.restrict_mono hOpen le_rfl) hu
  rw [spacetime_volume_restrict_Ioo_eq_Ioc] at hBound
  have hBoundSub := (ae_restrict_iff_subtype
    (measurableSet_Ioc.prod measurableSet_ball)).mp hBound
  have hBoundV : ∀ᵐ z : E ∂(volume : Measure (SpaceTime d)).comap
      (Subtype.val : E → SpaceTime d), |v z| ≤ 1 := by
    filter_upwards [hBoundSub, hAE] with z hz heq
    rw [← heq]
    exact hz
  exact continuous_abs_le_closedTopCylinder (-tau) 0 (by linarith only [htau])
    (0 : Space d) rho hrho v hv 1 hBoundV

/-- The actual weak solution's global spatial AESM slices. -/
private theorem higherParabolic_sections {d : ℕ} {s : ℝ} {K : Kernel d}
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 2) u 0) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
      AEStronglyMeasurable (fun x => u (t, x)) volume := by
  have huMeas : AEStronglyMeasurable u ((volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)))) := hu.2.2.2.1
  let U : SpaceTime d → ℝ := huMeas.mk u
  have hUm : Measurable U := huMeas.measurable_mk
  have hSlices := ae_slices_of_ae_spacetime_restrict (D := univ) huMeas.ae_eq_mk
  filter_upwards [hSlices] with t ht
  have heq : (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    exact ae_mono (by simp only [Measure.restrict_univ]; exact le_rfl) ht
  exact (hUm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
    heq.symm

/-- Actual spatial means approximate the point value almost everywhere in
time. Each radius has its own exceptional set; no uncountable intersection
of good-time sets occurs. -/
private theorem higherParabolic_mean_ae
    {d : ℕ} (hd : 0 < d) {alpha tau rho H : ℝ}
    (ha : 0 < alpha) (hH : 0 ≤ H)
    (u : SpaceTime d → ℝ)
    (v : {z : SpaceTime d // z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho} → ℝ)
    (hAE : ∀ᵐ z : {z : SpaceTime d // z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho}
      ∂(volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d //
          z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho} → SpaceTime d),
      u z.val = v z)
    (hSections : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-tau) 0),
      AEStronglyMeasurable (fun x => u (t, x)) volume)
    (hHolder : ∀ t (ht : t ∈ Ioc (-tau) 0),
      ∀ x (hx : x ∈ ball (0 : Space d) rho),
      ∀ y (hy : y ∈ ball (0 : Space d) rho),
        |v ⟨(t, x), ⟨ht, hx⟩⟩ - v ⟨(t, y), ⟨ht, hy⟩⟩| ≤ H * ‖x - y‖ ^ alpha)
    (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) rho)
    {r : ℝ} (hr : 0 < r) (hBall : ball x₀ r ⊆ ball (0 : Space d) rho) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-tau) 0),
      ∀ ht : t ∈ Ioc (-tau) 0,
        |(∫ x in ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 * u (t, x)) -
          (∫ x in ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2) *
            v ⟨(t, x₀), ⟨ht, hx₀⟩⟩| ≤
          H * r ^ alpha *
            (∫ x in ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2) := by
  let E : Set (SpaceTime d) := Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho
  have hAmbient : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict E,
      ∀ hz : z ∈ E, u z = v ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype (measurableSet_Ioc.prod measurableSet_ball)).mpr
    filter_upwards [hAE] with z hz
    intro hmem
    exact hz
  have hOpen : Ioo (-tau) 0 ×ˢ ball (0 : Space d) rho ⊆ E := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩
  have hSlices := ae_slices_of_ae_spacetime_restrict
    (ae_mono (Measure.restrict_mono hOpen le_rfl) hAmbient)
  filter_upwards [hSections, hSlices] with t htMeas htEq
  intro ht
  have hCentered : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ r),
      |u (t, x) - v ⟨(t, x₀), ⟨ht, hx₀⟩⟩| ≤ H * ‖x - x₀‖ ^ alpha := by
    filter_upwards [ae_mono (Measure.restrict_mono hBall le_rfl) htEq,
      ae_restrict_mem measurableSet_ball] with x hx hmem
    rw [hx ⟨ht, hBall hmem⟩]
    exact hHolder t ht x (hBall hmem) x₀ hx₀
  exact (ballCutoffSquared_holder_weighted_mean_bound hd (fun x => u (t, x))
    htMeas x₀ hr (v ⟨(t, x₀), ⟨ht, hx₀⟩⟩) H alpha hH ha hCentered).2

/-- The moment/point comparison extends to the closed top solely through
continuity of the actual moment and the already selected representative. -/
private theorem higherParabolic_mean_all
    {d : ℕ} {tau TAU rho alpha H mass r : ℝ}
    (hTAU : TAU ≤ tau) (hTAU1 : TAU ≤ 1 / 4)
    (v : {z : SpaceTime d // z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho} → ℝ)
    (hv : Continuous v) (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) rho)
    (m : ℝ → ℝ) (hm : ContinuousOn m (Icc (-(1 / 4 : ℝ)) 0))
    (hAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-TAU) 0),
      ∀ ht : t ∈ Ioc (-tau) 0,
        |m t - mass * v ⟨(t, x₀), ⟨ht, hx₀⟩⟩| ≤ H * r ^ alpha * mass) :
    ∀ t : {t : ℝ // t ∈ Ioc (-TAU) 0},
      |m t.val - mass * v ⟨(t.val, x₀),
        ⟨⟨by linarith only [t.property.1, hTAU], t.property.2⟩, hx₀⟩⟩| ≤
        H * r ^ alpha * mass := by
  let J : Set ℝ := Ioc (-TAU) 0
  have hJE : ∀ t ∈ J, t ∈ Ioc (-tau) 0 := by
    intro t ht
    exact ⟨by linarith only [ht.1, hTAU], ht.2⟩
  let F : J → ℝ := fun t => |m t.val - mass *
    v ⟨(t.val, x₀), ⟨hJE t.val t.property, hx₀⟩⟩|
  have hmJ : Continuous (fun t : J => m t.val) := by
    apply hm.comp_continuous continuous_subtypeVal
    intro t
    exact ⟨by linarith only [t.property.1, hTAU1], t.property.2⟩
  have hvJ : Continuous (fun t : J =>
      v ⟨(t.val, x₀), ⟨hJE t.val t.property, hx₀⟩⟩) :=
    hv.comp ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _)
  have hF : Continuous F := (hmJ.sub (continuous_const.mul hvJ)).abs
  apply continuous_le_of_ae_le_Ioc (-TAU) 0 (H * r ^ alpha * mass) F hF
  filter_upwards [hAE] with t ht
  intro hmem
  exact ht (hJE t hmem)

private theorem higherParabolic_moment_increment
    {tau TAU B : ℝ} (hTAU : TAU ≤ tau) (hTAU1 : TAU ≤ 1 / 4)
    (m e : ℝ → ℝ)
    (he : Integrable e ((volume : Measure ℝ).restrict (Ioo (-(1 / 4 : ℝ)) 0)))
    (hBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-tau) 0), |e t| ≤ B)
    (hinc : ∀ q t, q ∈ Icc (-(1 / 4 : ℝ)) 0 →
      t ∈ Icc (-(1 / 4 : ℝ)) 0 → q ≤ t → m t - m q = -(∫ a in q..t, e a)) :
    ∀ t q : {t : ℝ // t ∈ Ioc (-TAU) 0},
      |m t.val - m q.val| ≤ B * |t.val - q.val| := by
  have hOrdered : ∀ (q t : ℝ), q ∈ Ioc (-TAU) 0 → t ∈ Ioc (-TAU) 0 →
      q ≤ t → |m t - m q| ≤ B * |t - q| := by
    intro q t hq ht hqt
    have hqC : q ∈ Icc (-(1 / 4 : ℝ)) 0 :=
      ⟨by linarith only [hq.1, hTAU1], hq.2⟩
    have htC : t ∈ Icc (-(1 / 4 : ℝ)) 0 :=
      ⟨by linarith only [ht.1, hTAU1], ht.2⟩
    have hInt : IntervalIntegrable e volume q t := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hqt).mpr
      apply IntegrableOn.mono_set he
      intro a ha
      exact ⟨hqC.1.trans_lt ha.1, ha.2.trans_le htC.2⟩
    have hBoundC := hBound
    rw [volume_restrict_Ioo_eq_Ioc] at hBoundC
    have hGlobal := (ae_restrict_iff' measurableSet_Ioc).mp hBoundC
    have hForIntegral : ∀ᵐ a ∂(volume : Measure ℝ),
        a ∈ Ι q t → ‖e a‖ ≤ B := by
      filter_upwards [hGlobal] with a ha
      intro hamem
      rw [uIoc_of_le hqt] at hamem
      rw [Real.norm_eq_abs]
      exact ha ⟨by linarith only [hamem.1, hq.1, hTAU], hamem.2.trans ht.2⟩
    have hForIntegral' : ∀ᵐ a ∂(volume : Measure ℝ),
        a ∈ Ioc q t → ‖e a‖ ≤ B := by
      simpa only [uIoc_of_le hqt] using hForIntegral
    -- The monotone integral estimate uses the actual time integrability
    -- returned by the original PDE moment theorem.
    have hIntNorm := hInt.norm
    rw [hinc q t hqC htC hqt, abs_neg]
    calc
      |∫ a in q..t, e a| ≤ ∫ a in q..t, ‖e a‖ := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm hqt (f := e))
      _ ≤ ∫ _a in q..t, B := by
        rw [intervalIntegral.integral_of_le hqt, intervalIntegral.integral_of_le hqt]
        exact setIntegral_mono_ae_restrict hIntNorm.1
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume q t).1
          ((ae_restrict_iff' measurableSet_Ioc).mpr hForIntegral')
      _ = B * |t - q| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hqt)]
        ring
  intro t q
  rcases le_total q.val t.val with hqt | htq
  · exact hOrdered q.val t.val q.property t.property hqt
  · simpa only [abs_sub_comm] using hOrdered t.val q.val t.property q.property htq

private theorem higherParabolic_time_at_center
    {d : ℕ} (hd : 0 < d) {s lambda Lambda alpha tau rho TAU rmax H E : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (ha : 0 < alpha) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (_htau : 0 < tau) (htau1 : tau ≤ 1 / 4)
    (hTAU0 : 0 < TAU) (hTAU : TAU ≤ tau)
    (hrmax : 0 < rmax) (hrmax1 : rmax ≤ 1 / 16)
    (hTAUr : TAU ≤ rmax ^ (2 * s))
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 2) u 0)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞)
    (v : {z : SpaceTime d // z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho} → ℝ)
    (hv : Continuous v)
    (hAE : ∀ᵐ z : {z : SpaceTime d // z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho}
      ∂(volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d //
          z ∈ Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho} → SpaceTime d),
      u z.val = v z)
    (hHolder : ∀ t (ht : t ∈ Ioc (-tau) 0),
      ∀ x (hx : x ∈ ball (0 : Space d) rho),
      ∀ y (hy : y ∈ ball (0 : Space d) rho),
        |v ⟨(t, x), ⟨ht, hx⟩⟩ - v ⟨(t, y), ⟨ht, hy⟩⟩| ≤ H * ‖x - y‖ ^ alpha)
    (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) rho)
    (hx₀small : ‖x₀‖ ≤ 1 / 4)
    (hBalls : ∀ r : ℝ, 0 < r → r ≤ rmax → ball x₀ r ⊆ ball (0 : Space d) rho)
    (hEnergy : ∀ (r : ℝ) (hr : 0 < r), r ≤ rmax →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-tau) 0),
        |energyForm K t (fun x => u (t, x))
          (fun x => (ballCutoff x₀ r hr x) ^ 2)| ≤
          E * r ^ ((d : ℝ) + alpha - 2 * s)) :
    ∀ t q : {t : ℝ // t ∈ Ioc (-TAU) 0},
      |v ⟨(t.val, x₀),
          ⟨⟨by linarith only [t.property.1, hTAU], t.property.2⟩, hx₀⟩⟩ -
        v ⟨(q.val, x₀),
          ⟨⟨by linarith only [q.property.1, hTAU], q.property.2⟩, hx₀⟩⟩| ≤
        (2 * H + E /
          ((volume : Measure (Space d)).real (ball (0 : Space d) 1) * (1 / 2 : ℝ) ^ d)) *
          |t.val - q.val| ^ (alpha / (2 * s)) := by
  let cd : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1) *
    (1 / 2 : ℝ) ^ d
  have hcd : 0 < cd := ballCutoffSquared_mass_constant_pos hd
  have hTAU1 : TAU ≤ 1 / 4 := hTAU.trans htau1
  have hJE : ∀ t ∈ Ioc (-TAU) 0, t ∈ Ioc (-tau) 0 := by
    intro t ht
    exact ⟨by linarith only [ht.1, hTAU], ht.2⟩
  let F : Ioc (-TAU) (0 : ℝ) → ℝ := fun t =>
    v ⟨(t.val, x₀), ⟨hJE t.val t.property, hx₀⟩⟩
  have hTimeOrig : Ioo (-tau) 0 ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨by linarith only [ht.1, htau1], ht.2⟩
  have hSections := ae_mono (Measure.restrict_mono hTimeOrig le_rfl)
    (higherParabolic_sections hu)
  apply time_holder_of_scaled_moment_bounds (d := (d : ℝ))
    hs0 ha hcd hH hE hrmax hTAU0 hTAUr F
  intro r hr hrmax'
  obtain ⟨_h, _hcont, _htrace, m, _hmdef, hmcont, _hmAC,
      heTime, _hePair, hinc, hmAE⟩ :=
    publicWeak_normalized_original_ballCutoffSquared_spatialMoment
      hd hs0 hs1 hK hlambda hLambda hu htail hlocal hr
      (hrmax'.trans hrmax1) x₀ hx₀small
  let mass : ℝ := ∫ x in ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2
  have hmass : cd * r ^ (d : ℝ) ≤ mass := by
    simpa only [cd, mass, Real.rpow_natCast] using
      ballCutoffSquared_mass_scale_lower hd x₀ hr
  have hMean := higherParabolic_mean_ae hd ha hH u v hAE hSections hHolder
    x₀ hx₀ hr (hBalls r hr hrmax')
  have hOpenJE : Ioo (-TAU) 0 ⊆ Ioo (-tau) 0 := by
    intro t ht
    exact ⟨by linarith only [ht.1, hTAU], ht.2⟩
  have hOpenJC : Ioo (-TAU) 0 ⊆ Ioo (-(1 / 4 : ℝ)) 0 := by
    intro t ht
    exact ⟨by linarith only [ht.1, hTAU1], ht.2⟩
  have hCompareAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-TAU) 0),
      ∀ ht : t ∈ Ioc (-tau) 0,
        |m t - mass * v ⟨(t, x₀), ⟨ht, hx₀⟩⟩| ≤ H * r ^ alpha * mass := by
    filter_upwards [ae_mono (Measure.restrict_mono hOpenJE le_rfl) hMean,
      ae_mono (Measure.restrict_mono hOpenJC le_rfl) hmAE] with t htMean htm
    intro ht
    rw [htm]
    exact htMean ht
  have hCompare := higherParabolic_mean_all hTAU hTAU1 v hv x₀ hx₀ m hmcont hCompareAE
  have hIncrement := higherParabolic_moment_increment hTAU hTAU1 m
    (fun t => energyForm K t (fun x => u (t, x))
      (fun x => (ballCutoff x₀ r hr x) ^ 2)) heTime (hEnergy r hr hrmax') hinc
  refine ⟨mass, (fun t => m t.val), hmass, hCompare, ?_⟩
  intro t q
  calc
    |m t.val - m q.val| ≤
        (E * r ^ ((d : ℝ) + alpha - 2 * s)) * |t.val - q.val| := hIncrement t q
    _ = E * |t.val - q.val| * r ^ ((d : ℝ) + alpha - 2 * s) := by ring

/-- Actual homogeneous globally spatially invariant PDE higher PARABOLIC
Hölder continuity on a small data-selected cylinder. All geometric and
quantitative constants are chosen before the kernel and solution. The same
continuous representative agrees with the original solution almost everywhere
and satisfies the estimate at every point, including time zero. -/
theorem publicWeak_higher_parabolic_holder_closedTop_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (gamma : ℝ)
    (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ TAU RHO C : ℝ,
      0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧
      0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧ 0 < C ∧
      ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ {u : SpaceTime d → ℝ},
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
        (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
        ∃ v : {z : SpaceTime d // z ∈ Ioc (-TAU) 0 ×ˢ ball 0 RHO} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈ Ioc (-TAU) 0 ×ˢ ball 0 RHO} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈
                Ioc (-TAU) 0 ×ˢ ball 0 RHO} → SpaceTime d), u z.val = v z) ∧
          ∀ z w : {z : SpaceTime d // z ∈ Ioc (-TAU) 0 ×ˢ ball 0 RHO},
            |v z - v w| ≤
              C * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) *
                (‖z.val.2 - w.val.2‖ ^ gamma +
                  |z.val.1 - w.val.1| ^ (gamma / (2 * s))) := by
  classical
  obtain ⟨alpha, hga, haLower, haUpper⟩ :=
    higherParabolic_aux_exponent hs0 hs1 hgamma hgammaMax
  have ha : 0 < alpha := hgamma.trans hga
  obtain ⟨tau, rho, Cs, htau, htau1, hrho, hrho1, hCs, hSpatial⟩ :=
    publicWeak_higher_spatial_holder_closedTop_exists
      hd hs0 hs1 hlambda hLambda alpha ha haUpper
  obtain ⟨Ce, hCe, hPairing⟩ :=
    holder_representative_ballCutoffSquared_pairing_ae_bound
      hd hs0 hs1 haLower haUpper hlambda hLambda tau rho htau htau1 hrho hrho1
  let cd : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1) *
    (1 / 2 : ℝ) ^ d
  have hcd : 0 < cd := ballCutoffSquared_mass_constant_pos hd
  let rmax : ℝ := min (rho / 16) (1 / 16)
  have hrmax : 0 < rmax := lt_min (by positivity) (by norm_num)
  have hrmax1 : rmax ≤ 1 / 16 := min_le_right _ _
  let TAU : ℝ := min tau (rmax ^ (2 * s) / 2)
  let RHO : ℝ := rho / 4
  have hTAU : 0 < TAU := lt_min htau
    (div_pos (Real.rpow_pos_of_pos hrmax _) (by norm_num))
  have hTAUtau : TAU ≤ tau := min_le_left _ _
  have hTAU1 : TAU ≤ 1 / 4 := hTAUtau.trans htau1
  have hTAUr : TAU ≤ rmax ^ (2 * s) := by
    have hpow := Real.rpow_pos_of_pos hrmax (2 * s)
    have hh : TAU ≤ rmax ^ (2 * s) / 2 := min_le_right _ _
    linarith only [hh, hpow]
  have hRHO : 0 < RHO := by dsimp [RHO]; positivity
  have hRHO1 : RHO ≤ 1 / 4 := by dsimp [RHO]; linarith only [hrho1]
  let Edata : ℝ := Ce * (Cs + 1)
  have hEdata : 0 < Edata := mul_pos hCe (by linarith only [hCs])
  let Ct : ℝ := 2 * Cs + Edata / cd
  have hCt : 0 < Ct := by dsimp [Ct]; positivity
  let C : ℝ := Cs + Ct
  have hC : 0 < C := add_pos hCs hCt
  have hCsC : Cs ≤ C := le_add_of_nonneg_right hCt.le
  have hCtC : Ct ≤ C := le_add_of_nonneg_left hCs.le
  refine ⟨TAU, RHO, C, hTAU, hTAU1, hRHO, hRHO1, hC, ?_⟩
  intro K hK u hu htrans hlocal htail
  let A : ℝ := 1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨vE, hvE, hAEE, hSpaceE⟩ := hSpatial hK hu htrans hlocal htail
  have hBoundE := higherParabolic_representative_bound
    htau htau1 hrho hrho1 u vE hvE hAEE hlocal
  have huMeas : AEStronglyMeasurable u ((volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)))) := hu.2.2.2.1
  have hH : 0 ≤ Cs * A := (mul_pos hCs hA).le
  have hSpace : ∀ t (ht : t ∈ Ioc (-tau) 0),
      ∀ x (hx : x ∈ ball (0 : Space d) rho),
      ∀ y (hy : y ∈ ball (0 : Space d) rho),
        |vE ⟨(t, x), ⟨ht, hx⟩⟩ - vE ⟨(t, y), ⟨ht, hy⟩⟩| ≤
          (Cs * A) * ‖x - y‖ ^ alpha := hSpaceE
  have hTime : ∀ (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) RHO),
      ∀ t q : Ioc (-TAU) (0 : ℝ),
        |vE ⟨(t.val, x₀),
            ⟨⟨by linarith only [t.property.1, hTAUtau], t.property.2⟩,
              ball_subset_ball (by dsimp [RHO]; linarith only [hrho]) hx₀⟩⟩ -
          vE ⟨(q.val, x₀),
            ⟨⟨by linarith only [q.property.1, hTAUtau], q.property.2⟩,
              ball_subset_ball (by dsimp [RHO]; linarith only [hrho]) hx₀⟩⟩| ≤
          (Ct * A) * |t.val - q.val| ^ (alpha / (2 * s)) := by
    intro x₀ hx₀
    have hxNorm : ‖x₀‖ < rho / 4 := by
      simpa only [mem_ball, dist_zero_right, RHO] using hx₀
    have hxE : x₀ ∈ ball (0 : Space d) rho :=
      ball_subset_ball (by dsimp [RHO]; linarith only [hrho]) hx₀
    have hxSmall : ‖x₀‖ ≤ 1 / 4 := by linarith only [hxNorm, hrho1]
    have hBalls : ∀ r : ℝ, 0 < r → r ≤ rmax →
        ball x₀ r ⊆ ball (0 : Space d) rho := by
      intro r hr hrr x hx
      have hxr : ‖x - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
      have hrrho : r ≤ rho / 16 := hrr.trans (min_le_left _ _)
      have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
      rw [mem_ball, dist_zero_right]
      linarith only [hxr, hrrho, hxNorm, htri, hrho]
    have hEnergy : ∀ (r : ℝ) (hr : 0 < r), r ≤ rmax →
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-tau) 0),
          |energyForm K t (fun x => u (t, x))
            (fun x => (ballCutoff x₀ r hr x) ^ 2)| ≤
            (Edata * A) * r ^ ((d : ℝ) + alpha - 2 * s) := by
      intro r hr hrr
      have hh := hPairing hK u vE (Cs * A) huMeas hlocal htail hvE hAEE
        hBoundE hH hSpace x₀ hxNorm.le r hr hrr
      filter_upwards [hh] with t ht
      have hCoef : Ce * (Cs * A + 1 +
          (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u).toReal) = Edata * A := by
        dsimp [A, Edata]
        ring
      rw [← hCoef]
      exact ht.2
    have hResult := higherParabolic_time_at_center
      hd hs0 hs1 hlambda hLambda ha hH (mul_pos hEdata hA).le
      htau htau1 hTAU hTAUtau hrmax hrmax1 hTAUr hK hu hlocal htail
      vE hvE hAEE hSpace x₀ hxE hxSmall hBalls hEnergy
    have hCoef : 2 * (Cs * A) + (Edata * A) / cd = Ct * A := by
      dsimp [Ct]
      ring
    intro t q
    exact (hResult t q).trans_eq
      (congrArg (fun c : ℝ => c * |t.val - q.val| ^ (alpha / (2 * s))) hCoef)
  let E : Set (SpaceTime d) := Ioc (-tau) 0 ×ˢ ball (0 : Space d) rho
  let D : Set (SpaceTime d) := Ioc (-TAU) 0 ×ˢ ball (0 : Space d) RHO
  have hJE : ∀ t ∈ Ioc (-TAU) 0, t ∈ Ioc (-tau) 0 := by
    intro t ht
    exact ⟨by linarith only [ht.1, hTAUtau], ht.2⟩
  have hDE : D ⊆ E := by
    intro z hz
    exact ⟨hJE z.1 hz.1, ball_subset_ball (by dsimp [RHO]; linarith only [hrho]) hz.2⟩
  let v : D → ℝ := fun z => vE ⟨z.val, hDE z.property⟩
  have hv : Continuous v := hvE.comp
    (continuous_subtypeVal.subtype_mk (fun z : D => hDE z.property))
  have hAmbientE : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict E,
      ∀ hz : z ∈ E, u z = vE ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype (measurableSet_Ioc.prod measurableSet_ball)).mpr
    filter_upwards [hAEE] with z hz
    intro hmem
    exact hz
  have hAmbientD : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D,
      ∀ hz : z ∈ D, u z = v ⟨z, hz⟩ := by
    filter_upwards [ae_mono (Measure.restrict_mono hDE le_rfl) hAmbientE] with z hz
    intro hmem
    exact hz (hDE hmem)
  have hAED : ∀ᵐ z : D ∂(volume : Measure (SpaceTime d)).comap
      (Subtype.val : D → SpaceTime d), u z.val = v z := by
    have hh := (ae_restrict_iff_subtype (measurableSet_Ioc.prod measurableSet_ball)).mp hAmbientD
    filter_upwards [hh] with z hz
    exact hz z.property
  refine ⟨v, hv, hAED, ?_⟩
  intro z w
  let mid : D := ⟨(z.val.1, w.val.2), ⟨z.property.1, w.property.2⟩⟩
  have hSpatialBound : |v z - v mid| ≤ (Cs * A) * ‖z.val.2 - w.val.2‖ ^ alpha :=
    hSpace z.val.1 (hJE _ z.property.1) z.val.2 (hDE z.property).2
      w.val.2 (hDE w.property).2
  have hTimeBound : |v mid - v w| ≤
      (Ct * A) * |z.val.1 - w.val.1| ^ (alpha / (2 * s)) :=
    hTime w.val.2 w.property.2 ⟨z.val.1, z.property.1⟩ ⟨w.val.1, w.property.1⟩
  have hzNorm : ‖z.val.2‖ < RHO := by simpa only [mem_ball, dist_zero_right] using z.property.2
  have hwNorm : ‖w.val.2‖ < RHO := by simpa only [mem_ball, dist_zero_right] using w.property.2
  have hSpaceOne : ‖z.val.2 - w.val.2‖ ≤ 1 := by
    have hnorm := norm_sub_le z.val.2 w.val.2
    linarith only [hnorm, hzNorm, hwNorm, hRHO1]
  have hTimeOne : |z.val.1 - w.val.1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [z.property.1.1, z.property.1.2,
      w.property.1.1, w.property.1.2, hTAU1]
  have hSpatialPower := higherParabolic_rpow_lower_exponent
    (norm_nonneg (z.val.2 - w.val.2)) hSpaceOne hgamma.le hga.le
  have hTimePower := higherParabolic_rpow_lower_exponent
    (abs_nonneg (z.val.1 - w.val.1)) hTimeOne
    (div_pos hgamma (mul_pos two_pos hs0)).le
    (div_le_div_of_nonneg_right hga.le (mul_pos two_pos hs0).le)
  have hSp : (Cs * A) * ‖z.val.2 - w.val.2‖ ^ alpha ≤
      (C * A) * ‖z.val.2 - w.val.2‖ ^ gamma := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCsC hA.le) hSpatialPower
      (Real.rpow_nonneg (norm_nonneg _) _) (mul_pos hC hA).le
  have hTi : (Ct * A) * |z.val.1 - w.val.1| ^ (alpha / (2 * s)) ≤
      (C * A) * |z.val.1 - w.val.1| ^ (gamma / (2 * s)) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCtC hA.le) hTimePower
      (Real.rpow_nonneg (abs_nonneg _) _) (mul_pos hC hA).le
  calc
    |v z - v w| ≤ |v z - v mid| + |v mid - v w| := by
      calc
        |v z - v w| = |(v z - v mid) + (v mid - v w)| := by congr 1; ring
        _ ≤ |v z - v mid| + |v mid - v w| := abs_add_le _ _
    _ ≤ (Cs * A) * ‖z.val.2 - w.val.2‖ ^ alpha +
        (Ct * A) * |z.val.1 - w.val.1| ^ (alpha / (2 * s)) :=
      add_le_add hSpatialBound hTimeBound
    _ ≤ (C * A) * ‖z.val.2 - w.val.2‖ ^ gamma +
        (C * A) * |z.val.1 - w.val.1| ^ (gamma / (2 * s)) := add_le_add hSp hTi
    _ = C * A * (‖z.val.2 - w.val.2‖ ^ gamma +
        |z.val.1 - w.val.1| ^ (gamma / (2 * s))) := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
