/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierInteriorData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BarrierQuotientInterior
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SectionMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorComparisonChildCap
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1LocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! The deep-interior regime of the translation-invariant barrier quotient estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem quotient_section_oscillation_of_pointwise_bound
    {d : ℕ} (hd : 0 < d) {s t₀ ρ a Z : ℝ} {x₀ : Space d} (hρ : 0 < ρ)
    {q : SpaceTime d → ℝ}
    (hqρ : IntegrableOn q (backwardInterval s t₀ ρ ×ˢ ball x₀ ρ) volume)
    (ha : ∀ᵐ z ∂volume.restrict (backwardInterval s t₀ ρ ×ˢ ball x₀ ρ), |q z - a| ≤ Z) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (backwardInterval s t₀ ρ),
      (∫ x in ball x₀ ρ, |q (t, x) - cylinderAverage s univ t₀ x₀ ρ q|) ≤
        2 * ((ρ ^ d * (volume : Measure (Space d)).real (ball 0 1)) * Z) := by
  let Iρ := backwardInterval s t₀ ρ
  let Bρ := ball x₀ ρ
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let μt := (volume : Measure ℝ).restrict Iρ
  let μx := (volume : Measure (Space d)).restrict Bρ
  have htVol : (volume : Measure ℝ) Iρ = ENNReal.ofReal (ρ ^ (2 * s)) := by
    rw [show Iρ = Ioo (t₀ - ρ ^ (2 * s)) t₀ from rfl, Real.volume_Ioo, sub_sub_cancel]
  have htp : (volume : Measure ℝ) Iρ ≠ 0 := by
    rw [htVol]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have htf : (volume : Measure ℝ) Iρ ≠ ∞ := htVol ▸ ENNReal.ofReal_ne_top
  have hBp := (ball_volume_pos_finite x₀ hρ).1.ne'
  have hBf := (ball_volume_pos_finite x₀ hρ).2.ne
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hBf
  have hqp : Integrable q (μt.prod μx) := by
    rw [← spacetime_restrict_eq_prod]
    exact hqρ
  have hSec : ∀ᵐ t ∂μt, (∫ x in Bρ, |q (t, x) - a|) ≤ (ρ ^ d * V) * Z := by
    filter_upwards [hqp.prod_right_ae, ae_slices_of_ae_spacetime_restrict ha] with t ht hbound
    have h := integral_mono_ae (ht.sub (integrable_const a)).abs (integrable_const Z) hbound
    rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ] at h
    exact h.trans_eq (by rw [← measureReal_def, ball_volume_real_eq_radius_pow hd x₀ hρ])
  have hOsc := ae_integral_abs_sub_spacetime_average_le_twice_section_error Iρ Bρ
    htp htf hBp hBf q hqρ a ((ρ ^ d * V) * Z) hSec
  simpa only [cylinderAverage, centeredCylinder, univ_inter, Iρ, Bρ] using hOsc

private theorem campanato_child_volume_scale
    (d : ℕ) (s ε : ℝ) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    ρ ^ (d : ℝ) * R ^ (-((d : ℝ) + 2 * s)) * (ρ / R) ^ ε =
      ρ ^ (-(2 * s)) * (ρ / R) ^ ((d : ℝ) + 2 * s + ε) := by
  let p := (d : ℝ) + 2 * s
  let η := (ρ / R) ^ ε
  have hRhoPow : ρ ^ (-(2 * s)) * ρ ^ p = ρ ^ (d : ℝ) := by
    rw [← Real.rpow_add hρ, show -(2 * s) + p = (d : ℝ) by dsimp only [p]; ring]
  change ρ ^ (d : ℝ) * R ^ (-p) * η = ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε)
  rw [Real.rpow_add (div_pos hρ hR) p ε, Real.div_rpow hρ.le hR.le, Real.rpow_neg hR.le]
  calc
    _ = (ρ ^ (-(2 * s)) * ρ ^ p) * (R ^ p)⁻¹ * η := by rw [hRhoPow]
    _ = _ := by dsimp only [η]; ring

private theorem deep_quotient_large_child_bound
    {u ψ c L depth b ε Γ M s r : ℝ} (hL : 0 < L) (hDepth : 0 < depth)
    (hb : 0 < b) (hε : 0 ≤ ε) (hΓ : 0 ≤ Γ) (hbr : b ≤ r)
    (hp : L * depth ^ s ≤ ψ) (hu : |u - c * ψ| ≤ M) :
    |u / ψ - c| ≤ (Γ + L⁻¹ * b ^ (-ε)) * M * depth ^ (-s) * r ^ ε := by
  have hLd : 0 < L * depth ^ s := by positivity
  have hψp := hLd.trans_le hp
  have hM := (abs_nonneg _).trans hu
  have heq : u / ψ - c = (u - c * ψ) / ψ := by field_simp [hψp.ne']
  have hw : |u / ψ - c| ≤ M / (L * depth ^ s) := by
    rw [heq, abs_div, abs_of_pos hψp]
    exact (div_le_div_of_nonneg_right hu hψp.le).trans
      (div_le_div_of_nonneg_left hM hLd hp)
  have hr := hb.le.trans hbr
  have hηb : 1 ≤ b ^ (-ε) * r ^ ε := by
    rw [Real.rpow_neg hb.le]
    refine (inv_mul_cancel₀ (Real.rpow_pos_of_pos hb ε).ne').symm.le.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hbr hε) (by positivity)
  refine hw.trans ?_
  calc
    _ = L⁻¹ * M * depth ^ (-s) := by rw [Real.rpow_neg hDepth.le]; ring
    _ ≤ L⁻¹ * M * depth ^ (-s) * (b ^ (-ε) * r ^ ε) :=
      le_mul_of_one_le_right (by positivity) hηb
    _ = (L⁻¹ * b ^ (-ε)) * M * depth ^ (-s) * r ^ ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hΓ) hM) (by positivity))
      (Real.rpow_nonneg hr _)

/-- At a center at least one parent radius from the boundary, the actual
barrier quotient has the section oscillation bound about its child spacetime
mean. The shifted ordinary tail is at one fourth of the parent radius. The
same estimate holds at all child radii up to one sixteenth. -/
theorem homogeneous_barrier_quotient_deep_campanato_exists
    {d : ℕ} {s lower upper ε L J H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s) (hL : 0 < L) (hJ : 0 < J) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R depth : ℝ), 0 < R → R ≤ depth →
      ∀ (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ B
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + depth ^ (-s) * R ^ p * T
        IsWeakSolution s (fun _ => K₀) I B u 0 →
        IsWeakSolution s (fun _ => K₀) I B (fun z => ψ z.2) 0 →
        IntegrableOn q Q volume →
        (∀ x ∈ B, 0 < ψ x ∧ ψ x ≤ J * depth ^ s) →
        (∀ x ∈ ball x₀ (R / 2), L * depth ^ s ≤ ψ x) →
        (∀ x ∈ ball x₀ (R / 2), |ψ x - ψ x₀| ≤ H * ‖x - x₀‖ ^ s) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
          ∀ᵐ t ∂(volume : Measure ℝ).restrict (backwardInterval s t₀ ρ),
            (∫ x in ball x₀ ρ, |q (t, x) - cylinderAverage s univ t₀ x₀ ρ q|) ≤
              C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
  have hTwoS : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hTwoS.trans hds
  have hεMax : ε < min (2 * s) 1 := lt_min (hεs.trans (by linarith only [hs])) (hεs.trans hs₁)
  have hgap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using hTwoS
  obtain ⟨C₀, hC₀, hLoc⟩ := Interior.publicWeak_physical_L1_local_bound
    hd hs hs₁ hds ∞ ∞ 1 1 (by simp) (by simp) hgap lower upper hlower hupper
  obtain ⟨C₁, hC₁, hHold⟩ := Interior.publicWeak_homogeneous_l1_higher_holder_closedTop_exists
    (d := d) hs hs₁ hds hlower hupper hε hεMax
  obtain ⟨θ, hθ, _, hGeo⟩ := Interior.interior_comparison_child_cap_exists (d := d) hs hε
  let b := 8 * θ
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let Γ := L⁻¹ + H * L⁻¹ ^ (2 : ℕ)
  let P := Γ + L⁻¹ * b ^ (-ε)
  let N := 2 * (C₀ + C₁)
  let W := J + (2 : ℝ) ^ (2 * s)
  let C := 2 * V * P * N * W
  have hb : 0 < b := by dsimp only [b]; positivity
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hC₀' : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hΓ : 0 < Γ := by dsimp only [Γ]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hN : 0 < N := by dsimp only [N]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K₀ hK hTrans t₀ x₀ R depth hR hRdepth u ψ T hT I B Q q c U p X
    hu hψ hq hψB hψLower hψHolder hTail ρ hρ hρR
  have hDepth : 0 < depth := hR.trans_le hRdepth
  have hX : 0 ≤ X := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  let A := W * depth ^ s * R ^ (-p) * X
  let M := N * A
  let T₂ := (2 : ℝ) ^ (2 * s) * T
  let Iρ := backwardInterval s t₀ ρ
  let Bρ := ball x₀ ρ
  let Qρ := Iρ ×ˢ Bρ
  let η := (ρ / R) ^ ε
  let Z := P * M * depth ^ (-s) * η
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hT₂ : 0 ≤ T₂ := by dsimp only [T₂]; positivity
  have hRhalf : ρ ≤ R / 2 := hρR.trans (by linarith only [hR])
  obtain ⟨hWeak, ht₂, hData⟩ := homogeneous_barrier_shift_depth_data hd hs hR hDepth hJ hT
    (fun _ => K₀) x₀ u ψ hu hψ hq hψB hTail
  have hDA : R ^ (-(d : ℝ) - 2 * s) * (eLpNorm U 1 (volume.restrict Q)).toReal + T₂ ≤ A := by
    rw [show -(d : ℝ) - 2 * s = -p by dsimp only [p]; ring]
    exact hData
  have hPoint : ∃ a : ℝ, ∀ᵐ z ∂volume.restrict Qρ, |q z - a| ≤ Z := by
    by_cases hSmall : ρ ≤ b * R
    · let κ := ρ / (8 * R)
      have hκ : 0 < κ := by dsimp only [κ]; positivity
      have hκθ : κ ≤ θ := (div_le_iff₀ (by positivity : 0 < 8 * R)).2 (by
        change ρ ≤ _
        dsimp only [b] at hSmall
        linarith only [hSmall])
      have hEight : 8 * R / 8 = R := by ring
      have hL₈ : 8 * R / 128 = R / 16 := by ring
      have hκR : κ * (8 * R) = ρ := by dsimp only [κ]; exact div_mul_cancel₀ _ (by positivity)
      have hκScale : (8 : ℝ) ^ ε * κ ^ ε = η := by
        rw [← Real.mul_rpow (by norm_num) hκ.le]
        congr 1
        dsimp only [κ, η]
        ring
      obtain ⟨_, _, hFit, hTime⟩ := hGeo t₀ x₀ (show 0 < 8 * R by positivity) hκ hκθ
      rw [hEight, hL₈, hκR] at hFit
      rw [hEight, hκR, hκScale] at hTime
      let S := Ioc (t₀ - (1 / 2) * (R / 4) ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 8)
      have hSmallQ : Qρ ⊆ S := (prod_mono_right (ball_subset_ball hρR)).trans hFit
      have hAt : (t₀, x₀) ∈ S := by
        exact ⟨⟨sub_lt_self _ (by positivity), le_rfl⟩, mem_ball_self (by positivity)⟩
      obtain ⟨g, _, he, hgH, hgP⟩ := hHold K₀ hK hTrans t₀ x₀ R hR U T₂ hT₂ hWeak ht₂
      let a := c + g (t₀, x₀) / ψ x₀
      refine ⟨a, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSmallQ he,
        ae_restrict_mem (show MeasurableSet Qρ from measurableSet_Ioo.prod measurableSet_ball)]
        with z hz hzQ
      have hzD : z.2 ∈ ball x₀ (R / 2) := ball_subset_ball hRhalf hzQ.2
      have hxD : x₀ ∈ ball x₀ (R / 2) := mem_ball_self (by positivity)
      have hDist : ‖z.2 - x₀‖ ≤ ρ := by
        have hh : dist z.2 x₀ < ρ := hzQ.2
        simpa only [dist_eq_norm] using hh.le
      have hPsi : |ψ z.2 - ψ x₀| ≤ H * ρ ^ s := (hψHolder _ hzD).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hDist hs.le) hH)
      have hG₀ : |g (t₀, x₀)| ≤ M := by
        refine (hgH _ hAt).trans ((mul_le_mul_of_nonneg_left hDA hC₁.le).trans ?_)
        dsimp only [M, N]
        linarith only [mul_nonneg hC₀'.le hA, mul_nonneg hC₁.le hA]
      have hG : |g z - g (t₀, x₀)| ≤ M * η := by
        have hSp : (‖z.2 - x₀‖ / R) ^ ε ≤ η := Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hDist hR.le) hε.le
        have hTem := hTime z.1 hzQ.1
        have ht : 0 ≤ (‖z.2 - x₀‖ / R) ^ ε + (|z.1 - t₀| / R ^ (2 * s)) ^ (ε / (2 * s)) :=
          by positivity
        refine (hgP z (hSmallQ hzQ) _ hAt).trans (le_trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hDA hC₁.le) (add_le_add hSp hTem)
            ht (by positivity)) ?_)
        change C₁ * A * (η + η) ≤ M * η
        dsimp only [M, N]
        linarith only [show 0 ≤ 2 * C₀ * A * η by dsimp only [η]; positivity]
      have hEst := deep_barrier_quotient_sub_center_le hs hεs.le hρ
        (hRhalf.trans (by linarith only [hR])) hRdepth hL hH hM (hψLower _ hzD) (hψLower _ hxD)
        hPsi hG hG₀
      have hψp := (hψB _ (ball_subset_ball (by linarith only [hR] : R / 2 ≤ R) hzD)).1
      have hId : q z - a = g z / ψ z.2 - g (t₀, x₀) / ψ x₀ := by
        change U z = g z at hz
        rw [← hz]
        dsimp only [q, a, U]
        field_simp [hψp.ne']
        ring
      rw [hId]
      exact hEst.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity : 0 ≤ L⁻¹ * b ^ (-ε))) hM) (by positivity))
        hη)
    · let J₁ := backwardInterval s t₀ (R / 2)
      let B₁ := ball x₀ (R / 2)
      have hNorm0 : mixedLpNorm ∞ ∞ I (univ ∩ B) (0 : SpaceTime d → ℝ) = 0 := by
        simp [mixedLpNorm, show (fun _ : Space d => (0 : ℝ)) = 0 from rfl]
      have h := hLoc univ isOpen_univ (fun _ => K₀) hK t₀ x₀ R hR U 0
        (by simpa only [univ_inter] using hWeak)
        (by
          simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]
          exact eventually_bot)
        T₂ hT₂ (hNorm0.trans_lt (by simp)) ht₂
      have hEss : eLpNorm U ∞ (volume.restrict (J₁ ×ˢ B₁)) ≤ ENNReal.ofReal (C₀ * A) := by
        have hN0 : mixedLpNorm ∞ ∞ (backwardInterval s t₀ R) (ball x₀ R)
            (0 : SpaceTime d → ℝ) = 0 := by simpa only [univ_inter, I, B] using hNorm0
        refine (show eLpNorm U ∞ (volume.restrict (J₁ ×ˢ B₁)) ≤ ENNReal.ofReal _ from ?_).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hDA hC₀'.le))
        simpa only [centeredCylinder, univ_inter, J₁, B₁, Q, I, B, hN0,
          ENNReal.toReal_zero, mul_zero, add_zero] using h
      have hLocal : ∀ᵐ z ∂volume.restrict (J₁ ×ˢ B₁), |U z| ≤ M := by
        have hb₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEss
        rw [ENNReal.toReal_ofReal (by positivity)] at hb₁
        have hb₂ : C₀ * A ≤ M := by
          dsimp only [M, N]
          linarith only [mul_nonneg hC₀'.le hA, mul_nonneg hC₁.le hA]
        exact (Interior.ae_abs_le_eLpNorm_top_toReal _ U (hEss.trans_lt ENNReal.ofReal_lt_top)).mono
          fun _ hz => hz.trans (hb₁.trans hb₂)
      have hIρ : Iρ ⊆ J₁ := backwardInterval_subset
        (sub_le_sub_left (radius_two_mul_s_mono hs hρ hRhalf) _) le_rfl
      have hFit := prod_mono hIρ (ball_subset_ball hRhalf (x := x₀))
      refine ⟨c, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hFit hLocal,
        ae_restrict_mem (show MeasurableSet Qρ from measurableSet_Ioo.prod measurableSet_ball)]
        with z hz hzQ
      exact deep_quotient_large_child_bound hL hDepth hb hε.le hΓ.le
        ((le_div_iff₀ hR).2 (le_of_lt (lt_of_not_ge hSmall)))
        (hψLower z.2 (ball_subset_ball hRhalf hzQ.2)) hz
  obtain ⟨a, ha⟩ := hPoint
  have hqρ : IntegrableOn q Qρ volume := hq.mono_set (by
    simpa only [centeredCylinder, univ_inter] using
      centeredCylinder_mono (D := univ) (t₀ := t₀) (x₀ := x₀) hs hρ
        (hRhalf.trans (by linarith only [hR] : R / 2 ≤ R)))
  have hOsc := quotient_section_oscillation_of_pointwise_bound hd hρ hqρ ha
  filter_upwards [hOsc] with t ht
  refine ht.trans_eq ?_
  have hDepthPow : depth ^ s * depth ^ (-s) = 1 := by
    rw [← Real.rpow_add hDepth, add_neg_cancel, Real.rpow_zero]
  calc
    _ = C * (depth ^ s * depth ^ (-s)) * (ρ ^ (d : ℝ) * R ^ (-p) * η) * X := by
      rw [Real.rpow_natCast]
      dsimp only [C, Z, M, A]
      ring
    _ = _ := by
      rw [hDepthPow, mul_one, campanato_child_volume_scale d s ε hρ hR]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
