/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPhysicalInteriorL1
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHigherParabolicHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The stationary interior representative with the original mass-tail
datum, including constant shifts of a homogeneous replacement. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The infinity time norm of the stationary tail is the ordinary tail
whenever the time interval has positive measure. -/
theorem stationary_tailTimeNorm_infty_eq
    {d : ℕ} (s r : ℝ) (x₀ : Space d) (u : Space d → ℝ) (J : Set ℝ)
    (hJ : (volume : Measure ℝ).restrict J ≠ 0) :
    tailTimeNorm ∞ J s r x₀ (fun z : SpaceTime d => u z.2) =
      tail s r x₀ (fun z : SpaceTime d => u z.2) 0 := by
  unfold tailTimeNorm
  change eLpNorm (fun _ : ℝ => tail s r x₀ (fun z : SpaceTime d => u z.2) 0) ∞ _ = _
  simp [eLpNorm_const _ ENNReal.top_ne_zero hJ]

/-- The original stationary homogeneous weak profile has an interior
Hölder representative controlled by its actual signed mass and tail.
No global continuity or full-space energy premise is needed. -/
theorem stationary_homogeneous_interior_holder_mass_tail_exists
    {d : ℕ} (hd : 0 < d) {s lower upper β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ : 0 < β) (hβmax : β < min (2 * s) 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 16 ∧ 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ u : Space d → ℝ, AEMeasurable u volume → weightedTailNorm s u < ∞ →
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ => K) (Ioo a b) (ball x₀ R)
          (fun z => u z.2) 0) →
        let D := ball x₀ (ρ * R)
        let M := (R ^ d)⁻¹ * stationaryMassTail s u x₀ R
        ∃ v : D → ℝ, Continuous v ∧
          (∀ᵐ x ∂volume.restrict D, ∀ hx : x ∈ D, u x = v ⟨x, hx⟩) ∧
          (∀ x, |v x| ≤ C * M) ∧
          ∀ x y, |v x - v y| ≤ C * M * (‖x.val - y.val‖ / R) ^ β := by
  obtain ⟨L, hL, hLocal⟩ := stationary_publicWeak_homogeneous_physical_l1_bound_exists
    hd hs hs₁ hds hlower hupper
  obtain ⟨τ, b, H, hτ, hτ₁, hb, hb₁, hH, hHolder⟩ :=
    Interior.publicWeak_physical_higher_parabolic_holder_closedTop_exists hd hs hs₁
      hlower hupper β hβ hβmax
  let ρ := b / 4
  let A := ((1 / 4 : ℝ) ^ d)⁻¹
  let P := H * (L + A) * (4 : ℝ) ^ β
  have hρ : 0 < ρ := div_pos hb (by norm_num)
  have hρ₁ : ρ ≤ 1 / 16 := by dsimp only [ρ]; linarith only [hb₁]
  have hA : 0 ≤ A := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨ρ, L + P, hρ, hρ₁, add_pos hL hP, ?_⟩
  intro K hK hTrans x₀ R hR u hu hW hWeak D M
  let r := R / 4
  have hr : 0 < r := div_pos hR (by norm_num)
  let U := fun z : SpaceTime d => u z.2
  let I := backwardInterval s 0 r
  let J := Ioc ((0 : ℝ) - τ * r ^ (2 * s)) 0
  let E := J ×ˢ ball x₀ (b * r)
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hrpow : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hWeakR : IsWeakSolution s (fun _ => K) (backwardInterval s 0 R) (ball x₀ R) U 0 :=
    hWeak _ _ (sub_neg.mpr hRpow)
  have hBound := hLocal K hK x₀ R hR u hu hW hWeakR
  have hM : 0 ≤ M :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _)) (stationaryMassTail_nonneg s u x₀ hR.le)
  have hr₂ : 2 * r = R / 2 := by dsimp only [r]; ring
  have hWeakI := IsWeakSolution.restrict_space s (fun _ => K) I (ball x₀ R) (ball x₀ (2 * r))
    U 0 (hWeak _ _ (sub_neg.mpr hrpow)) isOpen_ball (ball_subset_ball (by
      rw [hr₂]
      linarith only [hR]))
  have hLocalI : ∀ᵐ z ∂volume.restrict (I ×ˢ ball x₀ (2 * r)), |U z| ≤ L * M := by
    rw [spacetime_restrict_eq_prod, hr₂]
    exact Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
      |u x| ≤ L * M from by simpa only [M, mul_assoc] using hBound)
  have hTailFin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hW x₀ r hr
  have hIvol : (volume : Measure ℝ) I = ENNReal.ofReal (r ^ (2 * s)) := by
    simp [I, backwardInterval, Real.volume_Ioo]
  have hIne : (volume : Measure ℝ).restrict I ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, hIvol]
    exact (ENNReal.ofReal_pos.mpr hrpow).ne'
  have hTailEq : tailTimeNorm ∞ I s r x₀ U = tail s r x₀ U 0 :=
    stationary_tailTimeNorm_infty_eq s r x₀ u I hIne
  have hTailI : tailTimeNorm ∞ I s r x₀ U < ∞ := by rwa [hTailEq]
  obtain ⟨v, hv, hvAE, hvHolder⟩ := hHolder 0 x₀ r hr (fun _ => K) hK U hWeakI
    (fun _ => hTrans) (L * M) (mul_nonneg hL.le hM) hLocalI hTailI
  have hE : MeasurableSet E := measurableSet_Ioc.prod measurableSet_ball
  have hVAmbient : ∀ᵐ z ∂volume.restrict E, ∀ hz : z ∈ E, U z = v ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype hE).mpr
    filter_upwards [hvAE] with z hz
    intro hmem
    exact hz
  have hVGood : ∀ᵐ t ∂volume.restrict J, t ∈ J ∧
      ∀ᵐ x ∂volume.restrict (ball x₀ (b * r)),
        ∀ hx : (t, x) ∈ E, u x = v ⟨(t, x), hx⟩ := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet J),
      ae_slices_of_ae_spacetime_restrict hVAmbient] with t ht hAEt
    exact ⟨ht, hAEt⟩
  have hJne : (volume : Measure ℝ).restrict J ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioc, ENNReal.ofReal_eq_zero]
    linarith only [mul_pos hτ hrpow]
  let : NeZero ((volume : Measure ℝ).restrict J) := ⟨hJne⟩
  obtain ⟨t, ht, hvt⟩ := hVGood.exists
  have hRad : b * r = ρ * R := by dsimp only [r, ρ]; ring
  have hD (x : D) : (t, x.val) ∈ E := by
    refine ⟨ht, ?_⟩
    rw [hRad]
    exact x.property
  let w (x : D) := v ⟨(t, x.val), hD x⟩
  have hw : Continuous w :=
    hv.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk hD)
  have hwAE : ∀ᵐ x ∂volume.restrict D, ∀ hx : x ∈ D, u x = w ⟨x, hx⟩ := by
    have hMeasEq : (volume : Measure (Space d)).restrict D =
        volume.restrict (ball x₀ (b * r)) := by rw [hRad]
    have hFilter : ae ((volume : Measure (Space d)).restrict D) ≤
        ae ((volume : Measure (Space d)).restrict (ball x₀ (b * r))) := by rw [hMeasEq]
    filter_upwards [hvt.filter_mono hFilter] with x hx hmem
    exact hx (hD ⟨x, hmem⟩)
  have hT : (tail s r x₀ U 0).toReal ≤ A * M := by
    have he := stationary_tail_fraction_le_mass_tail hd hs u hu hW x₀ hR
      (θ := 1 / 4) (by norm_num) (by norm_num)
    simpa only [mul_assoc, show (1 / 4 : ℝ) * R = r by dsimp only [r]; ring] using he
  have hPair (x y : D) : |w x - w y| ≤
      P * M * (‖x.val - y.val‖ / R) ^ β := by
    have h := hvHolder ⟨(t, x.val), hD x⟩ ⟨(t, y.val), hD y⟩
    change |w x - w y| ≤ H * (L * M + (tailTimeNorm ∞ I s r x₀ U).toReal) *
      ((‖x.val - y.val‖ / r) ^ β + (|t - t| / r ^ (2 * s)) ^ (β / (2 * s))) at h
    rw [hTailEq, sub_self, abs_zero, zero_div,
      Real.zero_rpow (div_pos hβ (by positivity)).ne', add_zero] at h
    have hScale : ‖x.val - y.val‖ / r = (4 : ℝ) * (‖x.val - y.val‖ / R) := by
      dsimp only [r]
      rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm (4 : ℝ)]
    rw [hScale, Real.mul_rpow (by norm_num) (div_nonneg (norm_nonneg _) hR.le)] at h
    calc
      _ ≤ H * ((L + A) * M) * ((4 : ℝ) ^ β * (‖x.val - y.val‖ / R) ^ β) := by
        apply h.trans
        rw [add_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) hH.le)
          (by positivity)
      _ = _ := by dsimp only [P]; ring
  refine ⟨w, hw, hwAE, ?_, fun x y => (hPair x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) hM)
      (by positivity))⟩
  intro x
  have hSub : D ⊆ ball x₀ (R / 2) := ball_subset_ball (by nlinarith only [hρ₁, hR])
  have hMassAE : ∀ᵐ y ∂volume.restrict D, |u y| ≤ L * M := by
    simpa only [M, ← mul_assoc] using ae_restrict_of_ae_restrict_of_subset hSub hBound
  have hGood : ∀ᵐ y ∂volume.restrict D, ∃ hy : y ∈ D, |w ⟨y, hy⟩| ≤ L * M := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet D), hwAE, hMassAE]
      with y hy he hm
    exact ⟨hy, (congrArg abs (he hy)).symm.le.trans hm⟩
  have hDne : (volume : Measure (Space d)).restrict D ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    exact (measure_ball_pos _ _ (mul_pos hρ hR)).ne'
  let : NeZero ((volume : Measure (Space d)).restrict D) := ⟨hDne⟩
  obtain ⟨y, hy, hyBound⟩ := hGood.exists
  let y' : D := ⟨y, hy⟩
  have hxy : ‖x.val - y'.val‖ ≤ R := by
    rw [← dist_eq_norm]
    have h := dist_triangle_right x.val y'.val x₀
    have hx := mem_ball.mp x.property
    have hy' := mem_ball.mp y'.property
    nlinarith only [h, hx, hy', hρ₁, hR]
  have hxyPow : (‖x.val - y'.val‖ / R) ^ β ≤ 1 :=
    Real.rpow_le_one (div_nonneg (norm_nonneg _) hR.le) ((div_le_one hR).mpr hxy) hβ.le
  calc
    |w x| ≤ |w x - w y'| + |w y'| := by
      simpa only [sub_add_cancel] using abs_add_le (w x - w y') (w y')
    _ ≤ P * M * (‖x.val - y'.val‖ / R) ^ β + L * M := add_le_add (hPair x y') hyBound
    _ ≤ P * M + L * M := add_le_add (mul_le_of_le_one_right (by positivity) hxyPow) le_rfl
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
