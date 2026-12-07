/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! Ordinary and mean-centered modified tails of the actual Hopf barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem hopf_ball_mean_le {d : ℕ} (x : Space d) {r M : ℝ}
    (hr : 0 < r) (_hM : 0 ≤ M) (v : Space d → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (ball x r)))
    (hBound : ∀ᵐ y ∂volume.restrict (ball x r), |v y| ≤ M) :
    |⨍ y in ball x r, v y ∂volume| ≤ M := by
  let μ : Measure (Space d) := volume.restrict (ball x r)
  have hμ : μ univ = volume (ball x r) := Measure.restrict_apply_univ _
  obtain ⟨hp, hf⟩ := ball_volume_pos_finite x hr
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt hf⟩
  let : NeZero μ := ⟨fun hz => hp.ne' (hμ.symm.trans (by rw [hz]; rfl))⟩
  have hReal : 0 < μ.real univ := ENNReal.toReal_pos (hμ.trans_ne hp.ne') (hμ.trans_ne hf.ne)
  have hInt : Integrable v μ := (integrable_const M).mono' hv
    (hBound.mono fun y hy => (Real.norm_eq_abs _).symm ▸ hy)
  have hMean : |⨍ y, v y ∂μ| ≤ ⨍ y, |v y| ∂μ := by
    simpa only [sub_zero] using abs_average_sub_le_average_abs μ v hInt 0
  have hAbs : (⨍ y, |v y| ∂μ) ≤ M := by
    apply (mul_le_mul_iff_of_pos_left hReal).mp
    have h := measure_smul_average μ (fun y => |v y|)
    rw [smul_eq_mul] at h
    rw [h]
    have hIntegral := integral_mono_ae hInt.abs (integrable_const M) hBound
    simpa only [integral_const, smul_eq_mul] using hIntegral
  exact hMean.trans hAbs

private theorem power_bound_normalized_tail_le {d : ℕ} (hd : 0 < d)
    {s β R M : ℝ} (hβ : s < β) (hR : 0 < R) (hM : 0 ≤ M)
    (x : Space d) (B : Set (Space d)) (hB : MeasurableSet B)
    (v : Space d → ℝ)
    (hv : ∀ᵐ y ∂volume.restrict (B \ ball x R), |v y| ≤ M * ‖y - x‖ ^ s) :
    ENNReal.ofReal (R ^ β) * (∫⁻ y in B \ ball x R,
      ENNReal.ofReal (|v y| * ‖y - x‖ ^ (-(d : ℝ) - β))) ≤
      ENNReal.ofReal ((((d : ℝ) * volume.real (ball (0 : Space d) 1)) / (β - s)) * M * R ^ s) := by
  let a := -(d : ℝ) + s - β
  let b := (d : ℝ) * volume.real (ball (0 : Space d) 1)
  have ha : a < -(d : ℝ) := by dsimp only [a]; linarith only [hβ]
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hInt : (∫⁻ y in B \ ball x R, ENNReal.ofReal (|v y| * ‖y - x‖ ^ (-(d : ℝ) - β))) ≤
      ∫⁻ y in B \ ball x R, ENNReal.ofReal M * ENNReal.ofReal (‖y - x‖ ^ a) := by
    apply lintegral_mono_ae
    filter_upwards [hv, ae_restrict_mem (hB.diff measurableSet_ball)] with y hy hyB
    have hDist : R ≤ ‖y - x‖ := by
      simpa only [mem_ball, dist_eq_norm, not_lt] using hyB.2
    rw [← ENNReal.ofReal_mul hM]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (M * ‖y - x‖ ^ s) * ‖y - x‖ ^ (-(d : ℝ) - β) :=
        mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg (norm_nonneg _) _)
      _ = M * ‖y - x‖ ^ a := by
        rw [mul_assoc, ← Real.rpow_add (hR.trans_le hDist)]
        congr 2
        dsimp only [a]
        ring
  have hOuter := lintegral_mono_set (μ := (volume : Measure (Space d)))
    (f := fun y => ENNReal.ofReal M * ENNReal.ofReal (‖y - x‖ ^ a))
    (show B \ ball x R ⊆ (ball x R)ᶜ from fun _ hy => hy.2)
  refine (mul_le_mul' le_rfl (hInt.trans hOuter)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_norm_rpow_compl_ball hd ha x hR]
  have hRad : 0 ≤ b * (R ^ ((d : ℝ) + a) / (-(d : ℝ) - a)) := by
    apply mul_nonneg hb (div_nonneg (Real.rpow_nonneg hR.le _) _)
    linarith only [ha]
  rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  congr 1
  change R ^ β * (M * (b * (R ^ ((d : ℝ) + a) / (-(d : ℝ) - a)))) = _
  rw [show (d : ℝ) + a = s - β by dsimp only [a]; ring,
    show -(d : ℝ) - a = β - s by dsimp only [a]; ring]
  calc
    _ = b / (β - s) * M * (R ^ β * R ^ (s - β)) := by ring
    _ = _ := by rw [← Real.rpow_add hR, show β + (s - β) = s by ring]

/-- A bounded slice with local order-s boundary height controls both the
actual ordinary tail and the modified tail centered by its literal average.
The height bound and measurability are required on the individual slice,
so the estimate applies on the almost-everywhere slices of a weak solution. -/
theorem hopf_small_scale_tail_and_centered_modified_tail_le
    {d : ℕ} (hd : 0 < d) {s σ : ℝ} (hs : 0 < s) (hσs : σ < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε R : ℝ}, 0 < ε → 0 < R →
      ∀ (B : Set (Space d)), MeasurableSet B →
      ∀ (x : Space d) (A : ℝ), 0 ≤ A →
      ∀ (u : SpaceTime d → ℝ) (t : ℝ),
        AEStronglyMeasurable (fun y => u (t, y)) volume →
        (∀ᵐ y ∂volume, |u (t, y)| ≤ 1) →
        (∀ᵐ y ∂volume.restrict (ball x (ε / 16)),
          |u (t, y)| ≤ A * ε ^ (-s) * ‖y - x‖ ^ s) →
      let m := ⨍ y in ball x R, u (t, y) ∂volume
      let H := ENNReal.ofReal (C * (1 + A) * ε ^ (-s) * R ^ s)
      tail s R x u t ≤ H ∧ modifiedTail s σ B R x (fun z => u z - m) t ≤ H := by
  let V := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1)
  let C := (V / s + 2 * (V / (s - σ))) * (1 + (16 : ℝ) ^ s)
  have hV : 0 < V := by
    dsimp only [V]; exact mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)
  have hσ := sub_pos.mpr hσs
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε R hε hR B hB x A hA u t hu hu₀ hLocal m H
  let L := (A + (16 : ℝ) ^ s) * ε ^ (-s)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hPower : ∀ᵐ y ∂volume, |u (t, y)| ≤ L * ‖y - x‖ ^ s := by
    filter_upwards [hu₀, (ae_restrict_iff' measurableSet_ball).mp hLocal] with y hy hSmall
    by_cases hNear : y ∈ ball x (ε / 16)
    · exact (hSmall hNear).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) s))
          (Real.rpow_nonneg hε.le _)) (Real.rpow_nonneg (norm_nonneg _) s))
    · have hDist : ε / 16 ≤ ‖y - x‖ := by
        simpa only [mem_ball, dist_eq_norm, not_lt] using hNear
      have hRadius : (ε / 16) ^ s ≤ ‖y - x‖ ^ s :=
        Real.rpow_le_rpow (div_nonneg hε.le (by norm_num)) hDist hs.le
      have hFactor : (16 : ℝ) ^ s * ε ^ (-s) * (ε / 16) ^ s = 1 := by
        rw [Real.div_rpow hε.le (by norm_num), Real.rpow_neg hε.le]
        field_simp [(Real.rpow_pos_of_pos hε s).ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)
          < 16) s).ne']
      refine hy.trans (hFactor.ge.trans ?_)
      exact (mul_le_mul_of_nonneg_left hRadius (by positivity)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (Real.rpow_nonneg hε.le _))
          (Real.rpow_nonneg (norm_nonneg _) s))
  have hMean : |m| ≤ L * R ^ s := by
    apply hopf_ball_mean_le x hR (by positivity) _ hu.restrict
    filter_upwards [ae_restrict_of_ae hPower, ae_restrict_mem measurableSet_ball] with y hy hyB
    have hDist : ‖y - x‖ ≤ R := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp hyB).le
    exact hy.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hDist hs.le) hL)
  have hCentered : ∀ᵐ y ∂volume.restrict (B \ ball x R),
      |u (t, y) - m| ≤ (2 * L) * ‖y - x‖ ^ s := by
    filter_upwards [ae_restrict_of_ae hPower, ae_restrict_mem (hB.diff measurableSet_ball)]
      with y hy hyB
    have hDist : R ≤ ‖y - x‖ := by
      simpa only [mem_ball, dist_eq_norm, not_lt] using hyB.2
    have hM := hMean.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hDist hs.le) hL)
    exact ((abs_sub _ _).trans (add_le_add hy hM)).trans_eq (by ring)
  have hScale₁ := power_bound_normalized_tail_le hd
    (show s < 2 * s by linarith only [hs]) hR hL x univ MeasurableSet.univ _
    (ae_restrict_of_ae hPower)
  have hScale₂ := power_bound_normalized_tail_le hd
    (show s < 2 * s - σ by linarith only [hσs]) hR (by positivity : 0 ≤ 2 * L)
      x B hB _ hCentered
  have hOrd : tail s R x u t ≤ ENNReal.ofReal (V / s * L * R ^ s) := by
    unfold tail
    have heq (y : Space d) :
        |u (t, y)| / ‖y - x‖ ^ ((d : ℝ) + 2 * s) =
          |u (t, y)| * ‖y - x‖ ^ (-(d : ℝ) - 2 * s) := by
      rw [div_eq_mul_inv, show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
        Real.rpow_neg (norm_nonneg _)]
    simp only [heq]
    have hSet : (univ : Set (Space d)) \ ball x R = (ball x R)ᶜ := by ext y; simp
    simpa only [V, hSet, show 2 * s - s = s by ring] using hScale₁
  have hMod : modifiedTail s σ B R x (fun z => u z - m) t ≤
      ENNReal.ofReal ((2 * (V / (s - σ))) * L * R ^ s) := by
    unfold modifiedTail
    have hSc : V / (s - σ) * (2 * L) * R ^ s = (2 * (V / (s - σ))) * L * R ^ s := by ring
    have hScale₂' : ENNReal.ofReal (R ^ (2 * s - σ)) *
        (∫⁻ y in B \ ball x R,
          ENNReal.ofReal (|u (t, y) - m| * ‖y - x‖ ^ (-(d : ℝ) - 2 * s + σ))) ≤
        ENNReal.ofReal (V / (s - σ) * (2 * L) * R ^ s) := by
      simpa only [V, show (2 * s - σ) - s = s - σ by ring,
        show -(d : ℝ) - (2 * s - σ) = -(d : ℝ) - 2 * s + σ by ring] using hScale₂
    exact hScale₂'.trans_eq (congrArg ENNReal.ofReal hSc)
  have hLbound : L ≤ ((1 + (16 : ℝ) ^ s) * (1 + A)) * ε ^ (-s) := by
    dsimp only [L]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε.le _)
    nlinarith only [mul_nonneg hA (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) s)]
  have hTotal (J : ℝ) (hJ : 0 ≤ J) (hJ' : J ≤ V / s + 2 * (V / (s - σ))) :
      J * L * R ^ s ≤ C * (1 + A) * ε ^ (-s) * R ^ s := by
    calc
      _ ≤ (V / s + 2 * (V / (s - σ))) * L * R ^ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ' hL) (Real.rpow_nonneg hR.le _)
      _ ≤ _ := by
        dsimp only [C]
        rw [show (V / s + 2 * (V / (s - σ))) * (1 + (16 : ℝ) ^ s) *
          (1 + A) * ε ^ (-s) = (V / s + 2 * (V / (s - σ))) *
            ((1 + (16 : ℝ) ^ s) * (1 + A) * ε ^ (-s)) by ring]
        gcongr
  exact ⟨hOrd.trans (ENNReal.ofReal_le_ofReal (hTotal _ (by positivity)
      (le_add_of_nonneg_right (by positivity)))),
    hMod.trans (ENNReal.ofReal_le_ofReal (hTotal _ (by positivity)
      (le_add_of_nonneg_left (by positivity))))⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
