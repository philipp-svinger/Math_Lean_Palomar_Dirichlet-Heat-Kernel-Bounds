/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalRepresentativeShiftedTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicLevelShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local height and physical tails after subtracting the value of an actual
spatial Hölder representative at the center of a buffered patch. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- A continuous local representative can be patched into the raw profile,
preserving its global almost-everywhere class and its exterior data. -/
theorem measurable_spatial_patch_of_representative
    {d : ℕ} {u : Space d → ℝ} (hu : AEMeasurable u volume)
    {E : Set (Space d)} (hE : MeasurableSet E) (w : E → ℝ) (hw : Continuous w)
    (huw : ∀ᵐ y : E ∂volume.comap Subtype.val, u y.val = w y) :
    ∃ v : Space d → ℝ, Measurable v ∧ u =ᵐ[volume] v ∧ ∀ y : E, v y.val = w y := by
  classical
  let v : Space d → ℝ := fun y => if hy : y ∈ E then w ⟨y, hy⟩ else hu.mk u y
  have hv : Measurable v := hw.measurable.dite
    (hu.measurable_mk.comp measurable_subtypeVal) hE
  have hEq : ∀ᵐ y ∂volume.restrict E, ∀ hy : y ∈ E, u y = w ⟨y, hy⟩ := by
    apply (ae_restrict_iff_subtype hE).mpr
    filter_upwards [huw] with y hy
    exact fun _ => hy
  refine ⟨v, hv, ?_, fun y => dite_eq_left y.property⟩
  filter_upwards [ae_imp_of_ae_restrict hEq, hu.ae_eq_mk] with y hy hy₀
  by_cases hmem : y ∈ E
  · simpa only [v, dite_eq_left hmem] using hy hmem hmem
  · simpa only [v, dite_eq_right hmem] using hy₀

/-- The shifted-tail decay on the unit window transports to any fixed
concentric buffer. It estimates the ordinary tail of the whole profile,
including all exterior values. -/
theorem local_holder_shifted_physical_tail_exists
    {d : ℕ} (hd : 0 < d) {s β ρ : ℝ} (hs : 0 < s) (hβ₀ : 0 ≤ β)
    (hβ : β < 2 * s) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ), Measurable u → weightedTailNorm s u < ⊤ →
      ∀ A M : ℝ, 0 ≤ A → 0 ≤ M →
      (∀ y ∈ ball (0 : Space d) ρ, |u y| ≤ M) →
      (∀ y ∈ ball (0 : Space d) ρ, ∀ z ∈ ball (0 : Space d) ρ,
        |u y - u z| ≤ A * ‖y - z‖ ^ β) →
      ∀ x ∈ ball (0 : Space d) (ρ / 2), ∀ R : ℝ, 0 < R → R ≤ ρ / 128 →
        tail s R x (fun z => u z.2 - u x) 0 < ⊤ ∧
        (tail s R x (fun z => u z.2 - u x) 0).toReal ≤
          C * (A + M + (weightedTailNorm s u).toReal) * R ^ β := by
  obtain ⟨C₀, hC₀, htail⟩ := local_representative_shifted_physical_tail_bound_exists hd hs hβ₀ hβ
  let a : ℝ := ρ / 2
  have ha : 0 < a := div_pos hρ (by norm_num)
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine (0 : Space d) a ha O
  let B : ℝ := ((a ^ d)⁻¹) * (1 + a) ^ ((d : ℝ) + 2 * s)
  let L : ℝ := max 1 (max (a ^ β) B)
  have hB : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _)) (by positivity)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C₀ * L * (a⁻¹) ^ β,
    mul_pos (mul_pos hC₀ hL) (Real.rpow_pos_of_pos (inv_pos.mpr ha) _), ?_⟩
  intro u hu huTail A M hA hM huM huHolder x hx R hR hRsmall
  let u₀ : Space d → ℝ := fun y => u (S y)
  have hu₀ : Measurable u₀ := hu.comp S.continuous.measurable
  have hSzero : S (0 : Space d) = 0 := by
    simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hSball (r : ℝ) : S ⁻¹' ball (0 : Space d) (a * r) = ball 0 r := by
    have h := spatialAffine_preimage_ball (0 : Space d) a ha O 0 r
    change S ⁻¹' ball (S 0) (a * r) = ball 0 r at h
    rwa [hSzero] at h
  have hDouble : S ⁻¹' ball (0 : Space d) ρ = ball 0 2 := by
    have heq : a * 2 = ρ := by dsimp only [a]; ring
    rw [← heq, hSball]
  have hUnit : S ⁻¹' ball (0 : Space d) (ρ / 2) = ball 0 1 := by
    simpa only [mul_one] using hSball 1
  have hSball₂ {y : Space d} (hy : y ∈ ball 0 2) : S y ∈ ball 0 ρ := by
    change y ∈ S ⁻¹' ball 0 ρ
    rwa [hDouble]
  have hu₀M (y : Space d) (hy : y ∈ ball 0 2) : |u₀ y| ≤ M := huM _ (hSball₂ hy)
  have hu₀Holder (y : Space d) (hy : y ∈ ball 0 2) (z : Space d) (hz : z ∈ ball 0 2) :
      |u₀ y - u₀ z| ≤ (a ^ β * A) * ‖y - z‖ ^ β := by
    have h := huHolder _ (hSball₂ hy) _ (hSball₂ hz)
    change |u₀ y - u₀ z| ≤ A * ‖S y - S z‖ ^ β at h
    have hdist : ‖S y - S z‖ = a * ‖y - z‖ := by
      simpa only [dist_eq_norm] using spatialAffine_dist (0 : Space d) a ha O y z
    rw [hdist, Real.mul_rpow ha.le (norm_nonneg _)] at h
    exact h.trans_eq (by ring)
  have hW : weightedTailNorm s u₀ ≤ ENNReal.ofReal B * weightedTailNorm s u := by
    dsimp only [B]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ha.le _))]
    simpa only [norm_zero, add_zero, mul_assoc] using
      weightedTailNorm_spatialAffine_le hd s hs u hu (0 : Space d) a ha O
  have hWtop : ENNReal.ofReal B * weightedTailNorm s u < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top huTail
  have hu₀Tail : weightedTailNorm s u₀ < ⊤ := hW.trans_lt hWtop
  have hWreal : (weightedTailNorm s u₀).toReal ≤ B * (weightedTailNorm s u).toReal := by
    have h := (ENNReal.toReal_le_toReal hu₀Tail.ne hWtop.ne).mpr hW
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using h
  let x₀ : Space d := S.symm x
  have hSx : S x₀ = x := S.apply_symm_apply x
  have hx₀ : x₀ ∈ ball (0 : Space d) 1 := by
    rw [← hUnit]
    change S x₀ ∈ ball (0 : Space d) (ρ / 2)
    rwa [hSx]
  have hr : 0 < R / a := div_pos hR ha
  have hrsmall : R / a ≤ 1 / 64 := by
    apply (div_le_iff₀ ha).mpr
    convert hRsmall using 1
    dsimp only [a]
    ring
  obtain ⟨htop, hbound⟩ := htail u₀ u₀ hu₀.aemeasurable hu₀Tail hu₀ Filter.EventuallyEq.rfl
    (a ^ β * A) M (mul_nonneg (Real.rpow_nonneg ha.le _) hA) hM hu₀M hu₀Holder
    x₀ hx₀ (R / a) hr hrsmall
  have hcov : tail s (R / a) x₀ (fun z => u₀ z.2 - u₀ x₀) 0 =
      tail s R x (fun z => u z.2 - u x) 0 := by
    let U : SpaceTime d → ℝ := fun z => u z.2 - u x
    have hU : Measurable U := (hu.comp measurable_snd).sub measurable_const
    have h := tail_spatialAffine hd s hs U hU 0 (0 : Space d) a ha O 0 x₀ (R / a) hr
    change tail s (R / a) x₀ (fun z => u (S z.2) - u x) 0 =
      tail s (a * (R / a)) (S x₀) U 0 at h
    have haR : a * (R / a) = R := by field_simp
    rw [haR, hSx] at h
    simpa only [u₀, hSx] using h
  rw [hcov] at htop hbound
  refine ⟨htop, hbound.trans ?_⟩
  have hheight : a ^ β * A ≤ L * A := mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hA
  have hmass : (weightedTailNorm s u₀).toReal ≤ L * (weightedTailNorm s u).toReal :=
    hWreal.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) ENNReal.toReal_nonneg)
  have hMb : M ≤ L * M := le_mul_of_one_le_left hM (le_max_left _ _)
  have hsum : a ^ β * A + M + (weightedTailNorm s u₀).toReal ≤
      L * (A + M + (weightedTailNorm s u).toReal) := by
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add hheight hMb) hmass
  calc
    _ ≤ C₀ * (L * (A + M + (weightedTailNorm s u).toReal)) * (R / a) ^ β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC₀.le) (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [div_eq_mul_inv, Real.mul_rpow hR.le (inv_nonneg.mpr ha.le)]
      ring

/-- A stationary Hölder profile gives the small-height and time-essential
tail data for its actual constant-shifted weak equation on every buffered
patch. The forcing stays unchanged. -/
theorem stationary_holder_shifted_data_on_patches_exists
    {d : ℕ} (hd : 0 < d) {s β ρ : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hβ₀ : 0 ≤ β) (hβ : β < 2 * s) (hρ : 0 < ρ) (hρ₂ : ρ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Kernel d) (u f : Space d → ℝ),
      Measurable u → weightedTailNorm s u < ⊤ →
      MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
      (∀ a b : ℝ, a < b → IsWeakSolution s K (Ioo a b) (ball (0 : Space d) 2)
        (fun z => u z.2) (fun z => f z.2)) →
      ∀ A M : ℝ, 0 ≤ A → 0 ≤ M →
      (∀ y ∈ ball (0 : Space d) ρ, |u y| ≤ M) →
      (∀ y ∈ ball (0 : Space d) ρ, ∀ z ∈ ball (0 : Space d) ρ,
        |u y - u z| ≤ A * ‖y - z‖ ^ β) →
      ∀ x ∈ ball (0 : Space d) (ρ / 2), ∀ R : ℝ, 0 < R → R ≤ ρ / 128 →
        MemLp f ⊤ (volume.restrict (ball x (2 * R))) ∧
        (∀ a b : ℝ, a < b → IsWeakSolution s K (Ioo a b) (ball x (2 * R))
          (fun z => u z.2 - u x) (fun z => f z.2)) ∧
        let U : SpaceTime d → ℝ := fun z => u z.2 - u x
        let F := (eLpNorm f ⊤ (volume.restrict (ball x (2 * R)))).toReal
        let M₀ := A * (2 * R) ^ β
        ∀ t : ℝ,
          (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (backwardInterval s t R ×ˢ ball x (2 * R)), |U z| ≤ M₀) ∧
          tailTimeNorm ⊤ (backwardInterval s t R) s R x U < ⊤ ∧
          M₀ + (tailTimeNorm ⊤ (backwardInterval s t R) s R x U).toReal + R ^ (2 * s) * F ≤
            C * (A + M + (weightedTailNorm s u).toReal +
              (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal) * R ^ β := by
  obtain ⟨C₀, hC₀, htail⟩ := local_holder_shifted_physical_tail_exists hd hs hβ₀ hβ hρ
  let C : ℝ := (2 : ℝ) ^ β + C₀ + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro K u f hu huTail hf hweak A M hA hM huM huHolder x hx R hR hRsmall
  have hRone : R ≤ 1 := by linarith
  have hxρ : x ∈ ball (0 : Space d) ρ := (ball_subset_ball (by linarith)) hx
  have hball : ball x (2 * R) ⊆ ball (0 : Space d) ρ := by
    intro y hy
    simp only [mem_ball] at hx hy ⊢
    exact (dist_triangle y x 0).trans_lt (by linarith)
  have hball₂ := hball.trans (ball_subset_ball hρ₂)
  have hmeasure := Measure.restrict_mono_set (volume : Measure (Space d)) hball₂
  have hfR := hf.mono_measure hmeasure
  refine ⟨hfR, ?_, ?_⟩
  · intro a b hab
    exact publicWeak_sub_const hd hs hs₁ hab
      (IsWeakSolution.restrict_space s K _ _ _ _ _ (hweak a b hab) isOpen_ball hball₂) (u x)
  intro U F M₀ t
  have hheight : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (backwardInterval s t R ×ˢ ball x (2 * R)), |U z| ≤ M₀ := by
    filter_upwards [ae_restrict_mem ((isOpen_Ioo.prod isOpen_ball).measurableSet)] with z hz
    have hdist : ‖z.2 - x‖ < 2 * R := by simpa only [mem_ball, dist_eq_norm] using hz.2
    exact (huHolder _ (hball hz.2) _ hxρ).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist.le hβ₀) hA)
  obtain ⟨hfinite, htailBound⟩ := htail u hu huTail A M hA hM huM huHolder x hx R hR hRsmall
  have htime : (volume : Measure ℝ).restrict (backwardInterval s t R) ≠ 0 := by
    intro hz
    have h := Measure.restrict_eq_zero.mp hz
    rw [backwardInterval, Real.volume_Ioo, sub_sub_cancel] at h
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne' h
  have hTime : tailTimeNorm ⊤ (backwardInterval s t R) s R x U = tail s R x U 0 := by
    change eLpNorm (fun _ : ℝ => tail s R x U 0) ⊤ _ = _
    rw [eLpNorm_const _ ENNReal.top_ne_zero htime, eNorm_eq_self]
    simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
  refine ⟨hheight, by rwa [hTime], ?_⟩
  rw [hTime]
  let F₂ := (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal
  let W := A + M + (weightedTailNorm s u).toReal + F₂
  have hF₂ : 0 ≤ F₂ := ENNReal.toReal_nonneg
  have hTail₀ : 0 ≤ (weightedTailNorm s u).toReal := ENNReal.toReal_nonneg
  have hA_W : A ≤ W := by dsimp only [W]; linarith
  have hFle : F ≤ F₂ :=
    (ENNReal.toReal_le_toReal hfR.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne).mpr
      (eLpNorm_mono_measure f hmeasure)
  have hF_W : F ≤ W := hFle.trans (by dsimp only [W]; linarith)
  have hpow : 0 ≤ R ^ β := Real.rpow_nonneg hR.le _
  have hheightBound : M₀ ≤ (2 : ℝ) ^ β * W * R ^ β := by
    dsimp only [M₀]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le, ← mul_assoc, mul_comm A]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA_W (Real.rpow_nonneg (by norm_num) _)) hpow
  have htailW : (tail s R x U 0).toReal ≤ C₀ * W * R ^ β :=
    htailBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hF₂) hC₀.le) hpow)
  have hsource : R ^ (2 * s) * F ≤ W * R ^ β := by
    have hm := Real.rpow_le_rpow_of_exponent_ge hR hRone hβ.le
    exact (mul_le_mul hm hF_W ENNReal.toReal_nonneg hpow).trans_eq (mul_comm _ _)
  change M₀ + _ + _ ≤ C * W * R ^ β
  calc
    _ ≤ (2 : ℝ) ^ β * W * R ^ β + C₀ * W * R ^ β + W * R ^ β :=
      add_le_add (add_le_add hheightBound htailW) hsource
    _ = _ := by dsimp only [C]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
