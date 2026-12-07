/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryForcedPhysicalHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.HolderDistanceGluing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundaryDistanceTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The stationary specialization of the spatial boundary argument. A
pointwise distance power bound supplies the actual local height and tail
for the forced interior estimate, including when the patch radius is capped. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- Given the pointwise boundary-distance bound on `B₃⁄₄`, the stationary
forced equation gives the spatial Hölder bound on the entire `B₃⁄₅`.
The structural constant is uniform over open domains and profiles. -/
theorem stationary_forced_boundary_holder_of_distance_power_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (κ : ℝ) (hκ : 0 < κ) (hκmax : κ < min (2 * s) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (Ω : Set (Space d)), IsOpen Ω → (0 : Space d) ∈ Ωᶜ →
      ∀ (u f : Space d → ℝ), Continuous u →
        MemLp f ⊤ (volume.restrict (ball (0 : Space d) 1 ∩ Ω)) →
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b)
          (ball (0 : Space d) 1 ∩ Ω) (fun z => u z.2) (fun z => f z.2)) →
      ∀ A : ℝ, 0 ≤ A →
        (∀ y ∈ ball (0 : Space d) (3 / 4), |u y| ≤ A * boundaryDistance Ω y ^ κ) →
      ∀ x ∈ ball (0 : Space d) (3 / 5), ∀ y ∈ ball (0 : Space d) (3 / 5),
        |u x - u y| ≤ C * (A + (weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 1 ∩ Ω))).toReal) * ‖x - y‖ ^ κ := by
  have hκ₂ : κ < 2 * s := hκmax.trans_le (min_le_left _ _)
  obtain ⟨ρ, Ci, hρ, hρhalf, hCi, hInterior⟩ :=
    stationary_publicWeak_forced_physical_interior_holder_exists hd hs hs₁ hlower hupper κ hκ hκmax
  obtain ⟨Ct, hCt, hTailBound⟩ := tail_le_of_boundaryDistance_power_exists hd hs hs₁ hκ hκ₂
    10 (by norm_num)
  let θ := ρ / 10
  have hθ : 0 < θ ∧ θ ≤ 1 := ⟨div_pos hρ (by norm_num), by dsimp only [θ]; linarith⟩
  let B := Ci * ((12 : ℝ) ^ κ + Ct + 1)
  let C := B + 2 * (1 + θ⁻¹) ^ κ
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K₀ hK htrans Ω hΩ hzero u f hu hf hWeak A hA hPower
  let S := ball (0 : Space d) (3 / 5)
  let δ := boundaryDistance Ω
  let D := ball (0 : Space d) 1 ∩ Ω
  let F := (eLpNorm f ⊤ (volume.restrict D)).toReal
  let W := A + (weightedTailNorm s u).toReal + F
  have hWt : 0 ≤ (weightedTailNorm s u).toReal := ENNReal.toReal_nonneg
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := add_nonneg (add_nonneg hA hWt) hF
  have hAW : A ≤ W := by dsimp only [W]; linarith
  have hWF : F ≤ W := le_add_of_nonneg_left (add_nonneg hA hWt)
  obtain ⟨v, _, huv, hvTail, _⟩ := stationary_publicWeak_exists_measurable_profile hWeak
  have huTail : weightedTailNorm s u < ⊤ := by rwa [weightedTailNorm_congr_ae s huv]
  have hGrowth (x : Space d) (hx : x ∈ S) : |u x| ≤ W * δ x ^ κ :=
    (hPower x ((ball_subset_ball (by norm_num : (3 / 5 : ℝ) ≤ 3 / 4)) hx)).trans
      (mul_le_mul_of_nonneg_right hAW (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _))
  have hPair (x y : Space d) (hx : x ∈ S) (_hy : y ∈ S) (hclose : dist x y < θ * δ x) :
      |u x - u y| ≤ B * W * dist x y ^ κ := by
    have hxΩ : x ∈ Ω := by
      by_contra hx'
      have hδzero : δ x = 0 := boundaryDistance_zero_of_compl hx'
      rw [hδzero, mul_zero] at hclose
      exact dist_nonneg.not_gt hclose
    have hδpos : 0 < δ x := boundaryDistance_pos hΩ ⟨0, hzero⟩ hxΩ
    have hxsmall : dist x 0 < 3 / 5 := mem_ball.mp hx
    have hδle : δ x < 3 / 5 := by
      have h := boundaryDistance_le_add_dist Ω x 0
      rw [boundaryDistance_zero_of_compl hzero, zero_add] at h
      exact h.trans_lt hxsmall
    let r := min (δ x / 4) (1 / 16 : ℝ)
    have hr : 0 < r := lt_min (div_pos hδpos (by norm_num)) (by norm_num)
    have hr₁ : r ≤ 1 / 16 := min_le_right _ _
    have hrδ : r ≤ δ x / 4 := min_le_left _ _
    have hrOne : r ≤ 1 := hr₁.trans (by norm_num)
    have hδr : δ x ≤ 10 * r := by
      have h : δ x / 10 ≤ r := le_min (by linarith only [hδpos]) (by linarith only [hδle])
      linarith only [h]
    have hgeom (z : Space d) (hz : z ∈ ball x (2 * r)) :
        z ∈ ball (0 : Space d) (3 / 4) ∧ z ∈ Ω := by
      refine ⟨?_, ball_boundaryDistance_subset hxΩ hΩ ⟨0, hzero⟩ ?_⟩
      · have hz' : dist z x < 2 * r := mem_ball.mp hz
        exact mem_ball.mpr ((dist_triangle z x 0).trans_lt (by linarith only [hz', hxsmall, hr₁]))
      · exact ball_subset_ball (by linarith only [hrδ, hδpos]) hz
    have hsub : ball x (2 * r) ⊆ D := fun z hz =>
      ⟨ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1) (hgeom z hz).1, (hgeom z hz).2⟩
    have hmeasure := Measure.restrict_mono_set (volume : Measure (Space d)) hsub
    have hfᵣ := hf.mono_measure hmeasure
    have hWeakᵣ (a b : ℝ) (hab : a < b) :
        IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b) (ball x (2 * r))
          (fun z => u z.2) (fun z => f z.2) :=
      IsWeakSolution.restrict_space s (fun _ => K₀) _ _ _ _ _ (hWeak a b hab) isOpen_ball hsub
    let M := (12 : ℝ) ^ κ * W * r ^ κ
    have hM : 0 ≤ M := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hW)
      (Real.rpow_nonneg hr.le _)
    have hHeight : ∀ᵐ z ∂volume.restrict (ball x (2 * r)), |u z| ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hz' : dist z x < 2 * r := mem_ball.mp hz
      have hδz : δ z ≤ 12 * r := by linarith only [boundaryDistance_le_add_dist Ω z x, hδr, hz']
      calc
        _ ≤ A * δ z ^ κ := hPower z (hgeom z hz).1
        _ ≤ W * (12 * r) ^ κ := mul_le_mul hAW
          (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) hδz hκ.le)
          (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _) hW
        _ = M := by rw [Real.mul_rpow (by norm_num) hr.le]; dsimp only [M]; ring
    have hTail := (hTailBound Ω u hu.measurable.aemeasurable huTail A hA hPower x hx r hr
      (hr₁.trans (by norm_num)) hδr).2
    have hTailW : (tail s r x (fun z => u z.2) 0).toReal ≤ Ct * W * r ^ κ :=
      hTail.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hF) hCt.le) (Real.rpow_nonneg hr.le _))
    have hSource : r ^ (2 * s) *
        (eLpNorm f ⊤ (volume.restrict (ball x (2 * r)))).toReal ≤ W * r ^ κ := by
      have hForce : (eLpNorm f ⊤ (volume.restrict (ball x (2 * r)))).toReal ≤ W :=
        ((ENNReal.toReal_le_toReal hfᵣ.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne).mpr
          (eLpNorm_mono_measure f hmeasure)).trans hWF
      exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hr hrOne hκ₂.le) hForce
        ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le _)).trans_eq (mul_comm _ _)
    have hθr : θ * δ x ≤ ρ * r := by
      have h : δ x / 10 ≤ r := by linarith only [hδr]
      calc
        θ * δ x = ρ * (δ x / 10) := by dsimp only [θ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h hρ.le
    have hyball : y ∈ ball x (ρ * r) := by rw [mem_ball, dist_comm]; exact hclose.trans_le hθr
    have h := (hInterior K₀ hK htrans x r hr u f hu hfᵣ hWeakᵣ M hM hHeight).2
      x (mem_ball_self (mul_pos hρ hr)) y hyball
    have hBudget : M + (tail s r x (fun z => u z.2) 0).toReal + r ^ (2 * s) *
        (eLpNorm f ⊤ (volume.restrict (ball x (2 * r)))).toReal ≤
        ((12 : ℝ) ^ κ + Ct + 1) * W * r ^ κ := calc
      _ ≤ M + Ct * W * r ^ κ + W * r ^ κ := add_le_add (add_le_add le_rfl hTailW) hSource
      _ = _ := by dsimp only [M]; ring
    calc
      _ ≤ Ci * (((12 : ℝ) ^ κ + Ct + 1) * W * r ^ κ) * (‖x - y‖ / r) ^ κ := h.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBudget hCi.le)
          (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hr.le) _))
      _ = _ := by
        rw [Real.div_rpow (norm_nonneg _) hr.le, dist_eq_norm]
        dsimp only [B]
        field_simp [(Real.rpow_pos_of_pos hr κ).ne']
  intro x hx y hy
  have h := holder_distance_gluing S u δ hκ hθ hW (mul_nonneg hB.le hW)
    (fun z _ => boundaryDistance_nonneg Ω z) hGrowth
    (fun z w _ _ => boundaryDistance_le_add_dist Ω w z |>.trans_eq (by rw [dist_comm]))
    hPair x y hx hy
  rw [dist_eq_norm] at h
  exact h.trans_eq (by dsimp only [C]; ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
