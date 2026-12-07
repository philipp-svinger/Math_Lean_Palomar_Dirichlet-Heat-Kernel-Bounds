/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition

/-! The quotient mass and ordinary tail with distinct cylinder and cutoff radii. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The shift by the stationary barrier times the actual cylinder quotient mean. -/
def barrierQuotientShift {d : ℕ} (s : ℝ) (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (ψ : Space d → ℝ) (u : SpaceTime d → ℝ) (ρ : ℝ) : SpaceTime d → ℝ :=
  fun z => u z - cylinderAverage s Ω t₀ x₀ ρ (fun w => u w / ψ w.2) * ψ z.2

/-- The ordinary tail of the actual shift, with the original time interval
and an independent spatial cutoff. -/
def barrierQuotientTailNorm {d : ℕ} (s : ℝ) (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (ψ : Space d → ℝ) (u : SpaceTime d → ℝ) (ρ r : ℝ) : ℝ≥0∞ :=
  tailTimeNorm ∞ (backwardInterval s t₀ ρ) s r x₀ (barrierQuotientShift s Ω t₀ x₀ ψ u ρ)

/-- The unnormalized quotient mass centered at its actual cylinder mean. -/
def barrierQuotientMass {d : ℕ} (s : ℝ) (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (ψ : Space d → ℝ) (u : SpaceTime d → ℝ) (ρ : ℝ) : ℝ :=
  ∫ z in centeredCylinder s Ω t₀ x₀ ρ,
    |u z / ψ z.2 - cylinderAverage s Ω t₀ x₀ ρ (fun w => u w / ψ w.2)|

/-- The real quotient excess on finite-tail data. The barred and unbarred
excesses use cutoffs `ρ/4` and `ρ/128`, respectively. -/
def barrierQuotientExcess {d : ℕ} (s : ℝ) (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (ψ : Space d → ℝ) (u : SpaceTime d → ℝ) (ρ r : ℝ) : ℝ :=
  barrierQuotientMass s Ω t₀ x₀ ψ u ρ + (max ρ (boundaryDistance Ω x₀)) ^ (-s) *
    ρ ^ ((d : ℝ) + 2 * s) * (barrierQuotientTailNorm s Ω t₀ x₀ ψ u ρ r).toReal

/-- The depth weight times the parabolic time length increases with radius. -/
theorem depth_weighted_time_length_mono {s ρ R δ : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hδ : 0 ≤ δ) :
    (max ρ δ) ^ (-s) * ρ ^ (2 * s) ≤ (max R δ) ^ (-s) * R ^ (2 * s) := by
  have hR := hρ.trans_le hρR
  have hρδ := hρ.trans_le (le_max_left ρ δ)
  have hRδ := hR.trans_le (le_max_left R δ)
  have hRatio : ρ / max ρ δ ≤ R / max R δ := by
    apply (div_le_div_iff₀ hρδ hRδ).mpr
    rw [mul_max_of_nonneg _ _ hρ.le]
    apply max_le
    · rw [mul_comm ρ R]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hR.le
    · exact (mul_le_mul_of_nonneg_right hρR hδ).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le)
  have hRewrite (r : ℝ) (hr : 0 < r) :
      (max r δ) ^ (-s) * r ^ (2 * s) = (r / max r δ) ^ s * r ^ s := by
    have hPos := hr.trans_le (le_max_left r δ)
    rw [Real.div_rpow hr.le hPos.le, div_eq_mul_inv, ← Real.rpow_neg hPos.le s,
      show 2 * s = s + s by ring, Real.rpow_add hr]
    ring
  rw [hRewrite ρ hρ, hRewrite R hR]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) hRatio hs.le)
    (Real.rpow_le_rpow hρ.le hρR hs.le) (by positivity) (by positivity)

/-- The measured inverse-distance bound gives integrability of the actual
barrier quotient and its L¹ mass estimate. -/
theorem barrier_quotient_integrable_and_mass_le
    {d : ℕ} {s b : ℝ} (hb : 0 < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (hΩc : Ωᶜ.Nonempty) (t₀ : ℝ) (x₀ : Space d) (R : ℝ)
    (ψ : Space d → ℝ) (hψ : Measurable ψ) (u : SpaceTime d → ℝ)
    (hLower : ∀ x ∈ Ω ∩ ball x₀ R, b * boundaryDistance Ω x ^ s ≤ ψ x) :
    let Q := centeredCylinder s Ω t₀ x₀ R
    AEStronglyMeasurable u (volume.restrict Q) →
    IntegrableOn (fun z : SpaceTime d => |u z| / boundaryDistance Ω z.2 ^ s) Q volume →
    IntegrableOn (fun z : SpaceTime d => u z / ψ z.2) Q volume ∧
      (∫ z in Q, |u z / ψ z.2|) ≤
        b⁻¹ * ∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s := by
  intro Q hu hWeight
  have hMeas : MeasurableSet Q := measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball)
  have hQ : ∀ᵐ z ∂volume.restrict Q,
      |u z / ψ z.2| ≤ b⁻¹ * (|u z| / boundaryDistance Ω z.2 ^ s) := by
    filter_upwards [ae_restrict_mem hMeas] with z hz
    have hδ : 0 < boundaryDistance Ω z.2 ^ s :=
      Real.rpow_pos_of_pos (boundaryDistance_pos hΩ hΩc hz.2.1) _
    have hPos : 0 < b * boundaryDistance Ω z.2 ^ s := mul_pos hb hδ
    calc
      |u z / ψ z.2| = |u z| / ψ z.2 := by rw [abs_div, abs_of_pos (hPos.trans_le (hLower _ hz.2))]
      _ ≤ |u z| / (b * boundaryDistance Ω z.2 ^ s) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hPos (hLower _ hz.2)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hW := hWeight.const_mul b⁻¹
  have hQInt : IntegrableOn (fun z : SpaceTime d => u z / ψ z.2) Q volume :=
    hW.mono' (hu.aemeasurable.div (hψ.comp measurable_snd).aemeasurable).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hQ)
  exact ⟨hQInt, (integral_mono_ae hQInt.abs hW hQ).trans_eq (integral_const_mul _ _)⟩

/-- Multiply the quotient oscillation by the local barrier height. The full
ball mass agrees with the domain mass because both functions vanish off the
domain on the ball. -/
theorem shifted_ball_lintegral_le_of_quotient
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω) (x₀ : Space d) (a : ℝ)
    (u ψ : Space d → ℝ) (c H : ℝ)
    (hq : IntegrableOn (fun x => u x / ψ x) (Ω ∩ ball x₀ a) volume)
    (hψ : ∀ x ∈ Ω ∩ ball x₀ a, 0 < ψ x ∧ ψ x ≤ H)
    (hZero : ∀ᵐ x ∂volume.restrict (ball x₀ a \ Ω), u x = 0 ∧ ψ x = 0) :
    (∫⁻ x in ball x₀ a, ENNReal.ofReal |u x - c * ψ x|) ≤
      ENNReal.ofReal (H * ∫ x in Ω ∩ ball x₀ a, |u x / ψ x - c|) := by
  let B := ball x₀ a
  let D := Ω ∩ B
  let E := B \ Ω
  let F (x : Space d) := ENNReal.ofReal |u x - c * ψ x|
  let G (x : Space d) := H * |u x / ψ x - c|
  have hD : MeasurableSet D := hΩ.measurableSet.inter measurableSet_ball
  have hE : MeasurableSet E := measurableSet_ball.diff hΩ.measurableSet
  have hUnion : D ∪ E = B := by
    ext x
    simp only [D, E, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hDisj : Disjoint D E := Set.disjoint_left.mpr fun _ hx hxE => hxE.2 hx.1
  have hEF : ∫⁻ x in E, F x = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hZero] with x hx
    simp [F, hx.1, hx.2]
  have hDom : ∀ᵐ x ∂volume.restrict D, F x ≤ ENNReal.ofReal (G x) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    obtain ⟨hψx, hHeight⟩ := hψ x hx
    have he : u x - c * ψ x = ψ x * (u x / ψ x - c) := by field_simp [hψx.ne']
    apply ENNReal.ofReal_le_ofReal
    dsimp only [F, G]
    rw [he, abs_mul, abs_of_pos hψx]
    exact mul_le_mul_of_nonneg_right hHeight (abs_nonneg _)
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hGI : IntegrableOn G D volume := ((hq.sub (integrable_const c)).abs).const_mul H
  have hG0 : 0 ≤ᵐ[volume.restrict D] G := by
    filter_upwards [ae_restrict_mem hD] with x hx
    exact mul_nonneg ((hψ x hx).1.le.trans (hψ x hx).2) (abs_nonneg _)
  change (∫⁻ x in B, F x) ≤ _
  rw [← hUnion, Measure.restrict_union hDisj hE, lintegral_add_measure, hEF, add_zero]
  exact (lintegral_mono_ae hDom).trans_eq
    ((ofReal_integral_eq_lintegral_ofReal hGI hG0).symm.trans
      (congrArg ENNReal.ofReal (integral_const_mul _ _)))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
