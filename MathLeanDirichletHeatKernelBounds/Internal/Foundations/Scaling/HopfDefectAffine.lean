/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel

/-! Affine normalization of the literal cap defect in the Hopf freezing step. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Variational.Applications
open scoped ENNReal

variable {d : ℕ}

/-- The time anchor leaves room for a normalized half-scale cap before time zero. -/
def hopfDefectTimeAnchor (s t₀ b : ℝ) : ℝ := min 0 (t₀ + b ^ (2 * s) / 2)

/-- A radius-`b*r` cap centered at the image of `(τ,x₀)` pulls back to the
radius-`r` cap centered at `(τ,x₀)`, with the spatial domain pulled back by the
same affine map. -/
theorem hopfDefect_spacetimeAffine_preimage_centeredCylinder
    (T : ℝ) (z : Space d) (b s τ r : ℝ) (hb : 0 < b) (hr : 0 < r)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) (Ω : Set (Space d)) :
    spacetimeAffine T z b s hb O ⁻¹'
        centeredCylinder s Ω (T + b ^ (2 * s) * τ) (spatialAffine z b hb O x₀) (b * r) =
      centeredCylinder s (spatialAffine z b hb O ⁻¹' Ω) τ x₀ r := by
  let S := spatialAffine z b hb O
  have hpow : (b * r) ^ (2 * s) = b ^ (2 * s) * r ^ (2 * s) :=
    Real.mul_rpow hb.le hr.le
  have htop : timeAffine T b s hb τ = T + b ^ (2 * s) * τ := by
    simp [timeAffine_apply]
  have hleft : timeAffine T b s hb (τ - r ^ (2 * s)) =
      T + b ^ (2 * s) * τ - (b * r) ^ (2 * s) := by
    rw [timeAffine_apply, hpow]
    ring
  have htime : timeAffine T b s hb ⁻¹'
      backwardInterval s (T + b ^ (2 * s) * τ) (b * r) =
      backwardInterval s τ r := by
    change timeAffine T b s hb ⁻¹'
      Ioo ((T + b ^ (2 * s) * τ) - (b * r) ^ (2 * s))
        (T + b ^ (2 * s) * τ) = Ioo (τ - r ^ (2 * s)) τ
    rw [timeAffine_preimage_Ioo]
    rw [← hleft, ← htop]
    exact congrArg₂ Ioo
      ((timeAffine T b s hb).symm_apply_apply (τ - r ^ (2 * s)))
      ((timeAffine T b s hb).symm_apply_apply τ)
  have hball : S ⁻¹' ball (S x₀) (b * r) = ball x₀ r :=
    spatialAffine_preimage_ball z b hb O x₀ r
  ext p
  rcases p with ⟨t, x⟩
  change (timeAffine T b s hb t ∈
        backwardInterval s (T + b ^ (2 * s) * τ) (b * r) ∧
      (spatialAffine z b hb O x ∈ Ω ∧
        spatialAffine z b hb O x ∈ ball (S x₀) (b * r))) ↔
    (t ∈ backwardInterval s τ r ∧
      (x ∈ spatialAffine z b hb O ⁻¹' Ω ∧ x ∈ ball x₀ r))
  have htmem : timeAffine T b s hb t ∈
      backwardInterval s (T + b ^ (2 * s) * τ) (b * r) ↔
      t ∈ backwardInterval s τ r := by
    have h := congrArg (fun A : Set ℝ => t ∈ A) htime
    exact Iff.of_eq h
  have hx : spatialAffine z b hb O x ∈ ball (S x₀) (b * r) ↔ x ∈ ball x₀ r := by
    have h := congrArg (fun A : Set (Space d) => x ∈ A) hball
    exact Iff.of_eq h
  simp only [Set.mem_preimage]
  rw [htmem, hx]

/-- The chosen anchor makes the physical time `t₀` occur at a normalized time
in the closed-left half interval. The same structural radius places the anchor
cylinder inside the unit cylinder for every center in the prescribed cap. -/
theorem hopfDefect_normalization_data
    (s t₀ : ℝ) (z : Space d) (b : ℝ)
    (hs : 0 < s) (hb : 0 < b) (hb8 : b ≤ 1 / 8)
    (hbscale : b ^ (2 * s) ≤ (1 - (1 / 2 : ℝ) ^ (2 * s)) / 2)
    (ht₀ : t₀ ∈ Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0)
    (hz : z ∈ closedBall (0 : Space d) (3 / 4 : ℝ)) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let T := hopfDefectTimeAnchor s t₀ b
    let P := spacetimeAffine T z b s hb O
    ∃ τ : ℝ, -(1 / 2 : ℝ) ≤ τ ∧ τ < 0 ∧ P (τ, 0) = (t₀, z) ∧
      centeredCylinder s (Set.univ : Set (Space d)) T z b ⊆
        cylinder s (Set.univ : Set (Space d)) 1 := by
  dsimp only
  let T := hopfDefectTimeAnchor s t₀ b
  let P := spacetimeAffine T z b s hb O
  let a := (1 / 2 : ℝ) ^ (2 * s)
  let bp := b ^ (2 * s)
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hbp : 0 < bp := Real.rpow_pos_of_pos hb _
  have hTlo : -a < T := by
    dsimp [T, hopfDefectTimeAnchor, a, bp]
    apply lt_min
    · linarith
    · linarith [ht₀.1, hbp]
  have hTt₀ : t₀ < T := by
    dsimp [T, hopfDefectTimeAnchor, bp]
    apply lt_min
    · exact ht₀.2
    · linarith [hbp]
  have hTright : T ≤ t₀ + bp / 2 := by
    dsimp [T, hopfDefectTimeAnchor]
    exact min_le_right _ _
  let τ := (t₀ - T) / bp
  have hτlo : -(1 / 2 : ℝ) ≤ τ := by
    apply (le_div_iff₀ hbp).2
    linarith only [hTright]
  have hτhi : τ < 0 := by
    exact div_neg_of_neg_of_pos (sub_neg.mpr hTt₀) hbp
  have hP : P (τ, 0) = (t₀, z) := by
    apply Prod.ext
    · change timeAffine T b s hb τ = t₀
      rw [timeAffine_apply]
      dsimp only [τ, bp]
      field_simp [ne_of_gt hbp]
      ring
    · change spatialAffine z b hb O 0 = z
      simp only [spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hsum : a + bp < 1 := by
    dsimp only [a, bp]
    linarith [hbscale, ha1]
  have hTleft : -1 < T - bp := by linarith [hTlo, hsum]
  have hleft : 0 - (1 : ℝ) ^ (2 * s) ≤ T - bp := by
    simpa using hTleft.le
  have hTle : T ≤ 0 := by
    dsimp [T, hopfDefectTimeAnchor]
    exact min_le_left _ _
  have hzNorm : ‖z‖ ≤ (3 / 4 : ℝ) := by
    simpa [dist_eq_norm] using hz
  have hspace : ‖z - (0 : Space d)‖ + b ≤ 1 := by
    simpa using (show ‖z‖ + b ≤ 1 by linarith [hzNorm, hb8])
  have hsubset : centeredCylinder s (Set.univ : Set (Space d)) T z b ⊆
      centeredCylinder s (Set.univ : Set (Space d)) 0 0 1 :=
    centeredCylinder_subset hleft hTle hspace
  refine ⟨τ, hτlo, hτhi, hP, ?_⟩
  simpa [centeredCylinder, backwardInterval, cylinder] using hsubset

/-- Literal cap `L¹` mass has the exact space-time Jacobian under the affine
normalization. This transports only the integral of the actual difference. -/
theorem hopfDefect_integral_affine
    (s T τ r : ℝ) (z : Space d) (b : ℝ) (hb : 0 < b) (hr : 0 < r)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) (Ω : Set (Space d))
    (f g : SpaceTime d → ℝ)
    (hA : MeasurableSet (centeredCylinder s Ω (T + b ^ (2 * s) * τ)
      (spatialAffine z b hb O x₀) (b * r)))
    (hfg : IntegrableOn (fun w => f w - g w) (centeredCylinder s Ω (T + b ^ (2 * s) * τ)
      (spatialAffine z b hb O x₀) (b * r)) volume) :
    ∫ w in centeredCylinder s Ω (T + b ^ (2 * s) * τ) (spatialAffine z b hb O x₀) (b * r),
        |f w - g w| =
      b ^ ((d : ℝ) + 2 * s) *
        ∫ w in centeredCylinder s (spatialAffine z b hb O ⁻¹' Ω) τ x₀ r,
          |f (spacetimeAffine T z b s hb O w) -
            g (spacetimeAffine T z b s hb O w)| := by
  let A := centeredCylinder s Ω (T + b ^ (2 * s) * τ) (spatialAffine z b hb O x₀) (b * r)
  let P := spacetimeAffine T z b s hb O
  have hpre := hopfDefect_spacetimeAffine_preimage_centeredCylinder
    T z b s τ r hb hr O x₀ Ω
  have hchange := (spacetimeAffine_integral_restrict_of_integrable T z b s 1 hb O A hA
    (fun w : SpaceTime d => |f w - g w|) hfg.abs).2
  rw [hpre] at hchange
  have hchange' :
      ∫ w in centeredCylinder s (spatialAffine z b hb O ⁻¹' Ω) τ x₀ r,
        |f (P w) - g (P w)| =
      (b ^ ((d : ℝ) + 2 * s))⁻¹ *
        ∫ w in A, |f w - g w| := by
    simpa only [one_mul, P, A] using hchange
  have hbp : 0 < b ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hb _
  change (∫ w in A, |f w - g w|) = _
  rw [hchange']
  field_simp [ne_of_gt hbp]

/-- Rescaling and freezing commute, including the reflected jump in the
definition of the frozen kernel. -/
theorem rescaleKernel_frozenKernel
    (s T τ : ℝ) (z : Space d) (b : ℝ) (hb : 0 < b)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (K : Kernel d) (x₀ : Space d) :
    rescaleKernel (frozenKernel K (T + b ^ (2 * s) * τ) (spatialAffine z b hb O x₀))
      s T z b hb O = frozenKernel (rescaleKernel K s T z b hb O) τ x₀ := by
  funext t x y
  let S := spatialAffine z b hb O
  have hdiff : S x - S y = b • O (x - y) := by
    calc
      S x - S y = b • O x - b • O y := by simp [S, spatialAffine_apply]
      _ = b • (O x - O y) := (smul_sub b (O x) (O y)).symm
      _ = b • O (x - y) := by rw [map_sub]
  have hplus : S (x₀ + (x - y)) = S x₀ + (S x - S y) := by
    rw [hdiff]
    simp only [S, spatialAffine_apply, map_add, smul_add, add_assoc]
  have hminus : S (x₀ - (x - y)) = S x₀ - (S x - S y) := by
    rw [hdiff]
    simp only [S, spatialAffine_apply, map_sub, smul_sub]
    abel
  simp only [rescaleKernel, frozenKernel, frozenJumpKernel, timeAffine_apply]
  rw [← hplus, ← hminus]
  simp only [mul_add]
  ac_rfl

/-- The normalized Morrey defect multiplied by its space-time Jacobian is the
physical cap budget, with the exact factor `b^(-σ)`. -/
theorem hopfDefect_morrey_budget_scale
    (s σ eps r b C : ℝ)
    (heps : 0 < eps) (hr : 0 < r) (hb : 0 < b) :
    b ^ ((d : ℝ) + 2 * s) *
        (C * (eps / b) ^ (-s + σ) * (r / b) ^ ((d : ℝ) + 3 * s)) =
      C * b ^ (-σ) * eps ^ (-s + σ) * r ^ ((d : ℝ) + 3 * s) := by
  let q := -s + σ
  let p := (d : ℝ) + 3 * s
  let A := (d : ℝ) + 2 * s
  have hq : b ^ q ≠ 0 := (Real.rpow_pos_of_pos hb q).ne'
  have hp : b ^ p ≠ 0 := (Real.rpow_pos_of_pos hb p).ne'
  have hratio : b ^ A / (b ^ q * b ^ p) = b ^ (-σ) := by
    rw [← Real.rpow_add hb q p]
    rw [← Real.rpow_sub hb]
    congr 1
    dsimp [q, p, A]
    ring
  change b ^ A * (C * (eps / b) ^ q * (r / b) ^ p) =
    C * b ^ (-σ) * eps ^ q * r ^ p
  calc
    _ = C * eps ^ q * r ^ p * (b ^ A / (b ^ q * b ^ p)) := by
      rw [Real.div_rpow heps.le hb.le, Real.div_rpow hr.le hb.le]
      field_simp [hq, hp]
    _ = C * b ^ (-σ) * eps ^ q * r ^ p := by rw [hratio]; ring

end MathLeanDirichletHeatKernelBounds.Internal

end
