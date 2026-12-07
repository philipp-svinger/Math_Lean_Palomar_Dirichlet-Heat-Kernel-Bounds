/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessAllRadii
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyTailData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FrozenCorrectionParentMass
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds

/-! Recover the actual interior data at the distance-to-boundary radius. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The ordinary tail at half-radius is controlled by the two original
tail terms in the boundary regularity proof. -/
theorem morrey_ordinary_tail_le_modified_and_far
    {d : ℕ} {s σ R M T : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) (hR : 0 < R)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (u : SpaceTime d → ℝ) (t : ℝ)
    (ht : modifiedTail s σ (ball 0 1) (R / 128) x₀ u t ≤ ENNReal.ofReal T)
    (hf : tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal M) :
    tail s (R / 2) x₀ u t ≤
      ENNReal.ofReal ((64 : ℝ) ^ (2 * s - σ) * T + (2 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (2 * s) *
        M) := by
  have hSmall : 0 < R / 128 := by positivity
  have hHalf : 0 < R / 2 := by positivity
  have hRatio : (R / 2) / (R / 128) = 64 := by field_simp [hR.ne']; ring
  have hCut := modifiedTail_le_smaller_radius (s := s) (σ := σ) hSmall hHalf
    (by linarith only [hR]) (ball 0 1) x₀ u t
  rw [hRatio] at hCut
  have hTail := tail_le_modifiedTail_add_origin_tail hs hσ x₀ hx₀ hHalf u t
  have hFar : (R / 2) ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s) ≤
      (2 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (2 * s) := by
    rw [mul_comm ((R / 2) ^ (2 * s))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hHalf.le (by linarith) (by positivity))
      (by positivity)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (64 : ℝ) ^ (2 * s - σ)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (2 * s))]
  exact hTail.trans (add_le_add
    (hCut.trans (mul_le_mul_of_nonneg_left ht bot_le))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hFar) hf))

/-- At the depth radius, the actual interior cylinder has the normalized
mass, tail and mixed source bounds required by the interior Campanato
estimate. The same formula covers the fixed radius for far interior centers. -/
theorem morrey_interior_depth_and_excess_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (Rcap : ℝ) (hRcap : 0 < Rcap) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧ R₀ ≤ Rcap ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 2) →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R₀
        let D := Ω ∩ ball x₀ R₀
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := (mixedLpNorm q r I D f).toReal
        let p := (d : ℝ) + 2 * s
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let β := min (s - ε) (2 * s - k)
        let R := min (boundaryDistance Ω x₀ / 2) R₀
        let J := backwardInterval s t₀ R
        let B := ball x₀ R
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R₀ \ Ω))] 0 →
        mixedLpNorm q r I D f < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
          IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s)
            (centeredCylinder s Ω t₀ x₀ ρ) volume ∧
          morreyExcess s σ Ω t₀ x₀ ρ u ≤ C * ρ ^ (p + min (s - k) (-ε)) * (M + S.toReal + F)) ∧
        ∃ T : ℝ, 0 ≤ T ∧ 0 < R ∧ IsWeakSolution s K J B u f ∧
          mixedLpNorm q r J B f < ∞ ∧
          (∀ᵐ t ∂volume.restrict J, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) ∧
          R ^ (-p) * (∫ z in J ×ˢ B, |u z|) + T + R ^ (2 * s - k) * (mixedLpNorm q r J B f).toReal ≤
            C * R ^ β * (M + S.toReal + F) := by
  obtain ⟨C₀, R₀, hC₀, hR₀, hR₀fit, hR₀cap, hMorrey⟩ :=
    morrey_excess_all_radii_on_compact_patch_with_cap_exists
      hd hs hs₁ hds hα hσ hσs hε hεs hlambda hLambda hq hr hgap hΩ hΩc Rcap hRcap
  have hExterior := hΩc
  obtain ⟨y, hy⟩ := hExterior
  let A := max 2 ((1 + ‖y‖) / R₀)
  let p := (d : ℝ) + 2 * s
  let C₁ := A ^ s * C₀
  let C₂ := ((2 : ℝ) ^ s + (64 : ℝ) ^ (2 * s - σ)) * C₁ + (2 : ℝ) ^ p + 1
  let C := C₂ + C₀
  have hA : 0 < A := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hC₁ : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos hA _) hC₀
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  have hC : 0 < C := add_pos hC₂ hC₀
  refine ⟨C, R₀, hC, hR₀, hR₀fit, hR₀cap, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ u f M hM I D S F p' k β R J B hu hZero hf hHeight hS
  have hData := hMorrey K hK hHolder t₀ x₀ ht₀ hx₀.2 u f M hM hu hZero hf hHeight hS
  have hAll (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
      IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s)
        (centeredCylinder s Ω t₀ x₀ ρ) volume ∧
      morreyExcess s σ Ω t₀ x₀ ρ u ≤ C * ρ ^ (p' + min (s - k) (-ε)) * (M + S.toReal + F) := by
    obtain ⟨hi, _, he⟩ := hData ρ hρ hρR
    refine ⟨hi, he.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₂.le) (by positivity)) (by positivity)
  refine ⟨hAll, ?_⟩
  let L := boundaryDistance Ω x₀
  have hL : 0 < L := boundaryDistance_pos hΩ.1 hΩc hx₀.1
  have hR : 0 < R := lt_min (half_pos hL) hR₀
  have hRR₀ : R ≤ R₀ := min_le_right _ _
  have hRL : R ≤ L := (min_le_left _ _).trans (by linarith)
  have hLScale : L ≤ A * R := by
    by_cases h : L / 2 ≤ R₀
    · change L ≤ A * min (L / 2) R₀
      rw [min_eq_left h]
      exact (show L = 2 * (L / 2) by ring).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · change L ≤ A * min (L / 2) R₀
      rw [min_eq_right (le_of_not_ge h)]
      have hx : ‖x₀‖ < 1 / 2 := mem_ball_zero_iff.mp hx₀.2
      have hz := boundaryDistance_le_add_dist Ω x₀ y
      rw [boundaryDistance_zero_of_compl hy, zero_add, dist_eq_norm] at hz
      have he := norm_sub_le x₀ y
      refine (show L ≤ 1 + ‖y‖ by linarith only [hx, he, hz]).trans ?_
      rw [← div_mul_cancel₀ (1 + ‖y‖) hR₀.ne']
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hR₀.le
  have hBΩ : B ⊆ Ω := (ball_subset_ball hRL).trans (ball_boundaryDistance_subset hx₀.1 hΩ.1 hΩc)
  have hJ : J ⊆ I := by
    apply backwardInterval_subset _ le_rfl
    exact sub_le_sub_left (Real.rpow_le_rpow hR.le hRR₀ (by positivity)) _
  have hBd : B ⊆ D := subset_inter hBΩ (ball_subset_ball hRR₀)
  have huJ := IsWeakSolution.restrict s K I J D B u f hu isOpen_Ioo hJ isOpen_ball hBd
  have hfJ := frozen_mixed_source_norm_mono q r hJ hBd hu.2.2.2.2.1
  let B₀ := M + S.toReal + F
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  obtain ⟨hInt, hTFin, hExcess⟩ := hData R hR hRR₀
  let Φ := morreyExcess s σ Ω t₀ x₀ R u
  let γ := p + min (s - k) (-ε)
  have hExp : s + -p + γ = β := by
    dsimp only [γ, β]
    rcases le_total (s - k) (-ε) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_left (by linarith)]
      ring
  have hΦ : 0 ≤ Φ := morreyExcess_nonneg s σ Ω t₀ x₀ hR u
  have hMain : L ^ s * R ^ (-p) * Φ ≤ C₁ * R ^ β * B₀ := by
    calc
      _ ≤ (A * R) ^ s * R ^ (-p) * (C₀ * R ^ γ * B₀) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hL.le hLScale hs.le) (by positivity)) hExcess hΦ (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hA.le hR.le,
          show (A ^ s * R ^ s) * R ^ (-p) * (C₀ * R ^ γ * B₀) =
            (A ^ s * C₀) * (R ^ s * R ^ (-p) * R ^ γ) * B₀ by ring,
          ← Real.rpow_add hR, ← Real.rpow_add hR, hExp]
  let T₀ := (modifiedTailTimeNorm ∞ J s σ (ball 0 1) (R / 128) x₀ u).toReal
  let T := (64 : ℝ) ^ (2 * s - σ) * T₀ + (2 : ℝ) ^ p * R ^ (2 * s) * S.toReal
  have hT₀ : 0 ≤ T₀ := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have htmod : ∀ᵐ t ∂volume.restrict J,
      modifiedTail s σ (ball 0 1) (R / 128) x₀ u t ≤ ENNReal.ofReal T₀ := by
    apply (modifiedTailTimeNorm_top_le_iff_ae s σ (R / 128) J (ball 0 1) x₀ u huJ.2.2.2.1 _).1
    rw [show ENNReal.ofReal T₀ = modifiedTailTimeNorm ∞ J s σ
      (ball 0 1) (R / 128) x₀ u from ENNReal.ofReal_toReal hTFin.ne]
  have hFar₀ := (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top I s 1 0 u
    hu.2.2.2.1 hS).2
  have hTail : ∀ᵐ t ∂volume.restrict J, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T := by
    filter_upwards [htmod, ae_restrict_of_ae_restrict_of_subset hJ hFar₀] with t ht hf₀
    exact morrey_ordinary_tail_le_modified_and_far hs hσ.le hR ENNReal.toReal_nonneg hT₀
      x₀ hx₀.2 u t ht hf₀
  refine ⟨T, hT, hR, huJ, hfJ.trans_lt hf, hTail, ?_⟩
  let U := ∫ z in J ×ˢ (Ω ∩ B), |u z| / boundaryDistance Ω z.2 ^ s
  have hU : 0 ≤ U := integral_nonneg fun z => div_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hSum : Φ = U + L ^ (-s) * R ^ p * T₀ := by
    change U + (max R L) ^ (-s) * R ^ p * T₀ = _
    rw [max_eq_right hRL]
  have hMass : (∫ z in J ×ˢ B, |u z|) ≤ (2 : ℝ) ^ s * L ^ s * Φ := by
    have hm := ReplacementEstimates.frozen_parent_mass_le_depth_weighted_mass
      hs hΩ.1 hΩc (t₀ := t₀) (x₀ := x₀) (R := R / 8) (by positivity) u
    have he : 8 * (R / 8) = R := by ring
    simp only [he] at hm
    have he' := hm (ae_restrict_of_ae_restrict_of_subset
      (prod_mono hJ (sdiff_subset_sdiff_left (ball_subset_ball hRR₀))) hZero) hInt
    rw [show boundaryDistance Ω x₀ = L from rfl, max_eq_right hRL] at he'
    exact he'.trans (mul_le_mul_of_nonneg_left
      (show U ≤ Φ by rw [hSum]; exact le_add_of_nonneg_right (by positivity)) (by positivity))
  have hTail₁ : T₀ ≤ L ^ s * R ^ (-p) * Φ := by
    have h := mul_le_mul_of_nonneg_left
      (show L ^ (-s) * R ^ p * T₀ ≤ Φ by rw [hSum]; exact le_add_of_nonneg_left hU)
      (show 0 ≤ L ^ s * R ^ (-p) by positivity)
    refine le_trans ?_ h
    rw [show L ^ s * R ^ (-p) * (L ^ (-s) * R ^ p * T₀) =
        (L ^ s * L ^ (-s)) * (R ^ (-p) * R ^ p) * T₀ by ring,
      ← Real.rpow_add hL, ← Real.rpow_add hR, add_neg_cancel, neg_add_cancel,
      Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
  have hR₁ : R ≤ 1 := hRR₀.trans (hR₀fit.trans (by norm_num))
  have hRβ : R ^ (2 * s) ≤ R ^ β :=
    Real.rpow_le_rpow_of_exponent_ge hR hR₁ ((min_le_left _ _).trans (by linarith))
  have hFβ : R ^ (2 * s - k) ≤ R ^ β :=
    Real.rpow_le_rpow_of_exponent_ge hR hR₁ (min_le_right _ _)
  have hF₀ : 0 ≤ F := ENNReal.toReal_nonneg
  have hSβ : R ^ (2 * s) * S.toReal ≤ R ^ β * B₀ :=
    mul_le_mul hRβ (by dsimp only [B₀]; linarith only [hM, hF₀])
      ENNReal.toReal_nonneg (by positivity)
  have hForce : R ^ (2 * s - k) * (mixedLpNorm q r J B f).toReal ≤ R ^ β * B₀ :=
    mul_le_mul hFβ ((ENNReal.toReal_mono hf.ne hfJ).trans
      (by dsimp only [B₀]; linarith only [hM, ENNReal.toReal_nonneg (a := S)]))
      ENNReal.toReal_nonneg (by positivity)
  have hMass₁ : R ^ (-p) * (∫ z in J ×ˢ B, |u z|) ≤ (2 : ℝ) ^ s * (C₁ * R ^ β * B₀) := by
    refine (mul_le_mul_of_nonneg_left hMass (by positivity)).trans ?_
    rw [show R ^ (-p) * ((2 : ℝ) ^ s * L ^ s * Φ) =
        (2 : ℝ) ^ s * (L ^ s * R ^ (-p) * Φ) by ring]
    exact mul_le_mul_of_nonneg_left hMain (by positivity)
  refine (add_le_add (add_le_add hMass₁ (add_le_add
    (mul_le_mul_of_nonneg_left (hTail₁.trans hMain) (by positivity))
    (show (2 : ℝ) ^ p * R ^ (2 * s) * S.toReal ≤ (2 : ℝ) ^ p * (R ^ β * B₀) from
      (mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hSβ (by positivity))))) hForce).trans ?_
  calc
    _ = C₂ * R ^ β * B₀ := by dsimp only [C₂]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₀.le) (by positivity)) hB₀

/-- Interior data at the original structural radius. -/
theorem morrey_interior_depth_data_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 2) →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R₀
        let D := Ω ∩ ball x₀ R₀
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := (mixedLpNorm q r I D f).toReal
        let p := (d : ℝ) + 2 * s
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let β := min (s - ε) (2 * s - k)
        let R := min (boundaryDistance Ω x₀ / 2) R₀
        let J := backwardInterval s t₀ R
        let B := ball x₀ R
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R₀ \ Ω))] 0 →
        mixedLpNorm q r I D f < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∃ T : ℝ, 0 ≤ T ∧ 0 < R ∧ IsWeakSolution s K J B u f ∧
          mixedLpNorm q r J B f < ∞ ∧
          (∀ᵐ t ∂volume.restrict J, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) ∧
          R ^ (-p) * (∫ z in J ×ˢ B, |u z|) + T + R ^ (2 * s - k) * (mixedLpNorm q r J B f).toReal ≤
            C * R ^ β * (M + S.toReal + F) := by
  obtain ⟨C, R₀, hC, hR₀, hR₀fit, _, h⟩ :=
    morrey_interior_depth_and_excess_on_compact_patch_exists hd hs hs₁ hds hα hσ hσs hε hεs
      hlambda hLambda hq hr hgap hΩ hΩc 1 one_pos
  refine ⟨C, R₀, hC, hR₀, hR₀fit, ?_⟩
  intro K hK hKH t₀ x₀ ht₀ hx₀ u f M hM I D S F p k β R J B hu hZero hf hHeight hS
  exact (h K hK hKH t₀ x₀ ht₀ hx₀ u f M hM hu hZero hf hHeight hS).2

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
