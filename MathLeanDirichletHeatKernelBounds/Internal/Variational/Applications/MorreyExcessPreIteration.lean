/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreySmallCylinderMass
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.ModifiedTailTimeBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MorreyModifiedTailAnnuli

/-! The one-scale estimate for the weighted mass and modified tail used before Morrey iteration. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual depth-weighted mass and modified tail that enter the Morrey
iteration. The tail uses its essential time supremum on the same cylinder. -/
def morreyExcess {d : ℕ} (s σ : ℝ) (Ω : Set (Space d))
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (u : SpaceTime d → ℝ) : ℝ :=
  let I := backwardInterval s t₀ R
  (∫ z in I ×ˢ (Ω ∩ ball x₀ R), |u z| / boundaryDistance Ω z.2 ^ s) +
    (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ ((d : ℝ) + 2 * s) *
      (modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u).toReal

/-- Nonnegativity of the actual excess at every positive radius. -/
theorem morreyExcess_nonneg
    {d : ℕ} (s σ : ℝ) (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) (u : SpaceTime d → ℝ) :
    0 ≤ morreyExcess s σ Ω t₀ x₀ R u := by
  unfold morreyExcess
  apply add_nonneg
  · exact integral_nonneg fun z => div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  · positivity

/-- The original excess obeys the pre-iteration inequality on a fixed
physical compact patch. The homogeneous comparison and the annular masses
are obtained from the same frozen correction on the parent eighth-ball. -/
theorem morrey_excess_pre_iteration_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 ≤ σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (P : ℝ), 0 < P → P ≤ P₀ →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let J := backwardInterval s t₀ P
        let E := Ω ∩ ball x₀ P
        let S := tailTimeNorm ∞ J s 1 (0 : Space d) u
        let F := (mixedLpNorm q r J E f).toReal
        let p := (d : ℝ) + 2 * s
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        IsWeakSolution s K J E u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball x₀ P \ Ω))] 0 →
        mixedLpNorm q r J E f < ∞ →
        (∀ᵐ z ∂volume.restrict (J ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∀ m : ℕ,
          let ρ := ((128 : ℝ)⁻¹) ^ m * P
          morreyExcess s σ Ω t₀ x₀ ρ u ≤
            C * (((ρ / P) ^ (p - ε) + P ^ σ) * morreyExcess s σ Ω t₀ x₀ P u +
              P ^ ((d : ℝ) + 3 * s - k) * (M + S.toReal + F)) := by
  obtain ⟨C₀, R₀, hC₀, hR₀, hMass⟩ := frozen_morrey_small_cylinder_masses_exists
    hd hs hs₁ hds hα hσ (hσs.trans (by linarith)) hε hεs hlambda hLambda hq hr hgap hΩ hΩc
  let θ : ℝ := 128
  have hθ : 1 < θ := by norm_num [θ]
  have hθ₀ : 0 < θ := zero_lt_one.trans hθ
  obtain ⟨C₁, hC₁, hAnnuli⟩ := morrey_modified_tail_annuli_bound_exists
    (θ := θ) hd hs hσ hσs hε hθ hC₀
  let C := max 1 (2 * (C₀ + C₁))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, 8 * R₀, zero_lt_one.trans_le hC, by positivity, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ P hP hP₀ u f M hM J E S F p k hu hZero hNorm hLocal hS m ρ
  let Φ := morreyExcess s σ Ω t₀ x₀ P u
  let G := P ^ ((d : ℝ) + 3 * s - k) * (M + S.toReal + F)
  have hΦ : 0 ≤ Φ := morreyExcess_nonneg s σ Ω t₀ x₀ hP u
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hpε : 0 < p - ε := by
    dsimp only [p]
    linarith only [hs, hεs, show 0 ≤ (d : ℝ) from Nat.cast_nonneg d]
  have hρ : 0 < ρ := mul_pos (pow_pos (inv_pos.mpr hθ₀) _) hP
  have hρP : ρ ≤ P := mul_le_of_le_one_left hP.le
    (pow_le_one₀ (inv_nonneg.mpr hθ₀.le) (inv_le_one_of_one_le₀ hθ.le))
  let e := (ρ / P) ^ (p - ε)
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have he₁ : e ≤ 1 :=
    Real.rpow_le_one (div_nonneg hρ.le hP.le) ((div_le_one hP).2 hρP) hpε.le
  let g := P ^ σ * Φ + G
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hTarget : e * Φ + g = (e + P ^ σ) * Φ + G := by dsimp only [g]; ring
  by_cases hm : m = 0
  · have hEq : ρ = P := by simp only [ρ, hm, pow_zero, one_mul]
    rw [hEq]
    change Φ ≤ C * (((P / P) ^ (p - ε) + P ^ σ) * Φ + G)
    rw [div_self hP.ne', Real.one_rpow]
    exact (le_mul_of_one_le_left hΦ hC).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [Real.rpow_nonneg hP.le σ, hG, hΦ])
        (zero_le_one.trans hC))
  let R := P / 8
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRP : 8 * R = P := by dsimp only [R]; ring
  have hR₀' : R ≤ R₀ := by dsimp only [R]; linarith only [hP₀]
  have hcut : R / 16 = P / θ := by dsimp only [R, θ]; ring
  have hpow : θ ^ m * ρ = P := by
    change θ ^ m * ((θ⁻¹) ^ m * P) = P
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hθ₀.ne', one_pow, one_mul]
  let b (j : ℕ) := θ ^ j * ρ
  have hb (j : ℕ) : 0 < b j := mul_pos (pow_pos hθ₀ _) hρ
  have hbρ (j : ℕ) : ρ ≤ b j := le_mul_of_one_le_left hρ.le (one_le_pow₀ hθ.le)
  have hbFit (j : ℕ) (hj : j < m) : b j ≤ R / 16 := by
    rw [hcut, le_div_iff₀ hθ₀]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hθ.le (Nat.succ_le_of_lt hj)) hρ.le
    rw [hpow, pow_succ] at h
    simpa only [b, mul_assoc, mul_comm θ ρ] using h
  have hρFits : ρ ≤ R / 16 := by
    have hh := hbFit 0 (Nat.pos_of_ne_zero hm)
    simpa only [b, pow_zero, one_mul] using hh
  have hρR : ρ ≤ R := hρFits.trans (by linarith)
  let T₀ := modifiedTailTimeNorm ∞ J s σ (ball 0 1) (P / θ) x₀ u
  let T := T₀.toReal
  have huM : AEStronglyMeasurable u (volume.restrict (J ×ˢ univ)) := hu.2.2.2.1
  have hTfin : T₀ < ∞ := by
    exact (modifiedTailTimeNorm_top_le_of_local_height hd (hσs.trans (by linarith))
      (div_pos hP hθ₀) hM J (ball 0 1) measurableSet_ball x₀ u huM hLocal).trans_lt
      ENNReal.ofReal_lt_top
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hTail : ∀ᵐ t ∂volume.restrict J,
      modifiedTail s σ (ball 0 1) (P / θ) x₀ u t ≤ ENNReal.ofReal T := by
    apply (modifiedTailTimeNorm_top_le_iff_ae s σ (P / θ) J (ball 0 1) x₀ u huM _).1
    rw [show ENNReal.ofReal T = T₀ from ENNReal.ofReal_toReal hTfin.ne]
  have hRaw := hMass K hK hHolder t₀ x₀ ht₀ hx₀ R hR hR₀'
  rw [hRP, hcut] at hRaw
  have hΦeq : (∫ z in J ×ˢ E, |u z| / boundaryDistance Ω z.2 ^ s) +
      P ^ p * (max P (boundaryDistance Ω x₀)) ^ (-s) * T = Φ := by
    dsimp only [Φ, morreyExcess, θ, T, T₀, J, E, p]
    ring
  have hLocalMass := hRaw u f M T hM hT hu hZero hNorm hLocal hS hTail
  dsimp only at hLocalMass
  rw [hΦeq] at hLocalMass
  obtain ⟨hWeighted, _⟩ := hLocalMass ρ hρ (hcut ▸ hρFits)
  let I := backwardInterval s t₀ ρ
  have hInterval (a : ℝ) (ha : ρ ≤ a) : I ⊆ backwardInterval s t₀ a := by
    apply backwardInterval_subset _ le_rfl
    exact sub_le_sub_left (Real.rpow_le_rpow hρ.le ha (by positivity)) _
  have hAll : ∀ᵐ t ∂volume.restrict I, ∀ j : ℕ, j < m →
      (∫⁻ x in ball x₀ (b j), ENNReal.ofReal |u (t, x)|) ≤
        ENNReal.ofReal (C₀ * ((max (b j) (boundaryDistance Ω x₀)) ^ s *
          (b j) ^ (-2 * s) * (b j / P) ^ (p - ε) * (Φ + G) +
          (max R (boundaryDistance Ω x₀)) ^ s * R ^ (-2 * s) * g)) := by
    apply ae_all_iff.2
    intro j
    by_cases hj : j < m
    · have he' := (hLocalMass (b j) (hb j) (hcut ▸ hbFit j hj)).2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hInterval (b j) (hbρ j)) he'] with t
        ht _
      change (∫⁻ x in ball x₀ (b j), ENNReal.ofReal |u (t, x)|) ≤
        ENNReal.ofReal (C₀ * ((max (b j) (boundaryDistance Ω x₀)) ^ s * (b j) ^ (-2 * s) *
          ((b j / P) ^ (p - ε) * (Φ + G)) +
          (max R (boundaryDistance Ω x₀)) ^ s * R ^ (-2 * s) * g)) at ht
      rwa [← mul_assoc ((max (b j) (boundaryDistance Ω x₀)) ^ s * (b j) ^ (-2 * s))] at ht
    · exact Eventually.of_forall fun _ h => (hj h).elim
  let L := (max ρ (boundaryDistance Ω x₀)) ^ (-s) * ρ ^ p
  let L₀ := (max P (boundaryDistance Ω x₀)) ^ (-s) * P ^ p
  let A := C₁ * (e * (Φ + G + L₀ * T) + g)
  have hA : 0 ≤ A := by dsimp only [A, L₀]; positivity
  have hL : 0 < L := by
    dsimp only [L]
    exact mul_pos (Real.rpow_pos_of_pos (hρ.trans_le (le_max_left _ _)) _) (Real.rpow_pos_of_pos
      hρ _)
  have hModTail : ∀ᵐ t ∂volume.restrict I,
      ENNReal.ofReal L * modifiedTail s σ (ball 0 1) (ρ / θ) x₀ u t ≤ ENNReal.ofReal A := by
    filter_upwards [hAll, ae_restrict_of_ae_restrict_of_subset (hInterval P hρP) hTail]
      with t ht htail
    exact hAnnuli P R ρ (boundaryDistance Ω x₀) (Φ + G) g T hP hR hρ hρR hρP
      (boundaryDistance_nonneg _ _) (add_nonneg hΦ hG) hg hT m hpow (ball 0 1)
      measurableSet_ball x₀ u t htail ht
  have huMI := huM.mono_measure (Measure.restrict_mono_set _ (prod_mono_left (hInterval P hρP)))
  obtain ⟨_, hTailBound⟩ := modifiedTailTimeNorm_top_mul_le_of_ae
    s σ (ρ / θ) I (ball 0 1) x₀ u huMI hA hL hModTail
  have hMassBound : (∫ z in I ×ˢ (Ω ∩ ball x₀ ρ), |u z| / boundaryDistance Ω z.2 ^ s) ≤
      C₀ * (e * (Φ + G) + g) := hWeighted
  have hΦpart : L₀ * T ≤ Φ := by
    have hx : 0 ≤ ∫ z in J ×ˢ E, |u z| / boundaryDistance Ω z.2 ^ s :=
      integral_nonneg fun z => div_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
    exact le_add_of_nonneg_left hx
  have h1 : e * (Φ + G) + g ≤ 2 * (e * Φ + g) := by
    have hx := mul_le_of_le_one_left hG he₁
    have hy : G ≤ g := le_add_of_nonneg_left (by positivity)
    nlinarith only [hx, hy, mul_nonneg he hΦ]
  have h2 : e * (Φ + G + L₀ * T) + g ≤ 2 * (e * Φ + g) := by
    have hx := mul_le_of_le_one_left hG he₁
    have hy : G ≤ g := le_add_of_nonneg_left (by positivity)
    have hz := mul_le_mul_of_nonneg_left hΦpart he
    nlinarith only [hx, hy, hz]
  change (∫ z in I ×ˢ (Ω ∩ ball x₀ ρ), |u z| / boundaryDistance Ω z.2 ^ s) +
    L * (modifiedTailTimeNorm ∞ I s σ (ball 0 1) (ρ / θ) x₀ u).toReal ≤ _
  refine (add_le_add hMassBound hTailBound).trans ?_
  rw [← hTarget]
  calc
    _ ≤ C₀ * (2 * (e * Φ + g)) + C₁ * (2 * (e * Φ + g)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hC₀.le) (mul_le_mul_of_nonneg_left h2 hC₁.le)
    _ = (2 * (C₀ + C₁)) * (e * Φ + g) := by ring
    _ ≤ C * (e * Φ + g) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
