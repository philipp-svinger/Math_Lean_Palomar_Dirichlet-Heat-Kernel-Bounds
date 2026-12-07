/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessPreIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MorreyModifiedTailAnnuli
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.ModifiedTailTimeBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExcessIteration

/-! The Morrey recurrence with the improved Hopf freezing error. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational.Applications
open scoped ENNReal

/-- A modified-tail annulus decomposition gives a Morrey step at geometric radii. The correction
contributes the same error bound to the weighted mass and the modified tail. -/
theorem hopf_morrey_step_of_local_masses_exists
    {d : ℕ} (hd : 0 < d) {s σ δ C₀ : ℝ} (hs : 0 < s)
    (hσ : 0 ≤ σ) (hσs : σ < s) (hδ : 0 < δ) (hδs : δ < s) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) {P G : ℝ}, 0 < P → 0 ≤ G →
      ∀ u : SpaceTime d → ℝ,
        let I (r : ℝ) := backwardInterval s t₀ r
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        let p := (d : ℝ) + 2 * s
        let D := boundaryDistance Ω x₀
        let Φ (r : ℝ) := morreyExcess s σ Ω t₀ x₀ r u
        let T (r : ℝ) := modifiedTailTimeNorm ∞ (I r) s σ (ball 0 1) (r / 128) x₀ u
        AEStronglyMeasurable u (volume.restrict (I P ×ˢ univ)) →
        T P < ∞ →
        (∀ r : ℝ, 0 < r → r ≤ P / 128 →
          let e := (r / P) ^ (p - δ) * (Φ P + G)
          (∫ z in Q r, |u z| / boundaryDistance Ω z.2 ^ s) ≤ C₀ * (e + G) ∧
          ∀ᵐ t ∂volume.restrict (I r),
            (∫⁻ x in ball x₀ r, ENNReal.ofReal |u (t, x)|) ≤ ENNReal.ofReal
              (C₀ * ((max r D) ^ s * r ^ (-2 * s) * e +
                (max (P / 8) D) ^ s * (P / 8) ^ (-2 * s) * G))) →
        ∀ m : ℕ,
          let ρ := ((128 : ℝ)⁻¹) ^ m * P
          T ρ < ∞ ∧ Φ ρ ≤ C * ((ρ / P) ^ (p - δ) * Φ P + G) := by
  let θ : ℝ := 128
  have hθ : 1 < θ := by norm_num [θ]
  have hθ₀ : 0 < θ := zero_lt_one.trans hθ
  obtain ⟨C₁, hC₁, hAnnuli⟩ := morrey_modified_tail_annuli_bound_exists
    (θ := θ) hd hs hσ hσs hδ hθ hC₀
  let C := max 1 (2 * (C₀ + C₁))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro Ω t₀ x₀ P G hP hG u I Q p D Φ T hu hT hMass m ρ
  have hΦ : 0 ≤ Φ P := morreyExcess_nonneg s σ Ω t₀ x₀ hP u
  by_cases hm : m = 0
  · have hEq : ρ = P := by simp only [ρ, hm, pow_zero, one_mul]
    rw [hEq, div_self hP.ne', Real.one_rpow, one_mul]
    exact ⟨hT, (le_mul_of_one_le_left hΦ hC).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG) (by positivity))⟩
  let R := P / 8
  let b (j : ℕ) := θ ^ j * ρ
  have hR : 0 < R := by dsimp only [R]; positivity
  have hρ : 0 < ρ := mul_pos (pow_pos (inv_pos.mpr hθ₀) _) hP
  have hρP : ρ ≤ P := mul_le_of_le_one_left hP.le
    (pow_le_one₀ (inv_nonneg.mpr hθ₀.le) (inv_le_one_of_one_le₀ hθ.le))
  have hPow : θ ^ m * ρ = P := by
    change θ ^ m * ((θ⁻¹) ^ m * P) = P
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hθ₀.ne', one_pow, one_mul]
  have hb (j : ℕ) : 0 < b j := mul_pos (pow_pos hθ₀ _) hρ
  have hbρ (j : ℕ) : ρ ≤ b j := le_mul_of_one_le_left hρ.le (one_le_pow₀ hθ.le)
  have hbFit (j : ℕ) (hj : j < m) : b j ≤ P / θ := by
    rw [le_div_iff₀ hθ₀]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hθ.le (Nat.succ_le_of_lt hj)) hρ.le
    rw [hPow, pow_succ] at h
    simpa only [b, mul_assoc, mul_comm θ ρ] using h
  have hρFit : ρ ≤ P / 128 := by
    simpa only [b, pow_zero, one_mul, θ] using hbFit 0 (Nat.pos_of_ne_zero hm)
  have hρR : ρ ≤ R := hρFit.trans (by dsimp only [R]; linarith only [hP])
  have hI (a : ℝ) (ha : ρ ≤ a) : I ρ ⊆ I a :=
    backwardInterval_subset (sub_le_sub_left (Real.rpow_le_rpow hρ.le ha (by positivity)) _) le_rfl
  have hAll : ∀ᵐ t ∂volume.restrict (I ρ), ∀ j : ℕ, j < m →
      (∫⁻ x in ball x₀ (b j), ENNReal.ofReal |u (t, x)|) ≤ ENNReal.ofReal
        (C₀ * ((max (b j) D) ^ s * (b j) ^ (-2 * s) *
          ((b j) / P) ^ (p - δ) * (Φ P + G) + (max R D) ^ s * R ^ (-2 * s) * G)) := by
    apply ae_all_iff.2
    intro j
    by_cases hj : j < m
    · have h := (hMass (b j) (hb j) (hbFit j hj)).2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hI (b j) (hbρ j)) h] with t ht _
      simpa only [mul_assoc] using ht
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hTail : ∀ᵐ t ∂volume.restrict (I P),
      modifiedTail s σ (ball 0 1) (P / θ) x₀ u t ≤ ENNReal.ofReal (T P).toReal := by
    apply (modifiedTailTimeNorm_top_le_iff_ae s σ (P / θ) (I P) (ball 0 1) x₀ u hu _).1
    exact (ENNReal.ofReal_toReal hT.ne).ge
  let e := (ρ / P) ^ (p - δ)
  let L := (max ρ D) ^ (-s) * ρ ^ p
  let L₀ := (max P D) ^ (-s) * P ^ p
  let A := C₁ * (e * (Φ P + G + L₀ * (T P).toReal) + G)
  have hL : 0 < L :=
    mul_pos (Real.rpow_pos_of_pos (hρ.trans_le (le_max_left _ _)) _) (Real.rpow_pos_of_pos hρ _)
  have hA : 0 ≤ A := by dsimp only [A, L₀, e]; positivity
  have hMod : ∀ᵐ t ∂volume.restrict (I ρ), ENNReal.ofReal L *
      modifiedTail s σ (ball 0 1) (ρ / θ) x₀ u t ≤ ENNReal.ofReal A := by
    filter_upwards [hAll, ae_restrict_of_ae_restrict_of_subset (hI P hρP) hTail] with t ht hTt
    exact hAnnuli P R ρ D (Φ P + G) G (T P).toReal hP hR hρ hρR hρP
      (boundaryDistance_nonneg _ _) (add_nonneg hΦ hG) hG ENNReal.toReal_nonneg
      m hPow (ball 0 1) measurableSet_ball x₀ u t hTt ht
  have hu' := hu.mono_measure (Measure.restrict_mono_set _ (prod_mono_left (hI P hρP)))
  obtain ⟨hFin, hTailBound⟩ := modifiedTailTimeNorm_top_mul_le_of_ae
    s σ (ρ / θ) (I ρ) (ball 0 1) x₀ u hu' hA hL hMod
  have he : 0 ≤ e := Real.rpow_nonneg (div_nonneg hρ.le hP.le) _
  have he₁ : e ≤ 1 := Real.rpow_le_one (div_nonneg hρ.le hP.le) ((div_le_one hP).2 hρP)
    (by dsimp only [p]; linarith only [hs, hδs, show 0 ≤ (d : ℝ) from Nat.cast_nonneg d])
  have hExtra : L₀ * (T P).toReal ≤ Φ P := by
    unfold Φ morreyExcess
    exact le_add_of_nonneg_left (integral_nonneg fun z => div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _))
  have hTerm₀ : e * (Φ P + G) + G ≤ 2 * (e * Φ P + G) := by
    nlinarith only [mul_le_of_le_one_left hG he₁, mul_nonneg he hΦ]
  have hTerm₁ : e * (Φ P + G + L₀ * (T P).toReal) + G ≤ 2 * (e * Φ P + G) := by
    nlinarith only [mul_le_of_le_one_left hG he₁, mul_le_mul_of_nonneg_left hExtra he]
  refine ⟨hFin, ?_⟩
  change (∫ z in Q ρ, |u z| / boundaryDistance Ω z.2 ^ s) + L * (T ρ).toReal ≤
    C * (e * Φ P + G)
  calc
    _ ≤ C₀ * (e * (Φ P + G) + G) + A :=
      add_le_add (hMass ρ hρ hρFit).1 hTailBound
    _ ≤ C₀ * (2 * (e * Φ P + G)) + C₁ * (2 * (e * Φ P + G)) :=
      add_le_add (mul_le_mul_of_nonneg_left hTerm₀ hC₀.le)
        (mul_le_mul_of_nonneg_left hTerm₁ hC₁.le)
    _ = (2 * (C₀ + C₁)) * (e * Φ P + G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Apply the geometric iteration at the original parent radius. The
forcing and initial value carry the same power of the parent scale, so
the result keeps that power in both Morrey and Campanato applications. -/
theorem hopf_geometric_excess_decay_of_power_error_exists
    {a β γ κ A : ℝ} (hβ : 0 < β) (hβα : β < a) (hβγ : β ≤ γ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε B : ℝ), 0 < ε → 0 ≤ B →
      ∀ Φ : ℝ → ℝ, (∀ R, 0 < R → 0 ≤ Φ R) →
        Φ ε ≤ B * ε ^ (γ + κ) →
        (∀ R, 0 < R → R ≤ ε → ∀ m : ℕ,
          let t := ((128 : ℝ)⁻¹) ^ m
          Φ (t * R) ≤ A * (t ^ a * Φ R + ε ^ κ * R ^ γ)) →
        ∀ m : ℕ,
          let ρ := ((128 : ℝ)⁻¹) ^ m * ε
          Φ ρ ≤ C * (B + A) * ε ^ (γ + κ - β) * ρ ^ β := by
  let θ := (128 : ℝ)⁻¹
  obtain ⟨η, C, hη, hC, hIter⟩ :=
    geometricScaleIteration A a β 128 hA hβ hβα (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro ε B hε hB Φ hΦ hInit hStep m ρ
  let F := A * ε ^ (γ + κ - β)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hRec (R : ℝ) (hR : 0 < R) (hRε : R ≤ ε) (m : ℕ) :
      Φ (θ ^ m * R) ≤ A * (θ ^ ((m : ℝ) * a) + 0) * Φ R + F * R ^ β := by
    have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
    have hPow : (θ ^ m) ^ a = θ ^ ((m : ℝ) * a) := by
      rw [← Real.rpow_natCast θ m, ← Real.rpow_mul hθ]
    have hForce : ε ^ κ * R ^ γ ≤ ε ^ (γ + κ - β) * R ^ β := calc
      _ = ε ^ κ * (R ^ (γ - β) * R ^ β) := by
        rw [← Real.rpow_add hR, sub_add_cancel]
      _ ≤ ε ^ κ * (ε ^ (γ - β) * R ^ β) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hRε (sub_nonneg.mpr hβγ))
            (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hε.le _)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_add hε]
        congr 2
        ring
    calc
      _ ≤ A * ((θ ^ m) ^ a * Φ R + ε ^ κ * R ^ γ) := hStep R hR hRε m
      _ ≤ A * (θ ^ ((m : ℝ) * a) * Φ R + ε ^ (γ + κ - β) * R ^ β) := by
        rw [hPow]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hForce) hA.le
      _ = _ := by dsimp only [F]; ring
  have hBound := hIter F ε Φ 0 hF hε le_rfl hη.le hΦ hRec ε hε le_rfl m
  have hInitial : Φ ε / ε ^ β ≤ B * ε ^ (γ + κ - β) := by
    refine (div_le_div_of_nonneg_right hInit (Real.rpow_nonneg hε.le _)).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hε]
  refine hBound.trans ?_
  calc
    _ ≤ C * (B * ε ^ (γ + κ - β) + F) * ρ ^ β :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hInitial le_rfl) hC.le)
        (Real.rpow_nonneg (mul_nonneg (pow_nonneg (by positivity) _) hε.le) _)
    _ = _ := by dsimp only [F]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
