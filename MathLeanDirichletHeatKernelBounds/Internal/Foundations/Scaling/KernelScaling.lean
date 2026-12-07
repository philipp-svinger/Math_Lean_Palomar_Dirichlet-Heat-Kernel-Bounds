/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables

/-! Forward rescaling and restricted local time reversal of elliptic kernels. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric

variable {d : ℕ}

/-- Parabolic pullback of a kernel, with its fractional homogeneity factor. -/
def rescaleKernel (K : Kernel d) (s t₀ : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) : Kernel d :=
  fun t x y => ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
    K (timeAffine t₀ R s hR t)
      (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y)

private theorem rescale_weight (s c : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (x y : Space d) (hxy : x ≠ y) :
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
      ENNReal.ofReal (c / ‖spatialAffine x₀ R hR O x -
        spatialAffine x₀ R hR O y‖ ^ ((d : ℝ) + 2 * s)) =
      ENNReal.ofReal (c / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
  have hp : 0 ≤ R ^ ((d : ℝ) + 2 * s) :=
    (Real.rpow_pos_of_pos hR _).le
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hden : ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≠ 0 :=
    (Real.rpow_pos_of_pos hn _).ne'
  have hpow : R ^ ((d : ℝ) + 2 * s) ≠ 0 :=
    (Real.rpow_pos_of_pos hR _).ne'
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  have hd : ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ =
      R * ‖x - y‖ := by
    simpa only [dist_eq_norm] using spatialAffine_dist x₀ R hR O x y
  rw [hd, Real.mul_rpow hR.le hn.le]
  field_simp

theorem IsEllipticKernel.rescale {d : ℕ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsEllipticKernel s «λ» Λ (rescaleKernel K s t₀ x₀ R hR O) := by
  rcases hK with ⟨hm, hs, hb⟩
  refine ⟨?_, ?_, ?_⟩
  · have hT : Measurable (fun z : ℝ × Space d × Space d =>
        timeAffine t₀ R s hR z.1) :=
      (timeAffine t₀ R s hR).continuous.measurable.comp measurable_fst
    have hX : Measurable (fun z : ℝ × Space d × Space d =>
        spatialAffine x₀ R hR O z.2.1) :=
      (spatialAffine x₀ R hR O).continuous.measurable.comp
        (measurable_fst.comp measurable_snd)
    have hY : Measurable (fun z : ℝ × Space d × Space d =>
        spatialAffine x₀ R hR O z.2.2) :=
      (spatialAffine x₀ R hR O).continuous.measurable.comp
        (measurable_snd.comp measurable_snd)
    exact measurable_const.mul (hm.comp (hT.prodMk (hX.prodMk hY)))
  · intro t x y
    exact congrArg (ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * ·)
      (hs (timeAffine t₀ R s hR t)
        (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y))
  · intro t x y hxy
    have hSxy : spatialAffine x₀ R hR O x ≠ spatialAffine x₀ R hR O y :=
      (spatialAffine x₀ R hR O).injective.ne hxy
    obtain ⟨hl, hu⟩ := hb (timeAffine t₀ R s hR t)
      (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y) hSxy
    constructor
    · rw [← rescale_weight s «λ» x₀ R hR O x y hxy]
      change _ ≤ ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * _
      exact mul_le_mul le_rfl hl bot_le bot_le
    · rw [← rescale_weight s Λ x₀ R hR O x y hxy]
      change ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * _ ≤ _
      exact mul_le_mul le_rfl hu bot_le bot_le

/-- The local simultaneous-shift modulus gains the expected factor `R ^ σ`. -/
theorem rescaleKernel_holder_shift {d : ℕ} {K : Kernel d}
    {A : Set (SpaceTime d)}
    (hH : IsHolderKernelOn s σ Λ A K)
    (hs : 0 < s) (hR : 0 < R) (hR1 : R ≤ 1)
    (t₀ : ℝ) (x₀ : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (t : ℝ) (x y : Space d)
    (hx : (timeAffine t₀ R s hR t, spatialAffine x₀ R hR O x) ∈ A)
    (hy : (timeAffine t₀ R s hR t, spatialAffine x₀ R hR O y) ∈ A)
    (hxy : x ≠ y) (τ : ℝ) (hτ : τ ∈ Ioc (-1 : ℝ) 0)
    (h : Space d) (hh : h ∈ ball (0 : Space d) 1) :
    |(rescaleKernel K s t₀ x₀ R hR O (t + τ) (x + h) (y + h)).toReal -
      (rescaleKernel K s t₀ x₀ R hR O t x y).toReal| ≤
      (Λ * R ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  let m : ℝ := (d : ℝ) + 2 * s
  let e : ℝ := 2 * s
  have he : 0 < e := by dsimp [e]; positivity
  have hp : 0 < R ^ m := Real.rpow_pos_of_pos hR _
  have hep : 0 < R ^ e := Real.rpow_pos_of_pos hR _
  have he1 : R ^ e ≤ 1 := by
    simpa [e] using Real.rpow_le_one hR.le hR1 he.le
  have hτ' : R ^ e * τ ∈ Ioc (-1 : ℝ) 0 := by
    rcases hτ with ⟨hlo, hhi⟩
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr he1) (neg_nonneg.mpr hhi)]
    · exact mul_nonpos_of_nonneg_of_nonpos hep.le hhi
  have hh' : R • O h ∈ ball (0 : Space d) 1 := by
    have hhn : ‖h‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hh
    simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, O.norm_map]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR1) (norm_nonneg h)]
  have hSxy : spatialAffine x₀ R hR O x ≠ spatialAffine x₀ R hR O y :=
    (spatialAffine x₀ R hR O).injective.ne hxy
  have hK := hH (timeAffine t₀ R s hR t)
    (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y)
    hx hy hSxy (R ^ e * τ) hτ' (R • O h) hh'
  have ht : timeAffine t₀ R s hR (t + τ) =
      timeAffine t₀ R s hR t + R ^ e * τ := by
    simp only [timeAffine_apply, e]; ring
  have hS (z : Space d) : spatialAffine x₀ R hR O (z + h) =
      spatialAffine x₀ R hR O z + R • O h := by
    simp only [spatialAffine_apply, map_add, smul_add]; abel
  have hnorm : ‖R • O h‖ = R * ‖h‖ := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have habs : |R ^ e * τ| = R ^ e * |τ| := by
    rw [abs_mul, abs_of_pos hep]
  have hpτ : |R ^ e * τ| ^ (σ / e) = R ^ σ * |τ| ^ (σ / e) := by
    rw [habs, Real.mul_rpow hep.le (abs_nonneg τ), ← Real.rpow_mul hR.le]
    congr 1
    dsimp [e]
    field_simp
  have hph : ‖R • O h‖ ^ σ = R ^ σ * ‖h‖ ^ σ := by
    rw [hnorm, Real.mul_rpow hR.le (norm_nonneg h)]
  have hd : ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ =
      R * ‖x - y‖ := by
    simpa only [dist_eq_norm] using spatialAffine_dist x₀ R hR O x y
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hden : ‖x - y‖ ^ m ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  have hfactor : R ^ m *
      (Λ * (‖R • O h‖ ^ σ + |R ^ e * τ| ^ (σ / e)) /
        ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ ^ m) =
      (Λ * R ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / e)) / ‖x - y‖ ^ m := by
    rw [hph, hpτ, hd, Real.mul_rpow hR.le hn.le]
    field_simp
  have hscaled := mul_le_mul_of_nonneg_left hK hp.le
  calc
    _ = R ^ m *
        |(K (timeAffine t₀ R s hR t + R ^ e * τ)
            (spatialAffine x₀ R hR O x + R • O h)
            (spatialAffine x₀ R hR O y + R • O h)).toReal -
          (K (timeAffine t₀ R s hR t)
            (spatialAffine x₀ R hR O x)
            (spatialAffine x₀ R hR O y)).toReal| := by
          simp [rescaleKernel, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hp.le, ht, hS, ← mul_sub, abs_mul, abs_of_pos hp, m]
    _ ≤ R ^ m *
        (Λ * (‖R • O h‖ ^ σ + |R ^ e * τ| ^ (σ / e)) /
          ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ ^ m) := by
          simpa only [e, m] using hscaled
    _ = _ := by simpa only [e, m] using hfactor

/-- The public coefficient survives forward rescaling when `R ≤ 1`. -/
theorem IsHolderKernelOn.rescale {d : ℕ} {K : Kernel d}
    {A : Set (SpaceTime d)}
    (hH : IsHolderKernelOn s σ Λ A K)
    (hs : 0 < s) (hσ : 0 < σ) (hΛ : 0 ≤ Λ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsHolderKernelOn s σ Λ
      (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)
      (rescaleKernel K s t₀ x₀ R hR O) := by
  intro t x y hx hy hxy τ hτ h hh
  have hx' : (timeAffine t₀ R s hR t, spatialAffine x₀ R hR O x) ∈ A := hx
  have hy' : (timeAffine t₀ R s hR t, spatialAffine x₀ R hR O y) ∈ A := hy
  have hbound := rescaleKernel_holder_shift hH hs hR hR1 t₀ x₀ O
    t x y hx' hy' hxy τ hτ h hh
  have hpow : R ^ σ ≤ 1 := Real.rpow_le_one hR.le hR1 hσ.le
  have hA : 0 ≤ ‖h‖ ^ σ + |τ| ^ (σ / (2 * s)) := by positivity
  have hden : 0 ≤ ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ ≤ (Λ * R ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) /
      ‖x - y‖ ^ ((d : ℝ) + 2 * s) := hbound
    _ ≤ Λ * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) /
      ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
        apply div_le_div_of_nonneg_right _ hden
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hΛ hpow) hA


/-- Reverse the time variable on an interval with endpoints `a` and `b`. -/
def reverseKernel (a b : ℝ) (K : Kernel d) : Kernel d :=
  fun t x y => K (a + b - t) x y

theorem IsEllipticKernel.reverse {d : ℕ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (a b : ℝ) : IsEllipticKernel s «λ» Λ (reverseKernel a b K) := by
  rcases hK with ⟨hm, hs, hb⟩
  refine ⟨?_, ?_, ?_⟩
  · have ht : Measurable (fun z : ℝ × Space d × Space d => a + b - z.1) :=
      measurable_const.sub measurable_fst
    exact hm.comp (ht.prodMk measurable_snd)
  · intro t x y
    exact hs (a + b - t) x y
  · intro t x y hxy
    exact hb (a + b - t) x y hxy

/-- Reversal uses the later original time as its base for a past-directed shift. -/
theorem reverseKernel_holder_restricted
    (hH : IsHolderKernelOn s σ Λ A K)
    (a b t τ : ℝ) (x y h : Space d)
    (hx : (a + b - (t + τ), x + h) ∈ A)
    (hy : (a + b - (t + τ), y + h) ∈ A)
    (hxy : x ≠ y) (hτ : τ ∈ Ioc (-1 : ℝ) 0)
    (hh : h ∈ ball (0 : Space d) 1) :
    |(reverseKernel a b K (t + τ) (x + h) (y + h)).toReal -
      (reverseKernel a b K t x y).toReal| ≤
      Λ * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  have hh' : -h ∈ ball (0 : Space d) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using hh
  have hxy' : x + h ≠ y + h := by
    intro he
    exact hxy (add_right_cancel he)
  have he := hH (a + b - (t + τ)) (x + h) (y + h) hx hy hxy'
    τ hτ (-h) hh'
  have ht : a + b - (t + τ) + τ = a + b - t := by ring
  have hx' : x + h + -h = x := by abel
  have hy' : y + h + -h = y := by abel
  have hdiff : x + h - (y + h) = x - y := by abel
  rw [ht, hx', hy', hdiff, norm_neg, abs_sub_comm] at he
  exact he

/-- A smaller spatial ball supplies both shifted base points required by reversal. -/
theorem reverseKernel_holder_buffered {d : ℕ} {K : Kernel d}
    {c : Space d}
    (hH : IsHolderKernelOn s σ Λ
      (Ioo a b ×ˢ ball c B) K)
    (t τ : ℝ) (x y h : Space d) (r : ℝ)
    (ht : a + b - (t + τ) ∈ Ioo a b)
    (hx : x ∈ ball c r) (hy : y ∈ ball c r)
    (hbuffer : r + ‖h‖ < B)
    (hxy : x ≠ y) (hτ : τ ∈ Ioc (-1 : ℝ) 0)
    (hh : h ∈ ball (0 : Space d) 1) :
    |(reverseKernel a b K (t + τ) (x + h) (y + h)).toReal -
      (reverseKernel a b K t x y).toReal| ≤
      Λ * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  have hshift (z : Space d) (hz : z ∈ ball c r) : z + h ∈ ball c B := by
    have htri : dist (z + h) c ≤ dist (z + h) z + dist z c :=
      dist_triangle _ _ _
    have hstep : dist (z + h) z = ‖h‖ := by
      rw [dist_eq_norm]
      simp
    rw [hstep] at htri
    exact mem_ball.mpr (lt_of_le_of_lt htri (by
      have := mem_ball.mp hz
      linarith))
  exact reverseKernel_holder_restricted hH a b t τ x y h
    ⟨ht, hshift x hx⟩ ⟨ht, hshift y hy⟩ hxy hτ hh

end MathLeanDirichletHeatKernelBounds.Internal
