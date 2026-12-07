/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenReplacementEstimate
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceSectionSup
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1ScalarBudget
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds

/-! Caloric replacement with a linear L¹ data bound and a finite far tail outside the unit ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

/-- The square of the actual supremum of section norms is the supremum of
their squares, including for an empty time set. -/
private theorem frozen_section_sup_sq (I : Set ℝ) (N : ℝ → ℝ≥0∞) :
    (⨆ t : ℝ, ⨆ (_ : t ∈ I), N t) ^ (2 : ℕ) =
      ⨆ t : ℝ, ⨆ (_ : t ∈ I), N t ^ (2 : ℕ) := by
  let M := ⨆ t : ℝ, ⨆ (_ : t ∈ I), N t ^ (2 : ℕ)
  apply le_antisymm
  · have hinv : (⨆ t : ℝ, ⨆ (_ : t ∈ I), N t) ≤ M ^ ((2 : ℝ)⁻¹) := by
      apply iSup_le
      intro t
      apply iSup_le
      intro ht
      apply (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).2
      rw [ENNReal.rpow_two]
      exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    rw [← ENNReal.rpow_two]
    exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).1 hinv
  · apply iSup_le
    intro t
    apply iSup_le
    intro ht
    have h : N t ≤ ⨆ t : ℝ, ⨆ (_ : t ∈ I), N t :=
      le_iSup_of_le t (le_iSup (fun _ : t ∈ I => N t) ht)
    exact pow_le_pow_left' h 2

/-- The actual frozen correction satisfies the linear estimate from
(Q_{8R}) and the original mixed source and far tail. Its time supremum
uses all of the correction's actual sections. -/
theorem frozen_replacement_l1_budget_exists
    {d : ℕ} (hd : 0 < d) {s σ lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 ≤ σ) (hσs : σ < 2 * s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 →
        x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ 1 / 16 →
      ∀ (u f : SpaceTime d → ℝ) (M T : ℝ), 0 ≤ M → 0 ≤ T →
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let I₈ := backwardInterval s t₀ (8 * R)
      let B₈ := ball x₀ (8 * R)
      let D₈ := Ω ∩ B₈
      let D := Ω ∩ ball x₀ R
      let S := tailTimeNorm ∞ I₈ s 1 (0 : Space d) u
      let F := (mixedLpNorm q r I₈ D₈ f).toReal
      let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
      IsWeakSolution s K I₈ D₈ u f →
      u =ᵐ[volume.restrict (I₈ ×ˢ (B₈ \ Ω))] 0 →
      mixedLpNorm q r I₈ D₈ f < ∞ →
      (∀ᵐ z ∂volume.restrict (I₈ ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
      S < ∞ →
      (∀ᵐ t ∂volume.restrict I₈, modifiedTail s σ (ball 0 1) (4 * R) x₀ u t ≤ ENNReal.ofReal T) →
      ∃ w : SpaceTime d → ℝ,
        let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc a t₀),
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))
        let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
        IsWeakSolution s (frozenKernel K t₀ x₀) I D (fun z => u z - w z) 0 ∧
        (∀ t x, x ∉ D → w (t, x) = 0) ∧
        (∀ A : Set (Space d), A ⊆ D → Tendsto
          (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2 (volume.restrict A))
          (𝓝[>] a) (𝓝 0)) ∧
        AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧ N < ∞ ∧ E < ∞ ∧
        N.toReal + E.toReal ^ (1 / 2 : ℝ) ≤
          C * (R ^ (σ - 2 * s - (d : ℝ) / 2) * (∫ z in I₈ ×ˢ B₈, |u z|) +
            R ^ (σ + (d : ℝ) / 2) * T +
            R ^ ((d : ℝ) / 2 + 2 * s) * (M + S.toReal + R ^ (-k) * F)) := by
  obtain ⟨C₀, hC₀, hReplacement⟩ := frozenReplacement_estimate_exists_of_tail
    hd hs hs₁ hds hσ hσs hlambda hLambda q r hq hr hgap
  obtain ⟨C₁, hC₁, hRegional⟩ := frozen_l1_regional_data_exists
    hd hs hs₁ hds hσ hσs hlambda hLambda hq hr hgap
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  obtain ⟨C, hC, hLin⟩ := frozen_l1_budget_of_local_terms
    (s := s) (k := k) (n := (d : ℝ)) hσ hC₀ (sq_nonneg C₁)
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK hHolder t₀ x₀ ht₀ hx₀ R hR hRsmall u f M T hM hT a I I₈ B₈ D₈ D S F k'
    hweak hzero hsource hlocal hS hTtail
  let I₄ := backwardInterval s t₀ (4 * R)
  let B₄ := ball x₀ (4 * R)
  let D₄ := Ω ∩ B₄
  have hIR8 : I ⊆ I₈ := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hR (show R ≤ 8 * R by linarith)) t₀) le_rfl
  have hD4 : D₄ ⊆ D₈ := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have hBD4 : B₄ ⊆ B₈ := ball_subset_ball (by linarith)
  have hD : D ⊆ D₈ := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have hu8 : AEStronglyMeasurable u (volume.restrict (I₈ ×ˢ univ)) := hweak.2.2.2.1
  have hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu8.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hIR8))
  have hf8 : AEStronglyMeasurable f (volume.restrict (I₈ ×ˢ D₈)) := hweak.2.2.2.2.1
  have hweak₄ := IsWeakSolution.restrict s K I₈ I D₈ D₄ u f hweak
    isOpen_Ioo hIR8 (hΩ.inter isOpen_ball) hD4
  have hz₄ : u =ᵐ[volume.restrict (I ×ˢ (B₄ \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIR8 (sdiff_subset_sdiff_left hBD4)) hzero
  have hF₄ := (frozen_mixed_source_norm_mono q r hIR8 hD4 hf8).trans_lt hsource
  have hM₁ := ae_restrict_of_ae_restrict_of_subset (prod_mono_left hIR8) hlocal
  have htailSmall : tailTimeNorm ∞ I s 1 (0 : Space d) u ≤ S := by
    unfold tailTimeNorm
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hIR8)
  obtain ⟨w, _vGood, _uGood, h, hWweak, _, _, _, _, hWzero, _, hContinuous,
    _, hSections, hTrace, hEnergyFinite, hRaw⟩ :=
    hReplacement K hK hHolder t₀ x₀ R M ht₀ hx₀ hR (by linarith) hM Ω hΩ u f
      hweak₄ hz₄ hF₄ hM₁ (htailSmall.trans_lt hS)
  let N(t : ℝ) := eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))
  let A := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc a t₀), N t
  let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
  let En := ∫⁻ t in I, fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
    (fun x => u (t, x))
  let Et := ∫ t in I, (modifiedTail s σ (ball 0 1) R x₀
    (fun z => u z - (⨍ y in ball x₀ R, u (z.1, y) ∂volume)) t).toReal ^ 2
  let U := R ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict (I₈ ×ˢ B₈))).toReal + T
  let H := M + S.toReal
  let P := R ^ (2 * s) * (H + R ^ (-k) * F)
  let X := U + R ^ (2 * s) * S.toReal + R ^ (2 * s - k) * F
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hS₀ : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  have hMass : 0 ≤ (eLpNorm u 1 (volume.restrict (I₈ ×ˢ B₈))).toReal := ENNReal.toReal_nonneg
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hH : 0 ≤ H := add_nonneg hM hS₀
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hXP : X ≤ U + P := by
    dsimp only [X, P, H]
    rw [Real.rpow_sub hR, Real.rpow_neg hR.le, div_eq_mul_inv]
    nlinarith only [mul_nonneg hM (Real.rpow_nonneg hR.le (2 * s))]
  have hwMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := by
    have hh := hu.sub hWweak.2.2.2.1
    have heq : (fun z => u z - (u z - w z)) = w := by funext z; ring
    change AEStronglyMeasurable (fun z => u z - (u z - w z))
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) at hh
    rwa [heq] at hh
  have hab : a ≤ t₀ := sub_le_self _ (Real.rpow_nonneg hR.le _)
  have hDmeas : MeasurableSet D := hΩ.measurableSet.inter measurableSet_ball
  have hTraceBound := traceSectionSup_localZero_spatial_eLpNorm_sq_bound
    hab D (ball x₀ R) hDmeas w h hContinuous hSections hWzero
  let Y := traceWeightedSup a t₀ (fun _ : ℝ => (1 : ℝ)) h
  have hY : 0 ≤ Y := (traceWeightedSup_spec hab (fun _ : ℝ => (1 : ℝ))
    continuous_const h hContinuous).1
  have hAsq : A ^ (2 : ℕ) ≤ ENNReal.ofReal (2 * Y) := by
    dsimp only [A]
    rw [frozen_section_sup_sq]
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    exact hTraceBound.1 t (Ioc_subset_Icc_self ht)
  have hAfin : A < ∞ := by
    by_contra hn
    have ht : A = ∞ := le_antisymm le_top (not_lt.mp hn)
    have hh := hAsq.trans_lt ENNReal.ofReal_lt_top
    simp [ht] at hh
  have hAreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAsq
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hY)] at hAreal
  have hRawBudget : A.toReal ^ 2 + E.toReal ≤
      C₀ * (R ^ (2 * σ) * En.toReal + R ^ ((d : ℝ) - 2 * s + 2 * σ) * Et +
        R ^ ((d : ℝ) + 4 * s) * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal) ^ 2 +
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r - 4 * s * invExponent q) *
          (mixedLpNorm q r I D f).toReal ^ 2) :=
    (add_le_add hAreal (le_refl E.toReal)).trans hRaw
  have hSsmall : (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal ≤ S.toReal :=
    ENNReal.toReal_mono hS.ne htailSmall
  have hFsmall : (mixedLpNorm q r I D f).toReal ≤ F :=
    ENNReal.toReal_mono hsource.ne (frozen_mixed_source_norm_mono q r hIR8 hD hf8)
  have hCoincide : (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
      4 * s * invExponent q = (d : ℝ) + 4 * s - 2 * k := by dsimp only [k]; ring
  have hMainSquare : A.toReal ^ 2 + E.toReal ≤ C₀ *
      (R ^ (2 * σ) * En.toReal + R ^ ((d : ℝ) - 2 * s + 2 * σ) * Et +
      R ^ ((d : ℝ) + 4 * s) * H ^ 2 + R ^ ((d : ℝ) + 4 * s - 2 * k) * F ^ 2) := by
    refine hRawBudget.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    rw [hCoincide]
    have hHsmall : M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal ≤ H :=
      add_le_add le_rfl hSsmall
    gcongr
  have hTailAe := (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
    I₈ s 1 (0 : Space d) u hu8 hS).2
  obtain ⟨hNear, _, hMean⟩ := hRegional Ω hΩ K hK t₀ x₀ hx₀ R hR u f T S.toReal hT hS₀
    hweak hzero hsource hTtail hTailAe
  have hNear' : En.toReal ^ (1 / 2 : ℝ) ≤ C₁ * R ^ ((d : ℝ) / 2) * (U + P) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNear
    have hh : 0 ≤ C₁ * R ^ ((d : ℝ) / 2) * X := by positivity
    change (En ^ (1 / 2 : ℝ)).toReal ≤ (ENNReal.ofReal (C₁ * R ^ ((d : ℝ) / 2) * X)).toReal at h
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hh] at h
    exact h.trans (mul_le_mul_of_nonneg_left hXP (by positivity))
  have hnz : 0 ≤ En.toReal := ENNReal.toReal_nonneg
  have hNearSq : En.toReal ≤ C₁ ^ 2 * R ^ (d : ℝ) * (U + P) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hnz (1 / 2)) hNear' 2
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnz, mul_pow, mul_pow,
      ← Real.rpow_natCast (R ^ ((d : ℝ) / 2)), ← Real.rpow_mul hR.le] at h
    convert h using 3; norm_num
  have hMeanSq : Et ≤ C₁ ^ 2 * R ^ (2 * s) * (U + P) ^ 2 := by
    change Et ≤ R ^ (2 * s) * (C₁ * X) ^ 2 at hMean
    refine hMean.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hC₁.le hX)
        (mul_le_mul_of_nonneg_left hXP hC₁.le) 2) (Real.rpow_nonneg hR.le _)).trans_eq ?_)
    rw [mul_pow]
    ring
  have hlinear := hLin R A.toReal E.toReal En.toReal Et U H F hR (by linarith)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hU hH hF hNearSq hMeanSq hMainSquare
  refine ⟨w, hWweak, hWzero, hTrace, hwMeas, hAfin, hEnergyFinite, ?_⟩
  have hL1 : (eLpNorm u 1 (volume.restrict (I₈ ×ˢ B₈))).toReal = ∫ z in I₈ ×ˢ B₈, |u z| := by
    change lpNorm u 1 _ = _
    simpa only [Real.norm_eq_abs] using lpNorm_one_eq_integral_norm
      (hu8.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ B₈))))
  dsimp only [U] at hlinear
  rw [hL1] at hlinear
  refine hlinear.trans_eq ?_
  congr 1
  have hsc : R ^ (σ + (d : ℝ) / 2) * R ^ (-(d : ℝ) - 2 * s) =
      R ^ (σ - 2 * s - (d : ℝ) / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  rw [mul_add, ← mul_assoc, hsc]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
