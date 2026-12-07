/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHarmonicMorreyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedBoundaryRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedCoreNormalization
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryScaledPatchAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The almost-order-(s) boundary height of Kim's actual harmonic
replacement, with the linear weighted datum of the normalized problem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

-- The fitted old weak equation, clipped representative,
-- and new stationary data have distinct domains.
/-- A harmonic replacement on a physically normalized Dirichlet cap has
any boundary growth exponent below (s), linear in the same weighted
datum. The constant is uniform down to arbitrarily small physical scales. -/
theorem stationary_homogeneous_normalized_boundary_height_exists
    {d : ℕ} {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ : 0 < β) (hβs : β < s)
    (Ω E : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hE : IsCompact E) (hEFront : E ⊆ frontier Ω) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 < C ∧
      ∀ z ∈ E, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      let Ω₀ := {x : Space d | z + ρ • x ∈ Ω}
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ v : Space d → ℝ, MemHs s v →
        v =ᵐ[volume.restrict (ball (0 : Space d) 1 \ Ω₀)] 0 →
        (∀ p : HsZero d s (Ω₀ ∩ ball (0 : Space d) 1),
          energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ᵐ x ∂volume.restrict (ball (0 : Space d) (1 / 256)),
          |v x| ≤ C * (weightedTailNorm s v).toReal * ‖x‖ ^ β := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨ρ₀, hρ₀, hρ₀₁, hChart⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation hΩ hα hE hEFront
  obtain ⟨C₀, hC₀, hCutoff⟩ :=
    stationary_harmonic_morrey_cutoff_exists hd hs hs₁ hds hlower hupper
  obtain ⟨C₁, hC₁, hHeight⟩ :=
    stationary_scaled_patch_boundary_height_almost_s_exists hs hs₁ hds hlower hupper
      hα hβ hβs Ω hΩ E hE hEFront
  let δ : ℝ := 1 / 256
  have hδ : 0 < δ := by norm_num [δ]
  let A := C₁ * C₀ / δ ^ β
  have hA : 0 < A := div_pos (mul_pos hC₁ hC₀) (Real.rpow_pos_of_pos hδ _)
  refine ⟨ρ₀, C₁ * C₀ / (1 / 256 : ℝ) ^ β, hρ₀, hρ₀₁, hA, ?_⟩
  intro z hz ρ hρ hρSmall Ω₀ K hK hTrans v hv hvZero hForm
  have hΩ₀ : IsOpen Ω₀ := hΩ.1.preimage (continuous_const.add (continuous_id.const_smul ρ))
  have hρE : ρ * (1 / 8) ≤ ρ₀ :=
    (mul_le_of_le_one_right hρ.le (by norm_num)).trans hρSmall
  obtain ⟨_, _, ν, hν, g, hg₀, hgLip, hgMem⟩ :=
    hChart z hz (ρ * (1 / 8)) (mul_pos hρ (by norm_num)) hρE
  have hMem (x : Space d) (hx : x ∈ ball (0 : Space d) 1) :
      (0 : Space d) + (1 / 8 : ℝ) • x ∈ Ω₀ ↔ g x < inner ℝ x ν := by
    change z + ρ • ((0 : Space d) + (1 / 8 : ℝ) • x) ∈ Ω ↔ _
    simpa only [zero_add, smul_smul, mem_preimage] using hgMem x hx
  have hFront : (0 : Space d) ∈ frontier Ω₀ := by
    have h := hChart z hz ρ hρ hρSmall
    exact h.2.1
  let W := (weightedTailNorm s v).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  let η := ballCutoff (0 : Space d) (1 / 2) (by norm_num)
  let w (x : Space d) := η x * v x
  let f (x : Space d) := exteriorCutoffSource (fun _ : ℝ => K) (ball (0 : Space d) (1 / 4))
    η (fun p : SpaceTime d => v p.2) 0 x
  let D := Ω₀ ∩ ball (0 : Space d) (1 / 8)
  obtain ⟨hEq, hBound, hCutWeak, hZero, hSource⟩ := hCutoff Ω₀ hΩ₀ K hK v hv hvZero hForm
  have hEqδ : w =ᵐ[volume.restrict (ball (0 : Space d) δ)] v :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num [δ])) hEq
  by_cases hW₀ : W = 0
  · have hBδ := ae_restrict_of_ae (s := ball (0 : Space d) δ) hBound
    filter_upwards [hEqδ, hBδ] with x he hb
    rw [← he]
    exact hb.trans_eq (by change C₀ * W = A * W * ‖x‖ ^ β; rw [hW₀, mul_zero, mul_zero, zero_mul])
  have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW₀)
  let M := C₀ * W
  have hM : 0 < M := mul_pos hC₀ hWpos
  obtain ⟨P, _, hWeighted⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hvFinite := (hWeighted v hv.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.1.eLpNorm_lt_top)
  have hwTail : weightedTailNorm s w ≤ ENNReal.ofReal W := by
    rw [show ENNReal.ofReal W = weightedTailNorm s v from ENNReal.ofReal_toReal hvFinite.ne]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (|η x * v x| / _) ≤ ENNReal.ofReal (|v x| / _)
    have hη : η x ∈ Icc (0 : ℝ) 1 := ballCutoff_mem_Icc (0 : Space d) (1 / 2) (by norm_num) x
    rw [abs_mul, abs_of_nonneg hη.1]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) hη.2) (by positivity))
  let I := Ioo (-((1 / 8 : ℝ) ^ (2 * s))) (0 : ℝ)
  have hI : I ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo_left (neg_le_neg (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)))
  have hCutI := IsWeakSolution.restrict_time s (fun _ => K) (Ioo (-1 : ℝ) 0) I D
    (fun p => w p.2) (fun p => f p.2) hCutWeak isOpen_Ioo hI
  obtain ⟨U, hUAE, hUCont, hUBound, _, hUWeak⟩ :=
    stationary_bounded_boundary_representative_exists hs hs₁ hds hlower hupper
      K hK hTrans Ω₀ hΩ₀ 0 hFront (1 / 8) (by norm_num) ν hν g hg₀ hgLip hMem
      w f hCutI hZero M W M hM.le hW hM.le hBound hwTail hSource
  let Iδ := Ioo (-(δ ^ (2 * s))) (0 : ℝ)
  let Dδ := Ω₀ ∩ ball (0 : Space d) δ
  have hδ₈ : δ ≤ 1 / 8 := by norm_num [δ]
  have hIδ : Iδ ⊆ I := Ioo_subset_Ioo_left (neg_le_neg (Real.rpow_le_rpow hδ.le hδ₈
    (by positivity)))
  have hDδ : Dδ ⊆ D := inter_subset_inter_right Ω₀ (ball_subset_ball hδ₈)
  have hSmall := IsWeakSolution.restrict_space s (fun _ => K) I D Dδ (fun p => U p.2)
    (fun p => f p.2) hUWeak (hΩ₀.inter isOpen_ball) hDδ
  have hSmallWeak := IsWeakSolution.restrict_time s (fun _ => K) I Iδ Dδ
    (fun p => U p.2) (fun p => f p.2) hSmall isOpen_Ioo hIδ
  have hUZeroδ : U =ᵐ[volume.restrict (ball (0 : Space d) δ \ Ω₀)] 0 := by
    have hUE : w =ᵐ[volume.restrict (ball (0 : Space d) δ \ Ω₀)] U := ae_restrict_of_ae hUAE
    have hSub : ball (0 : Space d) δ \ Ω₀ ⊆ ball 0 (1 / 8) \ Ω₀ :=
      fun _ hx => ⟨ball_subset_ball hδ₈ hx.1, hx.2⟩
    exact hUE.symm.trans (ae_restrict_of_ae_restrict_of_subset hSub hZero)
  have hUContδ : ContinuousOn U (ball (0 : Space d) δ) := by
    simpa only [δ, show (1 / 8 : ℝ) / 32 = 1 / 256 by norm_num] using hUCont
  have hFδ : ∀ᵐ x ∂volume.restrict Dδ, |f x| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hDδ hSource
  obtain ⟨hKδ, hTransδ, hContδ, hBoundδ, hEqδW, hZeroδ, hSrcδ⟩ :=
    stationary_normalize_bounded_origin_cap hd hs K hK hTrans Ω₀ δ hδ
      (hδ₈.trans (by norm_num)) U f M hM hSmallWeak hUZeroδ hUContδ hUBound hFδ
  let Kδ (x y : Space d) := ENNReal.ofReal (δ ^ ((d : ℝ) + 2 * s)) * K (δ • x) (δ • y)
  let vδ (x : Space d) := M⁻¹ * U (δ • x)
  let fδ (x : Space d) := (δ ^ (2 * s) / M) * f (δ • x)
  let Ωδ : Set (Space d) := {x | z + (ρ * δ) • x ∈ Ω}
  have hΩδ : {x : Space d | δ • x ∈ Ω₀} = Ωδ := by
    ext x
    change (z + ρ • (δ • x) ∈ Ω) ↔ (z + (ρ * δ) • x ∈ Ω)
    rw [smul_smul]
  rw [hΩδ] at hEqδW hZeroδ hSrcδ
  have hPoint := hHeight z hz (ρ * δ) (mul_pos hρ hδ)
    ((mul_le_of_le_one_right hρ.le (hδ₈.trans (by norm_num))).trans (hρSmall.trans hρ₀₁))
    Kδ hKδ hTransδ vδ fδ hContδ hBoundδ hEqδW hZeroδ hSrcδ
  have hEqU : v =ᵐ[volume.restrict (ball (0 : Space d) δ)] U :=
    hEqδ.symm.trans (ae_restrict_of_ae hUAE)
  filter_upwards [hEqU, ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : Space d) δ))]
    with x he hx
  let y := δ⁻¹ • x
  have hyNorm : ‖y‖ = ‖x‖ / δ := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), div_eq_inv_mul]
  have hy : y ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.mpr
    (by rw [hyNorm, div_lt_one hδ]; exact mem_ball_zero_iff.mp hx)
  have hδy : δ • y = x := by
    dsimp only [y]
    simp [smul_smul, hδ.ne']
  have hPower := hPoint y hy
  change |M⁻¹ * U (δ • y)| ≤ C₁ * ‖y‖ ^ β at hPower
  rw [hδy, abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le), ← he, hyNorm] at hPower
  calc
    |v x| = M * (M⁻¹ * |v x|) := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    _ ≤ M * (C₁ * (‖x‖ / δ) ^ β) := mul_le_mul_of_nonneg_left hPower hM.le
    _ = A * W * ‖x‖ ^ β := by
      rw [Real.div_rpow (norm_nonneg _) hδ.le]
      dsimp only [A, M]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
