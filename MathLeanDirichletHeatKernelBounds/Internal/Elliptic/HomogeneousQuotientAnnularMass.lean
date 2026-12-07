/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousQuotientMeans
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Spatial mass for the actual child-mean shift throughout the annuli. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The original child-mean shift satisfies the ball mass growth needed by
the ordinary tail on every annulus up to the comparable parent scale. -/
theorem homogeneous_quotient_annular_mass_exists
    {d : ℕ} (hd : 0 < d) {s ε A C H : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hA : 0 < A) (hC : 0 < C) (hH : 0 < H) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (X : ℝ), 0 ≤ X →
        let p := (d : ℝ) + 2 * s
        let depth := boundaryDistance Ω x₀
        let q (z : SpaceTime d) := u z / ψ z.2
        let m (r : ℝ) := cylinderAverage s Ω t₀ x₀ r q
        IntegrableOn q (centeredCylinder s Ω t₀ x₀ R) volume →
        u =ᵐ[volume.restrict (backwardInterval s t₀ R ×ˢ (ball x₀ R \ Ω))] 0 →
        (∀ x ∈ ball x₀ R \ Ω, ψ x = 0) →
        (∀ x ∈ Ω ∩ ball x₀ R, 0 < ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ r : ℝ, 0 < r → r ≤ R / 16 →
          ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ r),
            (∫ x in Ω ∩ ball x₀ r, |q (t, x) - m r|) ≤
              A * r ^ (-(2 * s)) * (r / R) ^ (p + ε) * X) →
        (∀ r ρ : ℝ, 0 < ρ → ρ ≤ r → r ≤ R / 16 →
          |m ρ - m r| ≤ C * R ^ (-p) * (r / R) ^ ε * X) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 → ∀ a : ℝ, ρ / 4 ≤ a → a ≤ R / 16 →
          ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
            (∫⁻ x in ball x₀ a, ENNReal.ofReal |u (t, x) - m ρ * ψ x|) ≤
              ENNReal.ofReal ((B * X * R ^ (-(p + ε)) * (max ρ depth) ^ s * ρ ^ (-s)) *
                a ^ ((d : ℝ) + (s + ε))) := by
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let B₀ := H * (2 : ℝ) ^ s * (A + V * C)
  let γ := (d : ℝ) + (s + ε)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let B := B₀ * (4 : ℝ) ^ γ
  have hB : 0 < B := by dsimp only [B, B₀]; positivity
  refine ⟨B, hB, ?_⟩
  intro Ω hΩ t₀ x₀ R hR u ψ X hX p depth q m hq huZero hψZero hψ hSection hMean ρ hρ hρR a haρ haR
  let r := max a ρ
  let I (l : ℝ) := backwardInterval s t₀ l
  let D := Ω ∩ ball x₀ r
  have ha : 0 < a := (by positivity : 0 < ρ / 4).trans_le haρ
  have hρr : ρ ≤ r := le_max_right _ _
  have har : a ≤ r := le_max_left _ _
  have hr : 0 < r := hρ.trans_le hρr
  have hrR : r ≤ R / 16 := max_le haR hρR
  have hrR' : r ≤ R := hrR.trans (by linarith only [hR])
  have hr4a : r ≤ 4 * a := max_le (by linarith only [ha]) (by linarith only [haρ])
  have hIρr : I ρ ⊆ I r := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hρ hρr) _) le_rfl
  have hIrR : I r ⊆ I R := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hr hrR') _) le_rfl
  have hν : ((volume : Measure (Space d)) D) < ∞ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hν.ne
  have hqProd : Integrable q ((volume.restrict (I r)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hq.mono_set (centeredCylinder_mono hs hr hrR')
  have hqSlice := ae_mono (Measure.restrict_mono hIρr le_rfl) hqProd.prod_right_ae
  have hOff : ∀ᵐ t ∂volume.restrict (I ρ),
      ∀ᵐ x ∂volume.restrict (ball x₀ r \ Ω), u (t, x) = 0 ∧ ψ x = 0 := by
    apply ae_slices_of_ae_spacetime_restrict (p := fun z => u z = 0 ∧ ψ z.2 = 0)
    have hSub : I ρ ×ˢ (ball x₀ r \ Ω) ⊆ I R ×ˢ (ball x₀ R \ Ω) :=
      prod_mono (hIρr.trans hIrR) (Set.sdiff_subset_sdiff_left (ball_subset_ball hrR'))
    have hMeas : MeasurableSet (I ρ ×ˢ (ball x₀ r \ Ω)) :=
      measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet)
    filter_upwards [ae_mono (Measure.restrict_mono hSub le_rfl) huZero, ae_restrict_mem hMeas]
      with z hz hzMem
    exact ⟨hz, hψZero _ (hSub hzMem).2⟩
  have hdV : ((volume : Measure (Space d)).restrict D).real univ ≤ V * r ^ (d : ℝ) := by
    rw [Real.rpow_natCast, mul_comm V,
      show V = (volume : Measure (Space d)).real (ball 0 1) from rfl,
      ← ball_volume_real_eq_radius_pow hd x₀ hr, measureReal_def, Measure.restrict_apply_univ,
      measureReal_def]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have hMS : max r depth ≤ (r / ρ) * max ρ depth := by
    apply max_le
    · calc
        r = (r / ρ) * ρ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have hone : 1 ≤ r / ρ := (le_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρr)
      exact (le_max_right ρ depth).trans (le_mul_of_one_le_left
        (hρ.le.trans (le_max_left _ _)) hone)
  let J := H * (2 : ℝ) ^ s * ((r / ρ) * max ρ depth) ^ s
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hHeight (x : Space d) (hx : x ∈ D) : 0 < ψ x ∧ ψ x ≤ J := by
    obtain ⟨hpos, hBound⟩ := hψ x ⟨hx.1, ball_subset_ball hrR' hx.2⟩
    have hδ := boundaryDistance_le_add_dist Ω x x₀
    have hdist := mem_ball.mp hx.2
    have hdepth : boundaryDistance Ω x ≤ 2 * max r depth := by
      have h1 := le_max_left r depth
      have h2 := le_max_right r depth
      linarith only [hδ, hdist, h1, h2]
    refine ⟨hpos, hBound.trans ?_⟩
    have hm : 0 ≤ max r depth := hr.le.trans (le_max_left _ _)
    have he := Real.rpow_le_rpow (boundaryDistance_nonneg Ω x)
      (hdepth.trans (mul_le_mul_of_nonneg_left hMS (by norm_num))) hs.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hm.trans hMS)] at he
    exact (mul_le_mul_of_nonneg_left he hH.le).trans_eq (by dsimp only [J]; ring)
  have hSection' := ae_mono (Measure.restrict_mono hIρr le_rfl) (hSection r hr hrR)
  filter_upwards [hqSlice, hOff, hSection'] with t hqt hOfft hS
  have hOsc : (∫ x in D, |q (t, x) - m ρ|) ≤
      (A + V * C) * X * R ^ (-(p + ε)) * r ^ ((d : ℝ) + ε) := by
    let ν := (volume : Measure (Space d)).restrict D
    have hI (c : ℝ) : Integrable (fun x => |q (t, x) - c|) ν :=
      (hqt.sub (integrable_const c)).abs
    have hTriangle := integral_mono (hI (m ρ)) ((hI (m r)).add (integrable_const |m ρ - m r|))
      (fun x => (abs_sub_le (q (t, x)) (m r) (m ρ)).trans_eq
        (congrArg (|q (t, x) - m r| + ·) (abs_sub_comm _ _)))
    change (∫ x, |q (t, x) - m ρ| ∂ν) ≤ ∫ x, |q (t, x) - m r| + |m ρ - m r| ∂ν at hTriangle
    rw [integral_add (hI (m r)) (integrable_const _), integral_const, smul_eq_mul] at hTriangle
    refine hTriangle.trans ((add_le_add hS (mul_le_mul hdV (hMean r ρ hρ hρr hrR)
      (abs_nonneg _) (by positivity))).trans_eq ?_)
    have hExponent : -(2 * s) + (p + ε) = (d : ℝ) + ε := by dsimp only [p]; ring
    have hTime : r ^ (-(2 * s)) * r ^ (p + ε) = r ^ ((d : ℝ) + ε) := by
      rw [← Real.rpow_add hr, hExponent]
    have hRpow : R ^ (-p) * R ^ (-ε) = R ^ (-(p + ε)) := by
      rw [← Real.rpow_add hR, show -p + -ε = -(p + ε) by ring]
    rw [Real.div_rpow hr.le hR.le, Real.div_rpow hr.le hR.le, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.rpow_neg hR.le (p + ε), ← Real.rpow_neg hR.le ε]
    calc
      _ = A * X * R ^ (-(p + ε)) * (r ^ (-(2 * s)) * r ^ (p + ε)) +
          V * C * X * (R ^ (-p) * R ^ (-ε)) * (r ^ (d : ℝ) * r ^ ε) := by ring
      _ = _ := by rw [hTime, hRpow, ← Real.rpow_add hr]; ring
  have hMass := shifted_ball_lintegral_le_of_quotient hΩ x₀ r (fun x => u (t, x)) ψ (m ρ) J
    hqt hHeight hOfft
  refine (lintegral_mono_set (ball_subset_ball har)).trans (hMass.trans
    (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hOsc hJ).trans ?_)))
  have hCoeff : J * ((A + V * C) * X * R ^ (-(p + ε)) * r ^ ((d : ℝ) + ε)) =
      (B₀ * X * R ^ (-(p + ε)) * (max ρ depth) ^ s * ρ ^ (-s)) * r ^ γ := by
    dsimp only [J, B₀, γ]
    rw [Real.mul_rpow (by positivity : 0 ≤ r / ρ) (hρ.le.trans (le_max_left _ _)),
      Real.div_rpow hr.le hρ.le, Real.rpow_neg hρ.le,
      show (d : ℝ) + (s + ε) = s + ((d : ℝ) + ε) by ring,
      Real.rpow_add hr s ((d : ℝ) + ε)]
    ring
  rw [hCoeff]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr.le hr4a hγ.le) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) ha.le]
  dsimp only [B, γ]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
