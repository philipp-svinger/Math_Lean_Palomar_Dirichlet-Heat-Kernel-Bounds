/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoff

/-! Signed far cutoff errors for separated arbitrary radii, controlled by the
original ordinary tail. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem nestedCutoff_actualTail_integrable_bound (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (sigma : ℝ) (hsigma : R / 2 ≤ sigma)
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hext : AEMeasurable (fun y : Space d => u (t, y))
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ sigma)ᶜ))
    (htail : tail s (R / 2) x₀ u t < ∞) :
    IntegrableOn
        (fun y : Space d => |u (t, y)| /
          ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
        (Metric.ball x₀ sigma)ᶜ volume ∧
      (∫ y in (Metric.ball x₀ sigma)ᶜ,
        |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
        (R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal := by
  let N : Set (Space d) := Metric.ball x₀ sigma
  let r : ℝ := R / 2
  let p : ℝ := (d : ℝ) + 2 * s
  let g : Space d → ℝ := fun y => |u (t, y)| / ‖y - x₀‖ ^ p
  let L : ℝ≥0∞ := ∫⁻ y in (Metric.ball x₀ r)ᶜ,
    ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ p)
  have hr : 0 < r := by dsimp [r]; linarith
  have hp : 0 < p := by
    dsimp [p]
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs0)
  have hcoef : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have htailL : ENNReal.ofReal (r ^ (2 * s)) * L < ∞ := by
    simpa only [tail, r, p, L] using htail
  have hLne : L ≠ ∞ := by
    intro hL
    have hprod : ENNReal.ofReal (r ^ (2 * s)) * L = ∞ := by
      rw [hL]
      simp [ne_of_gt (ENNReal.ofReal_pos.mpr hcoef)]
    rw [hprod] at htailL
    exact (lt_irrefl _ htailL)
  have hNsubset : Nᶜ ⊆ (Metric.ball x₀ r)ᶜ := by
    intro y hy
    have hyR : sigma ≤ dist y x₀ := le_of_not_gt hy
    have hyr : r ≤ dist y x₀ := by dsimp [r]; linarith
    exact fun hyball => (not_lt_of_ge hyr) hyball
  have hlin : (∫⁻ y in Nᶜ, ENNReal.ofReal (g y)) ≤ L := by
    exact lintegral_mono_set hNsubset
  have hmeas : AEStronglyMeasurable g
      ((volume : Measure (Space d)).restrict Nᶜ) := by
    apply AEMeasurable.aestronglyMeasurable
    exact (continuous_abs.measurable.comp_aemeasurable hext).div
      ((by fun_prop : Measurable (fun y : Space d =>
        ‖y - x₀‖ ^ p)).aemeasurable)
  have hnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict Nᶜ] g :=
    Filter.Eventually.of_forall fun y =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hlinNe : (∫⁻ y in Nᶜ, ENNReal.ofReal (g y)) ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt hlin (lt_top_iff_ne_top.mpr hLne))
  have hg : Integrable g ((volume : Measure (Space d)).restrict Nᶜ) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp hlinNe
  have hIntEq := ofReal_integral_eq_lintegral_ofReal hg hnonneg
  have hIntL : (∫ y in Nᶜ, g y) ≤ L.toReal := by
    have h := ENNReal.toReal_mono hLne hlin
    rw [← hIntEq] at h
    simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)] using h
  have htailReal : (tail s r x₀ u t).toReal = r ^ (2 * s) * L.toReal := by
    simp only [tail, L, p, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  have hscale : r ^ (-2 * s) * (tail s r x₀ u t).toReal = L.toReal := by
    rw [htailReal, show -2 * s = -(2 * s) by ring, Real.rpow_neg hr.le]
    field_simp [ne_of_gt hcoef]
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, N, g, p] using hg
  · change (∫ y in Nᶜ, g y) ≤ _
    calc
      _ ≤ L.toReal := hIntL
      _ = r ^ (-2 * s) * (tail s r x₀ u t).toReal := hscale.symm

/-- A separated cutoff has an absolutely integrable signed far error. The
explicit separation factor and the actual original `R/2` tail are retained.
This applies to any constructed nested cutoff; it is only the spatial far
error estimate, not the two-radius energy inequality. -/
theorem nestedBallCutoff_far_error_integrable_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s)
    (x₀ : Space d) {R sigma theta : ℝ} (hR : 0 < R)
    (hsigma : R / 2 ≤ sigma) (htheta : 0 ≤ theta) (hts : theta < sigma)
    (η : Space d → ℝ) (hηm : Measurable η)
    (hetaRange : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hetaSupport : Function.support η ⊆ Metric.ball x₀ theta)
    {Λ : ℝ} {K : Kernel d} (hΛ : 0 ≤ Λ) (t : ℝ)
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y → K t x y ≤ ENNReal.ofReal
      (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u : SpaceTime d → ℝ)
    (hu : MemLp (fun x => u (t, x)) 2
      (volume.restrict (Metric.ball x₀ sigma)))
    (hext : AEMeasurable (fun y => u (t, y))
      (volume.restrict (Metric.ball x₀ sigma)ᶜ))
    (htail : tail s (R / 2) x₀ u t < ∞) :
    IntegrableOn
      (fun z : Space d × Space d =>
        η z.1 ^ 2 * u (t, z.1) * u (t, z.2) * (K t z.1 z.2).toReal)
      (Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ) volume ∧
    (∫ z in Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ,
      |η z.1 ^ 2 * u (t, z.1) * u (t, z.2) * (K t z.1 z.2).toReal|) ≤
      Λ * (sigma / (sigma - theta)) ^ ((d : ℝ) + 2 * s) *
        (∫ x in Metric.ball x₀ sigma, |u (t, x)|) *
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) := by
  let p : ℝ := (d : ℝ) + 2 * s
  let kappa : ℝ := sigma / (sigma - theta)
  have hsigmaPos : 0 < sigma := (by positivity : 0 < R / 2).trans_le hsigma
  have hgap : 0 < sigma - theta := sub_pos.mpr hts
  have hkappa : 0 < kappa := div_pos hsigmaPos hgap
  have hp : 0 < p := by
    dsimp [p]
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs0)
  let N := Metric.ball x₀ sigma
  let P := N ×ˢ Nᶜ
  let μ : Measure (Space d × Space d) := volume.restrict P
  let μx : Measure (Space d) := volume.restrict N
  let μy : Measure (Space d) := volume.restrict Nᶜ
  let f : Space d → ℝ := fun x => |u (t, x)|
  let g : Space d → ℝ := fun y => |u (t, y)| / ‖y - x₀‖ ^ p
  let A := Λ * kappa ^ p
  let F : Space d × Space d → ℝ := fun z =>
    η z.1 ^ 2 * u (t, z.1) * u (t, z.2) * (K t z.1 z.2).toReal
  let G : Space d × Space d → ℝ := fun z => A * (f z.1 * g z.2)
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hN.prod hN.compl
  have htailData := nestedCutoff_actualTail_integrable_bound hd hs0 x₀ hR sigma hsigma u t hext
    htail
  have hY : Integrable g μy := by
    simpa only [IntegrableOn, g, p, μy, N] using htailData.1
  have hU1 : Integrable f μx := by
    let : IsFiniteMeasure μx := (isFiniteMeasure_restrict).2
      (Metric.isBounded_ball.measure_lt_top.ne)
    have hu1 : MemLp (fun x : Space d => u (t, x)) 1 μx :=
      hu.mono_exponent (by norm_num)
    have huI : Integrable (fun x : Space d => u (t, x)) μx :=
      memLp_one_iff_integrable.mp hu1
    simpa only [f, μx, N, Real.norm_eq_abs] using huI.norm
  have hprod : Integrable (fun z : Space d × Space d => f z.1 * g z.2)
      (μx.prod μy) := hU1.mul_prod hY
  have hμ : μ = μx.prod μy := by
    dsimp [μ, μx, μy, P, N]
    exact space_pair_restrict_eq_prod _ _
  have hG : Integrable G μ := by
    rw [hμ]
    exact hprod.const_mul A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hFmeas : AEStronglyMeasurable F μ := by
    rw [hμ]
    have huLeft : AEMeasurable (fun x : Space d => u (t, x)) μx :=
      hu.aestronglyMeasurable.aemeasurable
    have huRight : AEMeasurable (fun x : Space d => u (t, x)) μy := hext
    have hKreal : Measurable
        (fun z : Space d × Space d => (K t z.1 z.2).toReal) := hKm.ennreal_toReal
    apply AEMeasurable.aestronglyMeasurable
    exact (((hηm.aemeasurable.comp_fst.pow_const 2).mul
      huLeft.comp_fst).mul huRight.comp_snd).mul hKreal.aemeasurable
  have hηsq (x : Space d) : 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := by
    have hη := hetaRange x
    constructor
    · exact sq_nonneg _
    · nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
  have hpoint (z : Space d × Space d) (hz : z ∈ P) :
      |F z| ≤ G z := by
    rcases hz with ⟨hx, hy⟩
    by_cases hη : η z.1 = 0
    · have hzero : F z = 0 := by simp [F, hη]
      rw [hzero, abs_zero]
      dsimp [G, A, f, g]
      positivity
    · have hxSupport : z.1 ∈ Metric.ball x₀ theta :=
        hetaSupport (Function.mem_support.mpr hη)
      have hyR : sigma ≤ ‖z.2 - x₀‖ := by
        simpa only [dist_eq_norm] using (le_of_not_gt hy : sigma ≤ dist z.2 x₀)
      have hx' : ‖z.1 - x₀‖ < theta := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hxSupport
      have htri : ‖z.2 - x₀‖ ≤ ‖z.1 - z.2‖ + ‖z.1 - x₀‖ := by
        simpa only [dist_eq_norm, norm_sub_rev] using dist_triangle z.2 z.1 x₀
      have hproduct : (sigma - theta) * ‖z.2 - x₀‖ ≤
          sigma * ‖z.1 - z.2‖ := by
        nlinarith only [mul_le_mul_of_nonneg_left htri hsigmaPos.le,
          mul_nonneg hsigmaPos.le (sub_nonneg.mpr hx'.le),
          mul_nonneg htheta (sub_nonneg.mpr hyR)]
      have hgeom : ‖z.2 - x₀‖ ≤ kappa * ‖z.1 - z.2‖ := by
        dsimp [kappa]
        rw [div_mul_eq_mul_div, le_div_iff₀ hgap]
        nlinarith only [hproduct]
      have hypos : 0 < ‖z.2 - x₀‖ := hsigmaPos.trans_le hyR
      have hxyp : 0 < ‖z.1 - z.2‖ := by
        by_contra hn
        have hz : ‖z.1 - z.2‖ = 0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
        rw [hz, mul_zero] at hgeom
        exact (not_le_of_gt hypos) hgeom
      have hxp : 0 < ‖z.1 - z.2‖ ^ p := Real.rpow_pos_of_pos hxyp _
      have hyp : 0 < ‖z.2 - x₀‖ ^ p := Real.rpow_pos_of_pos hypos _
      have hgeomPow : ‖z.2 - x₀‖ ^ p ≤ kappa ^ p * ‖z.1 - z.2‖ ^ p := by
        calc
          ‖z.2 - x₀‖ ^ p ≤ (kappa * ‖z.1 - z.2‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hgeom hp.le
          _ = kappa ^ p * ‖z.1 - z.2‖ ^ p :=
            Real.mul_rpow hkappa.le (norm_nonneg _)
      have hgeomInv : 1 / ‖z.1 - z.2‖ ^ p ≤ kappa ^ p / ‖z.2 - x₀‖ ^ p := by
        exact (div_le_div_iff₀ hxp hyp).2 (by simpa only [one_mul] using hgeomPow)
      have hxy : z.1 ≠ z.2 := by
        intro heq
        exact (ne_of_gt hxyp) (by rw [heq, sub_self, norm_zero])
      have hkernel : (K t z.1 z.2).toReal ≤
          Λ / ‖z.1 - z.2‖ ^ p := by
        apply ENNReal.toReal_le_of_le_ofReal (div_nonneg hΛ hxp.le)
        exact hK z.1 z.2 hxy
      have hkernelTail : (K t z.1 z.2).toReal ≤
          Λ * (kappa ^ p / ‖z.2 - x₀‖ ^ p) := by
        calc
          _ ≤ Λ * (1 / ‖z.1 - z.2‖ ^ p) := by
            simpa only [div_eq_mul_inv, one_mul] using hkernel
          _ ≤ _ := mul_le_mul_of_nonneg_left hgeomInv hΛ
      have hηs := hηsq z.1
      calc
        |F z| = η z.1 ^ 2 * |u (t, z.1)| * |u (t, z.2)| *
            (K t z.1 z.2).toReal := by
          simp only [F, abs_mul, abs_of_nonneg hηs.1,
            abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ η z.1 ^ 2 * |u (t, z.1)| * |u (t, z.2)| *
            (Λ * (kappa ^ p / ‖z.2 - x₀‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hkernelTail
            (mul_nonneg (mul_nonneg hηs.1 (abs_nonneg _)) (abs_nonneg _))
        _ ≤ 1 * |u (t, z.1)| * |u (t, z.2)| *
            (Λ * (kappa ^ p / ‖z.2 - x₀‖ ^ p)) := by
          apply mul_le_mul_of_nonneg_right
          · apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_right hηs.2 (abs_nonneg _)
            · exact abs_nonneg _
          · exact mul_nonneg hΛ (div_nonneg (Real.rpow_nonneg hkappa.le _)
              (Real.rpow_nonneg (norm_nonneg _) _))
        _ = G z := by
          dsimp [G, A, f, g]
          ring
  have hF : Integrable F μ := by
    apply Integrable.mono' hG hFmeas
    filter_upwards [ae_restrict_mem hP] with z hz
    rw [Real.norm_eq_abs]
    exact hpoint z hz
  have hFOn : IntegrableOn F P volume := by
    change Integrable F μ
    exact hF
  have hFabsPoint : ∀ᵐ z ∂μ, |F z| ≤ G z := by
    filter_upwards [ae_restrict_mem hP] with z hz
    exact hpoint z hz
  have hGint : (∫ z, G z ∂μ) =
      A * (∫ x, f x ∂μx) * (∫ y, g y ∂μy) := by
    rw [hμ]
    change (∫ z : Space d × Space d,
        A * (f z.1 * g z.2) ∂(μx.prod μy)) = _
    calc
      _ = A * ∫ x, f x * (∫ y, g y ∂μy) ∂μx := by
        rw [integral_const_mul, integral_prod _ hprod]
        apply congrArg (fun a : ℝ => A * a)
        apply integral_congr_ae
        filter_upwards [] with x
        exact integral_const_mul (f x) g
      _ = A * ((∫ x, f x ∂μx) * (∫ y, g y ∂μy)) := by
        rw [integral_mul_const]
      _ = _ := by ring
  have hFabs : (∫ z in P, |F z|) ≤ A *
      (∫ x in N, f x) * (∫ y in Nᶜ, g y) := by
    change (∫ z, |F z| ∂μ) ≤
      A * (∫ x, f x ∂μx) * (∫ y, g y ∂μy)
    calc
      _ ≤ ∫ z, G z ∂μ := integral_mono_ae hF.abs hG hFabsPoint
      _ = _ := hGint
  refine ⟨hFOn, ?_⟩
  change (∫ z in P, |F z|) ≤ _
  calc
    _ ≤ A * (∫ x in N, f x) * (∫ y in Nᶜ, g y) := hFabs
    _ ≤ A * (∫ x in N, f x) *
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) := by
      apply mul_le_mul_of_nonneg_left htailData.2
      exact mul_nonneg hA (integral_nonneg fun x => abs_nonneg (u (t, x)))
    _ = _ := rfl

/-- Construct the cutoff before the kernel and data, with a definite half-gap
between its support and the regional integration boundary. The far estimate
uses the original ordinary tail, with the radius-gap factor displayed. -/
theorem exists_nested_ball_cutoff_far_error_bound (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R rho sigma : ℝ),
      0 < R → R / 2 ≤ sigma → 0 ≤ rho → rho < sigma →
      ∃ η : Space d → ℝ,
        ContDiff ℝ (↑(⊤ : ℕ∞)) η ∧
        (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall x₀ rho, η x = 1) ∧
        HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
        LipschitzWith (Real.toNNReal (C / (sigma - rho))) η ∧
        ∀ {Λ : ℝ} {K : Kernel d}, 0 ≤ Λ → ∀ t : ℝ,
          Measurable (fun z : Space d × Space d => K t z.1 z.2) →
          (∀ x y, x ≠ y → K t x y ≤ ENNReal.ofReal
            (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) →
          ∀ u : SpaceTime d → ℝ,
          MemLp (fun x => u (t, x)) 2 (volume.restrict (Metric.ball x₀ sigma)) →
          AEMeasurable (fun y => u (t, y)) (volume.restrict (Metric.ball x₀ sigma)ᶜ) →
          tail s (R / 2) x₀ u t < ∞ →
          IntegrableOn
            (fun z : Space d × Space d => η z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
              (K t z.1 z.2).toReal)
            (Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ) volume ∧
          (∫ z in Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ,
            |η z.1 ^ 2 * u (t, z.1) * u (t, z.2) * (K t z.1 z.2).toReal|) ≤
            Λ * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
              (∫ x in Metric.ball x₀ sigma, |u (t, x)|) *
              ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) := by
  obtain ⟨C, hC, hcut⟩ := exists_nested_ball_cutoff (d := d)
  refine ⟨2 * C, by positivity, ?_⟩
  intro x₀ R rho sigma hR hsigma hrho hrs
  let m : ℝ := (rho + sigma) / 2
  have hrm : rho < m := by dsimp [m]; linarith only [hrs]
  have hms : m < sigma := by dsimp [m]; linarith only [hrs]
  obtain ⟨η, hη, hηrange, hηone, hηcompact, hηsupport, hηlip⟩ :=
    hcut x₀ rho m hrho hrm
  have hratio : C / (m - rho) = (2 * C) / (sigma - rho) := by
    rw [show m - rho = (sigma - rho) / 2 by dsimp [m]; ring,
      div_div_eq_mul_div, mul_comm C 2]
  have hηlip' : LipschitzWith (Real.toNNReal ((2 * C) / (sigma - rho))) η := by
    rw [← hratio]
    exact hηlip
  refine ⟨η, hη, hηrange, hηone, hηcompact, hηsupport, hηlip', ?_⟩
  intro Λ K hΛ t hKm hK u hu hext htail
  have hresult := nestedBallCutoff_far_error_integrable_bound hd hs0 x₀ hR hsigma
    (hrho.trans hrm.le) hms η hη.continuous.measurable hηrange
    (subset_tsupport η |>.trans hηsupport) hΛ t hKm hK u hu hext htail
  have hfactor : sigma / (sigma - m) = 2 * sigma / (sigma - rho) := by
    rw [show sigma - m = (sigma - rho) / 2 by dsimp [m]; ring,
      div_div_eq_mul_div, mul_comm sigma 2]
  rw [hfactor] at hresult
  exact hresult

end MathLeanDirichletHeatKernelBounds.Internal.Variational
