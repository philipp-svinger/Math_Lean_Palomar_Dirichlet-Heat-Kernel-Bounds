/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! Uniform far-field cutoff error bounds from the ordinary tail. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem ballCutoff_actualTail_integrable_bound (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hext : AEMeasurable (fun y : Space d => u (t, y))
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ R)ᶜ))
    (htail : tail s (R / 2) x₀ u t < ∞) :
    IntegrableOn
        (fun y : Space d => |u (t, y)| /
          ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
        (Metric.ball x₀ R)ᶜ volume ∧
      (∫ y in (Metric.ball x₀ R)ᶜ,
        |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
        (R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal := by
  let N : Set (Space d) := Metric.ball x₀ R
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
    have hyR : R ≤ dist y x₀ := le_of_not_gt hy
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

private theorem ballCutoff_far_error_pointwise
    (x₀ : Space d) {R s Λ : ℝ} (hR : 0 < R) (hΛ : 0 ≤ Λ)
    (hp : 0 < (d : ℝ) + 2 * s) (K : Kernel d) (t : ℝ)
    (hK : ∀ x y, x ≠ y → K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u : SpaceTime d → ℝ) (z : Space d × Space d)
    (hz : z ∈ Metric.ball x₀ R ×ˢ (Metric.ball x₀ R)ᶜ) :
    let p : ℝ := (d : ℝ) + 2 * s
    |ballCutoff x₀ R hR z.1 ^ 2 * u (t, z.1) * u (t, z.2) * (K t z.1 z.2).toReal| ≤
      (Λ * 4 ^ p) * (|u (t, z.1)| * (|u (t, z.2)| / ‖z.2 - x₀‖ ^ p)) := by
  let p : ℝ := (d : ℝ) + 2 * s
  let η : Space d → ℝ := ballCutoff x₀ R hR
  let f : Space d → ℝ := fun x => |u (t, x)|
  let g : Space d → ℝ := fun y => |u (t, y)| / ‖y - x₀‖ ^ p
  let A : ℝ := Λ * 4 ^ p
  let F : Space d × Space d → ℝ := fun z =>
    η z.1 ^ 2 * u (t, z.1) * u (t, z.2) * (K t z.1 z.2).toReal
  let G : Space d × Space d → ℝ := fun z => A * (f z.1 * g z.2)
  change |F z| ≤ G z
  have hηsq (x : Space d) : 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := by
    have hη := ballCutoff_mem_Icc x₀ R hR x
    constructor
    · exact sq_nonneg _
    · nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
  rcases hz with ⟨hx, hy⟩
  by_cases hη : η z.1 = 0
  · have hzero : F z = 0 := by simp [F, hη]
    rw [hzero, abs_zero]
    dsimp [G, A, f, g]
    positivity
  · have hxSupport : z.1 ∈ Metric.ball x₀ (3 * R / 4) := by
      rw [← ballCutoff_support x₀ R hR]
      exact Function.mem_support.mpr hη
    have hyR : R ≤ dist z.2 x₀ := le_of_not_gt hy
    have hx' : dist z.1 x₀ < 3 * R / 4 := hxSupport
    have htri : ‖z.2 - x₀‖ ≤ ‖z.2 - z.1‖ + ‖z.1 - x₀‖ := by
      simpa only [dist_eq_norm] using dist_triangle z.2 z.1 x₀
    have hgeom : ‖z.2 - x₀‖ ≤ 4 * ‖z.1 - z.2‖ := by
      have hnorm : ‖z.2 - z.1‖ = ‖z.1 - z.2‖ := norm_sub_rev _ _
      rw [dist_eq_norm] at hyR hx'
      rw [hnorm] at htri
      nlinarith
    have hypos : 0 < ‖z.2 - x₀‖ := by
      have : R ≤ ‖z.2 - x₀‖ := by simpa only [dist_eq_norm] using hyR
      exact lt_of_lt_of_le hR this
    have hxyp : 0 < ‖z.1 - z.2‖ := by
      nlinarith only [hgeom, hypos]
    have hxp : 0 < ‖z.1 - z.2‖ ^ p := Real.rpow_pos_of_pos hxyp _
    have hyp : 0 < ‖z.2 - x₀‖ ^ p := Real.rpow_pos_of_pos hypos _
    have hgeomPow : ‖z.2 - x₀‖ ^ p ≤ 4 ^ p * ‖z.1 - z.2‖ ^ p := by
      calc
        ‖z.2 - x₀‖ ^ p ≤ (4 * ‖z.1 - z.2‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hgeom hp.le
        _ = 4 ^ p * ‖z.1 - z.2‖ ^ p :=
          Real.mul_rpow (by norm_num) (norm_nonneg _)
    have hgeomInv : 1 / ‖z.1 - z.2‖ ^ p ≤ 4 ^ p / ‖z.2 - x₀‖ ^ p := by
      exact (div_le_div_iff₀ hxp hyp).2 (by simpa only [one_mul] using hgeomPow)
    have hxy : z.1 ≠ z.2 := by
      intro heq
      exact (ne_of_gt hxyp) (by rw [heq, sub_self, norm_zero])
    have hkernel : (K t z.1 z.2).toReal ≤
        Λ / ‖z.1 - z.2‖ ^ p := by
      apply ENNReal.toReal_le_of_le_ofReal (div_nonneg hΛ hxp.le)
      exact hK z.1 z.2 hxy
    have hkernelTail : (K t z.1 z.2).toReal ≤
        Λ * (4 ^ p / ‖z.2 - x₀‖ ^ p) := by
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
          (Λ * (4 ^ p / ‖z.2 - x₀‖ ^ p)) :=
        mul_le_mul_of_nonneg_left hkernelTail
          (mul_nonneg (mul_nonneg hηs.1 (abs_nonneg _)) (abs_nonneg _))
      _ ≤ 1 * |u (t, z.1)| * |u (t, z.2)| *
          (Λ * (4 ^ p / ‖z.2 - x₀‖ ^ p)) := by
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hηs.2 (abs_nonneg _)
          · exact abs_nonneg _
        · exact mul_nonneg hΛ (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
            (Real.rpow_nonneg (norm_nonneg _) _))
      _ = G z := by
        dsimp [G, A, f, g]
        ring

private theorem integral_abs_le_sqrt_sq_mul_sqrt_volume
  (x₀ : Space d) (R : ℝ) (v : Space d → ℝ) (hv : MemLp v 2 (volume.restrict (Metric.ball x₀ R))) :
  (∫ x in Metric.ball x₀ R, |v x|) ≤
    Real.sqrt (∫ x in Metric.ball x₀ R, v x ^ 2) *
      Real.sqrt ((volume : Measure (Space d)).real (Metric.ball x₀ R)) := by
  let N := Metric.ball x₀ R
  let μx : Measure (Space d) := volume.restrict N
  let f : Space d → ℝ := fun x => |v x|
  let E : ℝ := ∫ x in N, v x ^ 2
  let Vn : ℝ := (volume : Measure (Space d)).real N
  change (∫ x in N, f x) ≤ Real.sqrt E * Real.sqrt Vn
  let : IsFiniteMeasure μx := (isFiniteMeasure_restrict).2
    (Metric.isBounded_ball.measure_lt_top.ne)
  have hu' : MemLp (fun x : Space d => v x) (ENNReal.ofReal (2 : ℝ)) μx := by
    simpa only [μx, N, ENNReal.ofReal_ofNat] using hv
  have h1 : MemLp (fun _ : Space d => (1 : ℝ)) 2 μx := memLp_const 1
  have h1' : MemLp (fun _ : Space d => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μx := by
    simpa only [ENNReal.ofReal_ofNat] using h1
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (μ := μx) (p := (2 : ℝ)) (q := (2 : ℝ))
    (f := fun x : Space d => v x) (g := fun _ : Space d => (1 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hu' h1'
  simp only [Real.norm_eq_abs, one_div] at hcs
  have hsq : (∫ x, |v x| ^ (2 : ℝ) ∂μx) = E := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [Real.rpow_two, sq_abs]
  have hone : (∫ x, |(1 : ℝ)| ^ (2 : ℝ) ∂μx) = Vn := by
    simp [Vn, μx, N, Measure.real_def]
  rw [hsq, hone] at hcs
  simpa only [abs_one, mul_one, one_div, f, E, Vn, μx, Real.sqrt_eq_rpow] using hcs

/-- The signed far cutoff error is absolutely integrable on the exact-radius
ball/exterior product. Its constant depends only on `d,s`; the original
function is required to have local L² data only on the ball and its actual
ordinary tail at radius `R/2` finite. -/
theorem ballCutoff_far_error_bound_exactRadius (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
        {Λ : ℝ} {K : Kernel d} (_hΛ : 0 ≤ Λ) (t : ℝ)
        (_hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
        (_hK : ∀ x y, x ≠ y →
          K t x y ≤ ENNReal.ofReal
            (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
        (u : SpaceTime d → ℝ),
        MemLp (fun x : Space d => u (t, x)) 2
          (volume.restrict (Metric.ball x₀ R)) →
        AEMeasurable (fun y : Space d => u (t, y))
          (volume.restrict (Metric.ball x₀ R)ᶜ) →
        tail s (R / 2) x₀ u t < ∞ →
        IntegrableOn
          (fun z : Space d × Space d =>
            ballCutoff x₀ R hR z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
              (K t z.1 z.2).toReal)
          (Metric.ball x₀ R ×ˢ (Metric.ball x₀ R)ᶜ) volume ∧
        (∫ z in Metric.ball x₀ R ×ˢ (Metric.ball x₀ R)ᶜ,
          |ballCutoff x₀ R hR z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
            (K t z.1 z.2).toReal|) ≤
          C * Λ * R ^ (-2 * s) *
            ((∫ x in Metric.ball x₀ R, (u (t, x)) ^ 2) +
              R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2) := by
  let p : ℝ := (d : ℝ) + 2 * s
  let V : ℝ := (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)
  let Q : ℝ := 4 ^ p * 2 ^ (2 * s)
  let C : ℝ := 2 * Q * (V + 1)
  have hV : 0 < V := by
    exact unit_ball_volume_real_pos hd
  have hp : 0 < p := by
    dsimp [p]
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs0)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR Λ K hΛ t hKm hK u hu hext htail
  let N : Set (Space d) := Metric.ball x₀ R
  let P : Set (Space d × Space d) := N ×ˢ Nᶜ
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict P
  let μx : Measure (Space d) := (volume : Measure (Space d)).restrict N
  let μy : Measure (Space d) := (volume : Measure (Space d)).restrict Nᶜ
  let η : Space d → ℝ := ballCutoff x₀ R hR
  let f : Space d → ℝ := fun x => |u (t, x)|
  let g : Space d → ℝ := fun y => |u (t, y)| / ‖y - x₀‖ ^ p
  let A : ℝ := Λ * 4 ^ p
  let F : Space d × Space d → ℝ := fun z =>
    η z.1 ^ 2 * u (t, z.1) * u (t, z.2) * (K t z.1 z.2).toReal
  let G : Space d × Space d → ℝ := fun z => A * (f z.1 * g z.2)
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hN.prod hN.compl
  have htailData := ballCutoff_actualTail_integrable_bound hd hs0 x₀ hR u t hext htail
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
  have hηm : Measurable η := by
    exact (ballCutoff_contDiff x₀ R hR).continuous.measurable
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
  have hpoint (z : Space d × Space d) (hz : z ∈ P) : |F z| ≤ G z :=
    ballCutoff_far_error_pointwise x₀ hR hΛ hp K t hK u z hz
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
  let E : ℝ := ∫ x in N, (u (t, x)) ^ 2
  let Vn : ℝ := (volume : Measure (Space d)).real N
  let T : ℝ := (tail s (R / 2) x₀ u t).toReal
  have hE : 0 ≤ E := by
    dsimp [E]
    exact integral_nonneg fun x => sq_nonneg (u (t, x))
  have hVn : 0 ≤ Vn := by dsimp [Vn]; positivity
  have hL1 : (∫ x in N, f x) ≤ Real.sqrt E * Real.sqrt Vn :=
    integral_abs_le_sqrt_sq_mul_sqrt_volume x₀ R (fun x => u (t, x)) hu
  have htailBound : (∫ y in Nᶜ, g y) ≤ (R / 2) ^ (-2 * s) * T := by
    simpa only [g, p, T, N] using htailData.2
  have hrad : (R / 2) ^ (-2 * s) = 2 ^ (2 * s) * R ^ (-2 * s) := by
    rw [Real.div_rpow hR.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), show -(-2 * s) = 2 * s by ring, mul_comm]
  have hmass : Vn = R ^ (d : ℝ) * V := by
    dsimp [Vn, V, N]
    rw [ball_volume_real_eq_radius_pow hd x₀ hR, ← Real.rpow_natCast R d]
  have hYoung : Real.sqrt E * Real.sqrt Vn * T ≤ (E + Vn * T ^ 2) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt E - Real.sqrt Vn * T),
      Real.sq_sqrt hE, Real.sq_sqrt hVn]
  have hW : 0 ≤ R ^ (d : ℝ) * T ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg T)
  have hC1 : Q / 2 ≤ C := by
    dsimp [C]
    nlinarith [hQ, hV, mul_pos hQ hV]
  have hC2 : Q * V / 2 ≤ C := by
    dsimp [C]
    nlinarith [hQ, hV, mul_pos hQ hV]
  have hcombine : Q * (E + V * (R ^ (d : ℝ) * T ^ 2)) / 2 ≤
      C * (E + R ^ (d : ℝ) * T ^ 2) := by
    calc
      _ = (Q / 2) * E + (Q * V / 2) * (R ^ (d : ℝ) * T ^ 2) := by ring
      _ ≤ C * E + C * (R ^ (d : ℝ) * T ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 hE)
          (mul_le_mul_of_nonneg_right hC2 hW)
      _ = _ := by ring
  have hIntegralBound : (∫ z in P, |F z|) ≤
      Λ * Q * R ^ (-2 * s) * (E + V * (R ^ (d : ℝ) * T ^ 2)) / 2 := by
    calc
      _ ≤ A * (Real.sqrt E * Real.sqrt Vn) *
          ((R / 2) ^ (-2 * s) * T) := by
        calc
          _ ≤ A * (∫ x in N, f x) * (∫ y in Nᶜ, g y) := hFabs
          _ ≤ A * (Real.sqrt E * Real.sqrt Vn) * (∫ y in Nᶜ, g y) := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left hL1 hA
            · exact integral_nonneg fun y =>
                div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left htailBound
            positivity
      _ = Λ * Q * R ^ (-2 * s) *
          (Real.sqrt E * Real.sqrt Vn * T) := by
        dsimp [A, Q]
        rw [hrad]
        ring
      _ ≤ Λ * Q * R ^ (-2 * s) * ((E + Vn * T ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hYoung
          (mul_nonneg (mul_nonneg hΛ hQ.le) (Real.rpow_nonneg hR.le _))
      _ = Λ * Q * R ^ (-2 * s) * (E + Vn * T ^ 2) / 2 := by ring
      _ = _ := by rw [hmass]; ring
  have hFinal : (∫ z in P, |F z|) ≤
      C * Λ * R ^ (-2 * s) * (E + R ^ (d : ℝ) * T ^ 2) := by
    calc
      _ ≤ Λ * R ^ (-2 * s) *
          (Q * (E + V * (R ^ (d : ℝ) * T ^ 2)) / 2) := by
        calc
          _ ≤ Λ * Q * R ^ (-2 * s) *
              (E + V * (R ^ (d : ℝ) * T ^ 2)) / 2 := hIntegralBound
          _ = _ := by ring
      _ ≤ Λ * R ^ (-2 * s) * (C *
          (E + R ^ (d : ℝ) * T ^ 2)) := by
        exact mul_le_mul_of_nonneg_left hcombine
          (mul_nonneg hΛ (Real.rpow_nonneg hR.le _))
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · simpa only [F, η, P, N] using hFOn
  · simpa only [F, η, P, N, E, T] using hFinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
