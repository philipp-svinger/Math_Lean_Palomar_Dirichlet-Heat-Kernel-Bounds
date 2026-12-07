/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource

/-! A two-radius adapter for actual separated far sources. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem nestedFarSource_radial_integrable_bound
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) (sigma : ℝ) (hsigma : R / 2 ≤ sigma)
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
  let r : ℝ := R / 2
  let p : ℝ := (d : ℝ) + 2 * s
  let g : Space d → ℝ := fun y => |u (t, y)| / ‖y - x₀‖ ^ p
  let L : ℝ≥0∞ := ∫⁻ y in (Metric.ball x₀ r)ᶜ,
    ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ p)
  have hr : 0 < r := by dsimp [r]; linarith
  have hp : 0 < p := by
    dsimp [p]
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs)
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
  have hNsubset : (Metric.ball x₀ sigma)ᶜ ⊆ (Metric.ball x₀ r)ᶜ := by
    intro y hy
    have hyR : sigma ≤ dist y x₀ := le_of_not_gt hy
    have hyr : r ≤ dist y x₀ := by dsimp [r]; linarith
    exact fun hyball => (not_lt_of_ge hyr) hyball
  have hlin : (∫⁻ y in (Metric.ball x₀ sigma)ᶜ, ENNReal.ofReal (g y)) ≤ L := by
    exact lintegral_mono_set hNsubset
  have hmeas : AEStronglyMeasurable g
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ sigma)ᶜ) := by
    apply AEMeasurable.aestronglyMeasurable
    exact (continuous_abs.measurable.comp_aemeasurable hext).div
      ((by fun_prop : Measurable (fun y : Space d =>
        ‖y - x₀‖ ^ p)).aemeasurable)
  have hnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict
      (Metric.ball x₀ sigma)ᶜ] g :=
    Filter.Eventually.of_forall fun y =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hlinNe :
      (∫⁻ y in (Metric.ball x₀ sigma)ᶜ, ENNReal.ofReal (g y)) ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt hlin (lt_top_iff_ne_top.mpr hLne))
  have hg : Integrable g
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ sigma)ᶜ) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp hlinNe
  have hIntEq := ofReal_integral_eq_lintegral_ofReal hg hnonneg
  have hIntL :
      (∫ y in (Metric.ball x₀ sigma)ᶜ, g y) ≤ L.toReal := by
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
  · simpa only [IntegrableOn, g, p] using hg
  · change (∫ y in (Metric.ball x₀ sigma)ᶜ, g y) ≤ _
    calc
      _ ≤ L.toReal := hIntL
      _ = r ^ (-2 * s) * (tail s r x₀ u t).toReal := hscale.symm

private theorem nestedBallSeparatedSource_abs_bound
    (hd : 0 < d) {s lambda Lambda : ℝ} {K : Kernel d} (hs : 0 < s)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (x₀ : Space d) {R sigma theta : ℝ} (hR : 0 < R)
    (hsigma : R / 2 ≤ sigma) (htheta : 0 ≤ theta) (hts : theta < sigma)
    (eta : Space d → ℝ) (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d)
    (hx : x ∈ Metric.ball x₀ theta)
    (heta : ‖eta x‖ ≤ 1)
    (hsource : IntegrableOn
      (fun y => u (t, y) * (K t x y).toReal)
      (Metric.ball x₀ sigma)ᶜ volume)
    (hradial : IntegrableOn
      (fun y => |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
      (Metric.ball x₀ sigma)ᶜ volume)
    (hradialBound :
      (∫ y in (Metric.ball x₀ sigma)ᶜ,
        |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
        (R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) :
    |separatedTailSource K (Metric.ball x₀ sigma) eta u t x| ≤
      ((sigma / (sigma - theta)) ^ ((d : ℝ) + 2 * s)) *
        (R / 2) ^ (-2 * s) * Lambda *
          (tail s (R / 2) x₀ u t).toReal := by
  let p : ℝ := (d : ℝ) + 2 * s
  let q : ℝ := sigma / (sigma - theta)
  let μ : Measure (Space d) :=
    (volume : Measure (Space d)).restrict (Metric.ball x₀ sigma)ᶜ
  let f : Space d → ℝ := fun y => u (t, y) * (K t x y).toReal
  let g : Space d → ℝ := fun y => |u (t, y)| / ‖y - x₀‖ ^ p
  have hgap : 0 < sigma - theta := sub_pos.mpr hts
  have hsigmaPos : 0 < sigma := lt_of_lt_of_le (by linarith [hR]) hsigma
  have hq : 0 < q := by dsimp [q]; exact div_pos hsigmaPos hgap
  have hp : 0 < p := by
    dsimp [p]
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs)
  have hLambdaNonneg : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have hpoint : ∀ᵐ y ∂μ, ‖f y‖ ≤ (Lambda * q ^ p) * g y := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.compl)] with y hy
    have hx' : dist x x₀ < theta := hx
    have hy' : sigma ≤ dist y x₀ := le_of_not_gt hy
    have htri := dist_triangle y x x₀
    rw [dist_comm y x, dist_eq_norm x y] at htri
    have hsep : sigma - theta ≤ ‖x - y‖ := by
      linarith only [hx', hy', htri]
    have hthetaCoeff : 0 ≤ theta / (sigma - theta) :=
      div_nonneg htheta hgap.le
    have hthetaScaled :
        theta ≤ (theta / (sigma - theta)) * ‖x - y‖ := by
      calc
        theta = (theta / (sigma - theta)) * (sigma - theta) := by
          field_simp [hgap.ne']
        _ ≤ (theta / (sigma - theta)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left hsep hthetaCoeff
    have hqIdentity : 1 + theta / (sigma - theta) = q := by
      dsimp [q]
      field_simp [hgap.ne']
      ring
    have hradialGeometry : ‖y - x₀‖ ≤ q * ‖x - y‖ := by
      calc
        ‖y - x₀‖ = dist y x₀ := (dist_eq_norm y x₀).symm
        _ ≤ ‖x - y‖ + dist x x₀ := htri
        _ ≤ ‖x - y‖ + theta := add_le_add le_rfl hx'.le
        _ ≤ ‖x - y‖ + (theta / (sigma - theta)) * ‖x - y‖ :=
          add_le_add le_rfl hthetaScaled
        _ = q * ‖x - y‖ := by rw [← hqIdentity]; ring
    have hxy : x ≠ y := by
      intro h
      subst y
      have hzero : sigma - theta ≤ (0 : ℝ) := by simpa using hsep
      linarith
    have hdenX : 0 < ‖x - y‖ ^ p :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hgap hsep) _
    have hdistY : 0 < ‖y - x₀‖ := by
      have hdist : 0 < dist y x₀ := lt_of_lt_of_le hsigmaPos hy'
      simpa only [dist_eq_norm] using hdist
    have hdenY : 0 < ‖y - x₀‖ ^ p := Real.rpow_pos_of_pos hdistY _
    have hqpow : 0 < q ^ p := Real.rpow_pos_of_pos hq _
    have hpow : ‖y - x₀‖ ^ p ≤ q ^ p * ‖x - y‖ ^ p := by
      calc
        ‖y - x₀‖ ^ p ≤ (q * ‖x - y‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hradialGeometry hp.le
        _ = q ^ p * ‖x - y‖ ^ p := by
          rw [Real.mul_rpow hq.le (norm_nonneg _)]
    have hfrac : |u (t, y)| / ‖x - y‖ ^ p ≤
        q ^ p * (|u (t, y)| / ‖y - x₀‖ ^ p) := by
      apply (div_le_iff₀ hdenX).2
      calc
        |u (t, y)| =
            (|u (t, y)| / ‖y - x₀‖ ^ p) * ‖y - x₀‖ ^ p := by
              field_simp [hdenY.ne']
        _ ≤ (|u (t, y)| / ‖y - x₀‖ ^ p) *
            (q ^ p * ‖x - y‖ ^ p) :=
          mul_le_mul_of_nonneg_left hpow
            (div_nonneg (abs_nonneg _) hdenY.le)
        _ = q ^ p * (|u (t, y)| / ‖y - x₀‖ ^ p) * ‖x - y‖ ^ p := by ring
    have hKbound := kernel_toReal_bounds hK hlambda hLambda t hxy
    have hKy := hKbound.2
    have hK0 : 0 ≤ (K t x y).toReal := ENNReal.toReal_nonneg
    change ‖u (t, y) * (K t x y).toReal‖ ≤
      (Lambda * q ^ p) * (|u (t, y)| / ‖y - x₀‖ ^ p)
    calc
      ‖u (t, y) * (K t x y).toReal‖ =
          |u (t, y)| * (K t x y).toReal := by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
      _ ≤ |u (t, y)| * (Lambda / ‖x - y‖ ^ p) :=
        mul_le_mul_of_nonneg_left hKy (abs_nonneg _)
      _ = Lambda * (|u (t, y)| / ‖x - y‖ ^ p) := by ring
      _ ≤ Lambda * (q ^ p * (|u (t, y)| / ‖y - x₀‖ ^ p)) :=
        mul_le_mul_of_nonneg_left hfrac hLambdaNonneg
      _ = (Lambda * q ^ p) *
          (|u (t, y)| / ‖y - x₀‖ ^ p) := by ring
  have hkernelInt : Integrable f μ := by
    simpa only [IntegrableOn, μ, f] using hsource
  have hradialInt : Integrable g μ := by
    simpa only [g, p, IntegrableOn] using hradial
  have hnormIntegral := norm_integral_le_integral_norm (μ := μ) f
  have hmono := integral_mono_ae hkernelInt.norm
    (hradialInt.const_mul (Lambda * q ^ p)) hpoint
  have hsourceIntegral :
      |∫ y in (Metric.ball x₀ sigma)ᶜ,
          u (t, y) * (K t x y).toReal| ≤
        (Lambda * q ^ p) *
          ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) := by
    calc
      |∫ y in (Metric.ball x₀ sigma)ᶜ, f y| =
          ‖∫ y in (Metric.ball x₀ sigma)ᶜ, f y‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ y in (Metric.ball x₀ sigma)ᶜ, ‖f y‖ := hnormIntegral
      _ ≤ (Lambda * q ^ p) *
          (∫ y in (Metric.ball x₀ sigma)ᶜ, g y) := by
        simpa only [integral_const_mul] using hmono
      _ ≤ (Lambda * q ^ p) *
          ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) :=
        mul_le_mul_of_nonneg_left hradialBound
          (mul_nonneg hLambdaNonneg (Real.rpow_nonneg hq.le _))
  have hEta : |eta x| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using heta
  calc
    |separatedTailSource K (Metric.ball x₀ sigma) eta u t x| =
        |eta x| * |∫ y in (Metric.ball x₀ sigma)ᶜ, f y| := by
          simp only [separatedTailSource, f, abs_mul]
    _ ≤ 1 * ((Lambda * q ^ p) *
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal)) :=
      mul_le_mul hEta hsourceIntegral (abs_nonneg _) (by norm_num)
    _ = ((sigma / (sigma - theta)) ^ p) *
        (R / 2) ^ (-2 * s) * Lambda *
          (tail s (R / 2) x₀ u t).toReal := by
      dsimp [q, p]
      ring

/-- For arbitrary nested balls and a measurable multiplier fixed before the
data, the literal separated source has an actual `L²_t L²_x` representative.
Its pointwise bound uses exactly the two-radius factor and the original
ordinary `R/2` tail. -/
theorem nestedBallCutoff_farSource_L2
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (x₀ : Space d) {R sigma theta : ℝ} (hR : 0 < R)
    (hsigma : R / 2 ≤ sigma) (htheta : 0 ≤ theta) (hts : theta < sigma)
    (E : Set (Space d)) (hE : MeasurableSet E)
    (hEtheta : E ⊆ Metric.ball x₀ theta)
    (eta : Space d → ℝ) (hEtaMeas : Measurable eta)
    (hEtaBound : ∀ x ∈ E, ‖eta x‖ ≤ 1)
    (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ Set.univ)))
    (lambdaPrime LambdaPrime : ℝ) (K : Kernel d)
    (hK : IsEllipticKernel s lambdaPrime LambdaPrime K)
    (hlambda : 0 < lambdaPrime) (hLambda : lambdaPrime ≤ LambdaPrime)
    (htail : (∫⁻ t in I,
      weightedTailNorm s (fun y => u (t, y))) < ∞)
    (htailL2 : MemLp
      (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict I)) :
    ∃ k : Lp (Lp ℝ 2 (volume.restrict E)) 2 (volume.restrict I),
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ((k t : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict E]
            (fun x => separatedTailSource K (Metric.ball x₀ sigma) eta u t x)) ∧
        ‖k t‖ ≤
          ((sigma / (sigma - theta)) ^ ((d : ℝ) + 2 * s)) *
            (R / 2) ^ (-2 * s) * LambdaPrime *
              Real.sqrt ((volume : Measure (Space d)) E).toReal *
                (tail s (R / 2) x₀ u t).toReal ∧
        ∀ v : HsZero d s E,
          IntegrableOn
              (fun x => separatedTailSource K (Metric.ball x₀ sigma)
                eta u t x * energyTestRep v x) E volume ∧
            ⟪k t, HsZero.toL2Domain s E v⟫_ℝ =
              ∫ x in E, separatedTailSource K (Metric.ball x₀ sigma)
                eta u t x * energyTestRep v x := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μE : Measure (Space d) :=
    (volume : Measure (Space d)).restrict E
  have hEbounded : Bornology.IsBounded E :=
    Metric.isBounded_ball.subset hEtheta
  have hEfinite : (volume : Measure (Space d)) E < ∞ :=
    lt_of_le_of_lt (measure_mono hEtheta) measure_ball_lt_top
  let : IsFiniteMeasure μE := isFiniteMeasure_restrict.mpr hEfinite.ne
  have hsep : ∀ x ∈ E, ∀ y ∈ (Metric.ball x₀ sigma)ᶜ,
      sigma - theta ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : dist x x₀ < theta := hEtheta hx
    have hy' : sigma ≤ dist y x₀ := le_of_not_gt hy
    have htri := dist_triangle y x x₀
    rw [dist_comm y x, dist_eq_norm x y] at htri
    linarith only [hx', hy', htri]
  obtain ⟨_, _, hsource⟩ := separatedTailSource_bochnerL1 hd s hs
    E (Metric.ball x₀ sigma) hEbounded hE Metric.isOpen_ball.measurableSet
    (sigma - theta) (sub_pos.mpr hts) hsep
  have hLambdaPrimeNonneg : 0 ≤ LambdaPrime :=
    le_trans hlambda.le hLambda
  obtain ⟨k₀, hk₀integrable, hk₀rep, hk₀sourceIntegrable, _, _⟩ :=
    hsource I u eta K LambdaPrime hEtaMeas hEtaBound hK.1
      hLambdaPrimeNonneg
      (fun t x y hxy => (hK.2.2 t x y hxy).2) hu htail
  let huAE := hu.aemeasurable
  let w := huAE.mk u
  have hw : Measurable w := huAE.measurable_mk
  have hslice := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) huAE.ae_eq_mk
  have hweightedMeasurable : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y))) μI := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hslice] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[volume]
        (fun y => w (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have hweightedFiniteAE : ∀ᵐ t ∂μI,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' hweightedMeasurable htail.ne
  have hordinaryTailFiniteAE : ∀ᵐ t ∂μI,
      tail s (R / 2) x₀ u t < ∞ := by
    have hRhalf : 0 < R / 2 := by linarith
    filter_upwards [hweightedFiniteAE] with t ht
    have hwrapped := tail_lt_top_of_weightedTailNorm_lt_top hd s hs
      (v := fun y => u (t, y)) ht x₀ (R / 2) hRhalf
    simpa only [tail] using hwrapped
  have hsectionMeasurable : ∀ᵐ t ∂μI,
      AEMeasurable (fun y => u (t, y))
        ((volume : Measure (Space d)).restrict (Metric.ball x₀ sigma)ᶜ) := by
    filter_upwards [hslice] with t ht
    have hwSlice : Measurable (fun y : Space d => w (t, y)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    apply hwSlice.aemeasurable.restrict.congr
    have hslice' : (fun y : Space d => w (t, y)) =ᵐ[volume]
        (fun y => u (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), w (t, y) = u (t, y)
      simpa only [Measure.restrict_univ] using ht.mono (fun y hy => hy.symm)
    exact ae_restrict_of_ae hslice'
  have hradialAE : ∀ᵐ t ∂μI,
      IntegrableOn
          (fun y => |u (t, y)| /
            ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
          (Metric.ball x₀ sigma)ᶜ volume ∧
        (∫ y in (Metric.ball x₀ sigma)ᶜ,
          |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
          (R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal := by
    filter_upwards [hsectionMeasurable, hordinaryTailFiniteAE] with t hut htailt
    exact nestedFarSource_radial_integrable_bound hd hs x₀ hR sigma hsigma
      u t hut htailt
  let p : ℝ := (d : ℝ) + 2 * s
  let Cgeom : ℝ :=
    (sigma / (sigma - theta)) ^ p * (R / 2) ^ (-2 * s)
  let Csource : ℝ := Cgeom * LambdaPrime
  let Cvol : ℝ := Real.sqrt (μE Set.univ).toReal
  have hfactor :
      (measureUnivNNReal μE : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ = Cvol := by
    rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow]
    have hmeasure : (measureUnivNNReal μE : ℝ) = (μE Set.univ).toReal := rfl
    dsimp [Cvol]
    rw [hmeasure]
  have hμEvolume : μE Set.univ = (volume : Measure (Space d)) E := by simp [μE]
  have hCgeom : 0 < Cgeom := by
    dsimp [Cgeom, p]
    exact mul_pos
      (Real.rpow_pos_of_pos (div_pos
        (lt_of_lt_of_le (by linarith [hR]) hsigma)
        (sub_pos.mpr hts)) _)
      (Real.rpow_pos_of_pos (by linarith [hR]) _)
  have hCsource : 0 ≤ Csource :=
    mul_nonneg hCgeom.le hLambdaPrimeNonneg
  have hsourceBound : ∀ᵐ t ∂μI, ∀ x ∈ E,
      ‖separatedTailSource K (Metric.ball x₀ sigma) eta u t x‖ ≤
        Csource * (tail s (R / 2) x₀ u t).toReal := by
    filter_upwards [hk₀sourceIntegrable, hradialAE] with
      t hsourceAt hradial
    intro x hx
    have heta := hEtaBound x hx
    have habs := nestedBallSeparatedSource_abs_bound hd hs hK hlambda hLambda
      x₀ hR hsigma htheta hts eta u t x (hEtheta hx) heta
      (hsourceAt x hx) hradial.1 hradial.2
    simpa only [Csource, Cgeom, p, Real.norm_eq_abs] using habs
  have hsourceBoundAE : ∀ᵐ t ∂μI, ∀ᵐ x ∂μE,
      ‖separatedTailSource K (Metric.ball x₀ sigma) eta u t x‖ ≤
        Csource * (tail s (R / 2) x₀ u t).toReal := by
    filter_upwards [hsourceBound] with t ht
    filter_upwards [ae_restrict_mem hE] with x hx
    exact ht x hx
  have htailRealMemLp : MemLp
      (fun t => (tail s (R / 2) x₀ u t).toReal) 2 μI := by
    simpa only [μI] using htailL2
  have hnormMajorant : ∀ᵐ t ∂μI,
      ‖k₀ t‖ ≤
        Cgeom * LambdaPrime * Real.sqrt ((volume : Measure (Space d)) E).toReal *
          ‖(tail s (R / 2) x₀ u t).toReal‖ := by
    filter_upwards [hk₀rep, hsourceBoundAE] with t hrep hbound
    have hpoint : ∀ᵐ x ∂μE,
        ‖k₀ t x‖ ≤ Csource * (tail s (R / 2) x₀ u t).toReal := by
      filter_upwards [hrep, hbound] with x hxrep hxbound
      rw [hxrep, Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using hxbound
    have hLpBound := Lp.norm_le_of_ae_bound
      (μ := μE) (p := (2 : ℝ≥0∞))
      (C := Csource * (tail s (R / 2) x₀ u t).toReal)
      (mul_nonneg hCsource ENNReal.toReal_nonneg) hpoint
    calc
      ‖k₀ t‖ ≤
          (measureUnivNNReal μE : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
            (Csource * (tail s (R / 2) x₀ u t).toReal) := hLpBound
      _ = Cvol * (Csource * (tail s (R / 2) x₀ u t).toReal) := by
        rw [hfactor]
      _ = Cgeom * LambdaPrime *
          Real.sqrt ((volume : Measure (Space d)) E).toReal *
            ‖(tail s (R / 2) x₀ u t).toReal‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        dsimp [Cvol, Csource]
        rw [hμEvolume]
        ring
  have hk₀MemLp : MemLp k₀ 2 μI :=
    MemLp.of_le_mul (c :=
      Cgeom * LambdaPrime *
        Real.sqrt ((volume : Measure (Space d)) E).toReal)
      htailRealMemLp hk₀integrable.aestronglyMeasurable hnormMajorant
  let k : Lp (Lp ℝ 2 μE) 2 μI := hk₀MemLp.toLp k₀
  refine ⟨k, ?_⟩
  filter_upwards [hk₀MemLp.coeFn_toLp, hk₀rep, hnormMajorant] with
    t htk hrep hnorm
  have htk' : k t = k₀ t := by simpa only [k] using htk
  refine ⟨?_, ?_, ?_⟩
  · change (k t : Space d → ℝ) =ᵐ[μE]
      fun x => separatedTailSource K (Metric.ball x₀ sigma) eta u t x
    rw [htk']
    exact hrep
  · rw [htk']
    simpa only [Cgeom, p, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg] using hnorm
  · intro v
    rw [htk']
    exact domainL2_energyTest_pairing hE (k₀ t)
      (fun x => separatedTailSource K (Metric.ball x₀ sigma) eta u t x)
      hrep v

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
