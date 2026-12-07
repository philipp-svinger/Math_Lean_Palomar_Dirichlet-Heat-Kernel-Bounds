/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ContinuousLimitRegionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalHalfspaceWeakDistributionalEquivalence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyMollification
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial level estimates and their continuous-limit consequence for the
distributional halfspace argument of Ros–Oton and Weidner, Theorem 6.2. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {d : ℕ}

/-- Smooth profiles have finite energy on every bounded ball, by cutting them
off on a larger ball. The bound is allowed to depend on the smooth profile. -/
theorem smooth_memLocalEnergy_ball
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : Space d → ℝ) (hu : ContDiff ℝ ∞ u) :
    MemLocalEnergy s (ball x₀ R) (ball x₀ R) u := by
  have hbig : 0 < 2 * R := by positivity
  let χ := ballCutoff x₀ (2 * R) hbig
  let w : Space d → ℝ := χ * u
  have hχ : HasCompactSupport χ := ballCutoff_hasCompactSupport x₀ (2 * R) hbig
  have hw : MemHs s w := memHs_of_contDiff_compact hd hs0 hs1 w
    ((ballCutoff_contDiff x₀ (2 * R) hbig).mul hu) hχ.mul_right
  have heq : w =ᵐ[volume.restrict (ball x₀ R)] u := by
    apply ae_restrict_of_forall_mem measurableSet_ball
    intro x hx
    have hx' : x ∈ closedBall x₀ (2 * R / 2) := by
      rw [show 2 * R / 2 = R by ring]
      exact ball_subset_closedBall hx
    change χ x * u x = u x
    rw [show χ x = 1 from ballCutoff_one x₀ (2 * R) hbig hx', one_mul]
  refine ⟨hu.continuous.aemeasurable.restrict, ?_, ?_⟩
  · exact MemLp.ae_eq heq (hw.1.mono_measure Measure.restrict_le_self)
  · rw [← fractionalEnergy_congr_ae_restrict s (ball x₀ R) (ball x₀ R) heq]
    exact (fractionalEnergy_mono s w (subset_univ _) (subset_univ _)).trans_lt hw.2

/-- A fixed cutoff provides a test and a quantitative regional level bound for
each smooth profile. The constants are independent of the profile and level.
The exterior input is the full weighted mass of the original profile. -/
theorem exists_spatial_cutoff_level_energy_bound
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∃ (η : Space d → ℝ) (A B : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball x₀ (2 * R) ∧
      0 ≤ A ∧ 0 ≤ B ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        ∀ (u : Space d → ℝ) (δ : ℝ), ContDiff ℝ ∞ u → 0 ≤ δ →
          weightedTailNorm s u < ⊤ →
          MemHs s (fun x => η x ^ 2 * levelPositivePart δ (u x)) ∧
          (energyForm (fun _ : ℝ => K₀) 0 u (fun x => η x ^ 2 *
              levelPositivePart δ (u x)) ≤ 0 →
            ∀ M T : ℝ, 0 ≤ M → (∀ x ∈ ball x₀ (2 * R), |u x| ≤ M) →
              (weightedTailNorm s u).toReal ≤ T →
              fractionalEnergy s (ball x₀ R) (ball x₀ R)
                  (fun x => levelPositivePart δ (u x)) ≤
                ENNReal.ofReal (A * M ^ 2 + B * M * T)) := by
  let N := ball x₀ (2 * R)
  obtain ⟨Cχ, hCχ, hcut⟩ := exists_nested_ball_cutoff (d := d)
  obtain ⟨η, hη, hrange, hone, hcompact, hsupport, hlip⟩ :=
    hcut x₀ R ((R + 2 * R) / 2) hR.le (by linarith)
  let C := 2 * Cχ
  let near : ℝ := (C ^ 2 + 1) * ((d : ℝ) *
    (volume : Measure (Space d)).real (ball 0 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  let Q : ℝ := R ^ (2 * s) * (1 + (1 + ‖x₀‖) / R) ^ ((d : ℝ) + 2 * s)
  let a : ℝ := near * upper * R ^ (-2 * s)
  let b : ℝ := upper * (4 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (-2 * s) * Q
  let V : ℝ := (volume : Measure (Space d)).real N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hupp : 0 ≤ upper := hlower.le.trans hupper
  have hnear : 0 ≤ near := by
    have hgap : 0 < 2 - 2 * s := by linarith
    dsimp [near]
    positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨η, a * V / (lower / 2), b * V / (lower / 2), hη, hcompact,
    hsupport.trans (ball_subset_ball (by linarith)), by positivity, by positivity, ?_⟩
  intro K₀ hK u δ hu hδ hweighted
  let v : Space d → ℝ := fun x => levelPositivePart δ (u x)
  let w : Space d → ℝ := fun x => η x * v x
  have htail := tail_le_explicit_weightedTailNorm hd hs0 u x₀ R hR
  have htailFinite : tail s R x₀ (fun z => u z.2) 0 < ⊤ :=
    htail.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hweighted)
  have hlip' : LipschitzWith (Real.toNNReal (C / (2 * R - R))) η := by
    have heq : Cχ / ((R + 2 * R) / 2 - R) = C / (2 * R - R) := by
      rw [show (R + 2 * R) / 2 - R = R / 2 by ring, show 2 * R - R = R by ring]
      dsimp [C]
      field_simp [hR.ne']
    rw [← heq]
    exact hlip
  have hdata := givenCutoff_level_energy_lower_bound hd hs0 hs1 C hC x₀
    (2 * R) R (2 * R) (by positivity) (by linarith) (by linarith) le_rfl
    η hη hrange hone hsupport hlip' hlower hupper hK 0
    (fun z : SpaceTime d => u z.2) δ hδ
    (smooth_memLocalEnergy_ball hd hs0 hs1 x₀ (2 * R) (by positivity) u hu)
    hu.continuous.aemeasurable.restrict hweighted
    (by simpa only [show 2 * R / 2 = R by ring] using htailFinite)
  refine ⟨hdata.2.1, ?_⟩
  intro hpair M T hM hsup hT
  have htailReal : (tail s R x₀ (fun z => u z.2) 0).toReal ≤ Q * T := by
    have hfinite : ENNReal.ofReal Q * weightedTailNorm s u < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hweighted
    have h := ENNReal.toReal_mono hfinite.ne htail
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ] at h
    exact h.trans (mul_le_mul_of_nonneg_left hT hQ)
  have hvMeas : Measurable v :=
    ((levelPositivePart_lipschitz δ).continuous.comp hu.continuous).measurable
  have hvAbs : ∀ᵐ x ∂volume.restrict N, |v x| ≤ M := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet N)] with x hx
    exact (levelPositivePart_abs_le_abs δ (u x) hδ).trans (hsup x hx)
  have hvSq : ∀ᵐ x ∂volume.restrict N, v x ^ 2 ≤ M ^ 2 := by
    filter_upwards [hvAbs] with x hx
    rw [← sq_abs (v x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hconst (c : ℝ) : IntegrableOn (fun _ : Space d => c) N :=
    integrableOn_const measure_ball_lt_top.ne
  have hmass : (∫ x in N, |v x|) ≤ V * M := by
    have hvAbsMeas : Measurable (fun x => |v x|) := by
      simpa only [Real.norm_eq_abs] using hvMeas.norm
    have hi := (hconst M).mono' hvAbsMeas.aestronglyMeasurable (by
      simpa only [Real.norm_eq_abs, abs_abs] using hvAbs)
    simpa only [setIntegral_const, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul, V] using
      integral_mono_ae hi (hconst M) hvAbs
  have hsquare : (∫ x in N, v x ^ 2) ≤ V * M ^ 2 := by
    have hi := (hconst (M ^ 2)).mono' (hvMeas.pow_const 2).aestronglyMeasurable (by
      filter_upwards [hvSq] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (v x))] using hx)
    simpa only [setIntegral_const, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul, V] using
      integral_mono_ae hi (hconst (M ^ 2)) hvSq
  have hvEq : v =ᵐ[volume.restrict (ball x₀ R)] w := by
    apply ae_restrict_of_forall_mem measurableSet_ball
    intro x hx
    change v x = η x * v x
    rw [hone x (ball_subset_closedBall hx), one_mul]
  have hreg : fractionalEnergy s (ball x₀ R) (ball x₀ R) v ≤
      fractionalEnergy s univ univ w :=
    (fractionalEnergy_congr_ae_restrict s _ _ hvEq).le.trans
      (fractionalEnergy_mono s w (subset_univ _) (subset_univ _))
  have hwfinite : fractionalEnergy s univ univ w < ⊤ := hdata.1.2
  have hregReal := ENNReal.toReal_mono hwfinite.ne hreg
  have hratio : (2 * (2 * R)) / R = 4 := by
    field_simp [hR.ne']
    ring
  have hcoercive :
      (lower / 2) * (fractionalEnergy s univ univ w).toReal -
        a * (∫ x in N, v x ^ 2) -
        upper * (4 : ℝ) ^ ((d : ℝ) + 2 * s) * (∫ x in N, |v x|) *
          (R ^ (-2 * s) * (tail s R x₀ (fun z => u z.2) 0).toReal) ≤ 0 := by
    have hl := hdata.2.2.2.2.trans hpair
    simpa only [near, a, N, v, w, show 2 * R - R = R by ring, hratio,
      show 2 * R / 2 = R by ring] using hl
  have hfar :
      upper * (4 : ℝ) ^ ((d : ℝ) + 2 * s) * (∫ x in N, |v x|) *
          (R ^ (-2 * s) * (tail s R x₀ (fun z => u z.2) 0).toReal) ≤
        b * V * M * T := by
    have hcoef : 0 ≤ upper * (4 : ℝ) ^ ((d : ℝ) + 2 * s) := by positivity
    have hpow : 0 ≤ R ^ (-2 * s) := Real.rpow_nonneg hR.le _
    have hfirst := mul_le_mul_of_nonneg_left hmass hcoef
    have hsecond := mul_le_mul_of_nonneg_left htailReal hpow
    have h := mul_le_mul hfirst hsecond
      (mul_nonneg hpow ENNReal.toReal_nonneg) (mul_nonneg hcoef (mul_nonneg hV hM))
    exact h.trans_eq (by dsimp [b]; ring)
  have hscaled : (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal *
      (lower / 2) ≤ a * V * M ^ 2 + b * V * M * T := by
    have hfirst := mul_le_mul_of_nonneg_left hregReal (by positivity : 0 ≤ lower / 2)
    have hsecond := mul_le_mul_of_nonneg_left hsquare ha
    rw [mul_comm]
    rw [← mul_assoc a V (M ^ 2)] at hsecond
    linarith only [hfirst, hsecond, hfar, hcoercive]
  have hreal := (le_div_iff₀ (by positivity : 0 < lower / 2)).2 hscaled
  rw [← ENNReal.ofReal_toReal (hreg.trans_lt hwfinite).ne]
  apply ENNReal.ofReal_le_ofReal
  exact hreal.trans_eq (by ring)

/-- A strict level dominates the profile on the portion of the cutoff support
outside the test domain. This places the *closed* support of the test inside
that domain, including when it is a translated open halfspace. -/
theorem tsupport_squared_cutoff_level_subset
    (η u : Space d → ℝ) (hu : Continuous u) (δ : ℝ) (Ω : Set (Space d))
    (hsmall : ∀ x ∈ tsupport η, x ∉ Ω → u x < δ) :
    tsupport (fun x => η x ^ 2 * levelPositivePart δ (u x)) ⊆ Ω := by
  have hclosed : IsClosed (tsupport η ∩ {x | δ ≤ u x}) :=
    (isClosed_tsupport η).inter (isClosed_le continuous_const hu)
  have hsub : Function.support (fun x => η x ^ 2 * levelPositivePart δ (u x)) ⊆
      tsupport η ∩ {x | δ ≤ u x} := by
    intro x hx
    have hne := Function.mem_support.mp hx
    refine ⟨subset_tsupport η (Function.mem_support.mpr ?_), ?_⟩
    · intro he
      apply hne
      simp [he]
    · change δ ≤ u x
      by_contra hlt
      apply hne
      simp only [levelPositivePart, max_eq_right (sub_nonpos.mpr (lt_of_not_ge hlt).le),
        mul_zero]
  intro x hx
  have hm := closure_minimal hsub hclosed hx
  by_contra hnot
  exact (not_lt_of_ge hm.2) (hsmall x hm.1 hnot)

private theorem energyForm_eq_zero_of_compact_distributional_test
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (u : Space d → ℝ) (hu : ContDiff ℝ ∞ u) (hutail : weightedTailNorm s u < ⊤)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (hpair : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∫ x : Space d, u x * (∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) = 0)
    (w : Space d → ℝ) (hw : MemHs s w)
    (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    energyForm (fun _ : ℝ => K₀) 0 u w = 0 := by
  obtain ⟨C, hC, _, hwC, hCΩ⟩ := exists_compact_closed_between hwc hΩ hwΩ
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.subset_ball_lt 0 (0 : Space d)
  let D := ball (0 : Space d) R
  let U := ball (0 : Space d) (R + 1)
  have hDU : closure D ⊆ U :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hsub : D ⊆ U := subset_closure.trans hDU
  have hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : dist x 0 < R := hx
    have hy' : R + 1 ≤ dist y 0 := le_of_not_gt hy
    have ht := dist_triangle y x (0 : Space d)
    rw [dist_comm y x, dist_eq_norm x y] at ht
    linarith only [hx', hy', ht]
  have huLocal (L : ℝ) (hL : 0 < L) :
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u :=
    smooth_memLocalEnergy_ball hd hs0 hs1 0 L hL u hu
  have huBig := huLocal (R + 1) (by linarith)
  have huDU : MemLocalEnergy s D U u :=
    ⟨huBig.1, huBig.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      (fractionalEnergy_mono s u hsub Subset.rfl).trans_lt huBig.2.2⟩
  have hzero (f : Space d → ℝ) (hf : tsupport f ⊆ D) :
      ∀ᵐ x ∂volume.restrict Dᶜ, f x = 0 := by
    apply ae_restrict_of_forall_mem measurableSet_ball.compl
    intro x hx
    by_contra hn
    exact hx (hf (subset_tsupport f (Function.mem_support.mpr hn)))
  obtain ⟨⟨ε, hε, hsmall⟩, hconv⟩ :=
    hsMollify_compact_approximation_in_compact hd hs0 hs1 w hw hwc C hC hwC
  let r : ℕ → ℝ := fun n => ε / ((n : ℝ) + 2)
  have hr (n : ℕ) : 0 < r n := div_pos hε (by positivity)
  have hrlt (n : ℕ) : r n < ε := by
    dsimp [r]
    rw [div_lt_iff₀ (by positivity)]
    have hp : 0 < ε * ((n : ℝ) + 1) := by positivity
    nlinarith only [hp]
  let wₙ : ℕ → Space d → ℝ := fun n => hsMollify (r n) (hr n) w
  have hprops (n : ℕ) := hsmall (r n) (hr n) (hrlt n)
  have hmem (n : ℕ) : MemHs s (wₙ n) := (hprops n).1
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hrzero : Tendsto r atTop (𝓝 (0 : ℝ)) :=
    Filter.Tendsto.const_div_atTop hden ε
  have hrwithin : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrzero, Filter.Eventually.of_forall hr⟩
  have hHs : Tendsto (fun n => Hs.ofMemHs s (wₙ n) (hmem n)) atTop
      (𝓝 (Hs.ofMemHs s w hw)) := by
    apply (hconv.comp hrwithin).congr'
    exact Filter.Eventually.of_forall fun n => by
      change hsMollifyCompactAtHs hd hs0 hs1 w hw hwc (r n) =
        Hs.ofMemHs s (wₙ n) (hmem n)
      simp only [hsMollifyCompactAtHs, dite_eq_left (hr n), wₙ]
  have hpairConv := localEnergy_testPair_tendsto hd hs0 hK hlower hupper 0 D U
    isBounded_ball measurableSet_ball measurableSet_ball hDU 1 zero_lt_one hsep
    u huDU hu.continuous.aemeasurable.restrict hutail atTop wₙ w hmem hw
    (fun n => hzero (wₙ n) ((hprops n).2.2.2.trans hCR))
    (hzero w ((hwC.trans interior_subset).trans hCR)) hHs
  apply Set.mem_singleton_iff.mp
  apply (isClosed_singleton (x := (0 : ℝ))).mem_of_tendsto hpairConv
  apply Filter.Eventually.of_forall
  intro n
  apply Set.mem_singleton_iff.mpr
  have hn := hprops n
  have hident := (natural_energyForm_eq_half_smooth_operator_pairing hd hs0 hs1
    hlower hupper K₀ hK htrans u hu.continuous huLocal hutail
    (wₙ n) hn.2.1 hn.2.2.1).2
  rw [hpair (wₙ n) hn.2.1 hn.2.2.1 (hn.2.2.2.trans hCΩ), mul_zero] at hident
  exact hident

/-- Fatou for both signs of a moving level. Pointwise convergence suffices
here, so locally uniform convergence is more than enough. -/
theorem memLocalEnergy_ball_of_eventual_signed_level_energy_bound
    (s : ℝ) (x₀ : Space d) (R : ℝ)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ) (δ : ℕ → ℝ)
    (hu : ∀ n, Continuous (u n)) (hv : Continuous v)
    (hconv : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hδ : Tendsto δ atTop (𝓝 0))
    (B : ℝ≥0∞) (hB : B < ⊤)
    (henergy : ∀ᶠ n in atTop,
      fractionalEnergy s (ball x₀ R) (ball x₀ R)
          (fun x => levelPositivePart (δ n) (u n x)) ≤ B ∧
      fractionalEnergy s (ball x₀ R) (ball x₀ R)
          (fun x => levelPositivePart (δ n) (-u n x)) ≤ B) :
    MemLocalEnergy s (ball x₀ R) (ball x₀ R) v ∧
      fractionalEnergy s (ball x₀ R) (ball x₀ R) v ≤ 2 * B + 2 * B := by
  let E := ball x₀ R
  let p : Space d → ℝ := fun x => levelPositivePart 0 (v x)
  let m : Space d → ℝ := fun x => levelPositivePart 0 (-v x)
  have hp : Continuous p := (levelPositivePart_lipschitz 0).continuous.comp hv
  have hm : Continuous m := (levelPositivePart_lipschitz 0).continuous.comp hv.neg
  have hlevel (a : ℕ → ℝ) (b : ℝ) (h : Tendsto a atTop (𝓝 b)) :
      Tendsto (fun n => levelPositivePart (δ n) (a n)) atTop
        (𝓝 (levelPositivePart 0 b)) := by
    simpa only [levelPositivePart] using
      (h.sub hδ).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hpBound := (memLocalEnergy_ball_of_continuous_limit_of_eventual_energy_bound
    s x₀ R (fun n x => levelPositivePart (δ n) (u n x)) p
    (fun n => ((levelPositivePart_lipschitz (δ n)).continuous.comp (hu n)).aemeasurable)
    hp (Filter.Eventually.of_forall fun x => hlevel _ _ (hconv x)) B hB
    (henergy.mono fun _ h => h.1)).2
  have hmBound := (memLocalEnergy_ball_of_continuous_limit_of_eventual_energy_bound
    s x₀ R (fun n x => levelPositivePart (δ n) (-u n x)) m
    (fun n => ((levelPositivePart_lipschitz (δ n)).continuous.comp (hu n).neg).aemeasurable)
    hm (Filter.Eventually.of_forall fun x => hlevel _ _ (hconv x).neg) B hB
    (henergy.mono fun _ h => h.2)).2
  have hvEq : (fun x => p x + (-1) * m x) = v := by
    funext x
    by_cases hx : 0 ≤ v x
    · simp only [p, m, levelPositivePart, sub_zero, max_eq_left hx,
        max_eq_right (neg_nonpos.mpr hx), mul_zero, add_zero]
    · have hx' := le_of_not_ge hx
      simp only [p, m, levelPositivePart, sub_zero, max_eq_right hx',
        max_eq_left (neg_nonneg.mpr hx'), neg_one_mul, neg_neg, zero_add]
  have hmEq : fractionalEnergy s E E (fun x => (-1) * m x) =
      fractionalEnergy s E E m := by
    simpa only [neg_one_sq, ENNReal.ofReal_one, one_mul] using
      fractionalEnergy_smul s (-1) E E m
  have hsum := fractionalEnergy_add_le s E E (w := fun x => (-1) * m x) hp.measurable
  rw [hvEq, hmEq] at hsum
  have hbound : fractionalEnergy s E E v ≤ 2 * B + 2 * B := by
    apply hsum.trans
    gcongr
  have hfinite : (2 : ℝ≥0∞) * B < ⊤ := ENNReal.mul_lt_top (by norm_num) hB
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict E) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hv.continuousOn
  have hL2 : MemLp v 2 (volume.restrict E) := by
    apply MemLp.of_bound hv.aemeasurable.aestronglyMeasurable.restrict M
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet E)] with x hx
    exact hM x (ball_subset_closedBall hx)
  exact ⟨⟨hv.aemeasurable.restrict, hL2,
    hbound.trans_lt (ENNReal.add_lt_top.mpr ⟨hfinite, hfinite⟩)⟩, hbound⟩

/-- Regional energy recovery across the boundary from smooth regularizations.
The harmonic pairing is imposed on signed smooth tests in the open region
`inner x ν > ε n`. The strict layer bound makes each squared-cutoff level test
admissible in that same region. -/
theorem memLocalEnergy_ball_of_smooth_halfspace_level_pairings
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ) (ε δ : ℕ → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hv : Continuous v)
    (hconv : TendstoLocallyUniformly u v atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (T : ℝ)
    (htail : ∀ᶠ n in atTop, weightedTailNorm s (u n) < ⊤ ∧
      (weightedTailNorm s (u n)).toReal ≤ T)
    (hdata : ∀ᶠ n in atTop, 0 ≤ δ n ∧
      (∀ x ∈ ball x₀ (2 * R), inner ℝ x ν ≤ ε n → |u n x| < δ n) ∧
      (∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x | ε n < inner ℝ x ν} →
        (∫ x : Space d, u n x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) = 0)) :
    MemLocalEnergy s (ball x₀ R) (ball x₀ R) v := by
  obtain ⟨η, A, B, _, hηc, hηsupp, _, _, hestimate⟩ :=
    exists_spatial_cutoff_level_energy_bound hd hs0 hs1 hlower hupper x₀ R hR
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (2 * R)).exists_bound_of_continuousOn
    hv.continuousOn
  let M := max C 0 + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcompact : TendstoUniformlyOn u v atTop (closedBall x₀ (2 * R)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall x₀ (2 * R))).mp hconv.tendstoLocallyUniformlyOn
  have hsup : ∀ᶠ n in atTop, ∀ x ∈ ball x₀ (2 * R), |u n x| ≤ M := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcompact 1 zero_lt_one] with n hn
    intro x hx
    have hxc := ball_subset_closedBall hx
    have hdif : |u n x - v x| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hn x hxc
    have hvb : |v x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hxc
    calc
      |u n x| = |(u n x - v x) + v x| := by rw [sub_add_cancel]
      _ ≤ |u n x - v x| + |v x| := abs_add_le _ _
      _ ≤ 1 + C := add_le_add hdif.le hvb
      _ ≤ M := by dsimp [M]; linarith [le_max_left C 0]
  have hpoint (x : Space d) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    (hconv.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (mem_univ x)
  let budget := ENNReal.ofReal (A * M ^ 2 + B * M * T)
  refine (memLocalEnergy_ball_of_eventual_signed_level_energy_bound s x₀ R
    u v δ (fun n => (hu n).continuous) hv hpoint hδ budget ENNReal.ofReal_lt_top ?_).1
  filter_upwards [htail, hdata, hsup] with n htn hdn hsn
  let Ω : Set (Space d) := {x | ε n < inner ℝ x ν}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hnegTail : weightedTailNorm s (fun x => -u n x) = weightedTailNorm s (u n) := by
    simp only [weightedTailNorm, abs_neg]
  have htest (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
      (hfn : ∀ x, |f x| = |u n x|)
      (hft : weightedTailNorm s f = weightedTailNorm s (u n))
      (hpair : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ω →
        (∫ x : Space d, f x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) = 0) :
      fractionalEnergy s (ball x₀ R) (ball x₀ R)
        (fun x => levelPositivePart (δ n) (f x)) ≤ budget := by
    let w : Space d → ℝ := fun x => η x ^ 2 * levelPositivePart (δ n) (f x)
    have hwt : weightedTailNorm s f < ⊤ := by
      rw [hft]
      exact htn.1
    have hbound := hestimate K₀ hK f (δ n) hf hdn.1 hwt
    have hsupport : tsupport w ⊆ tsupport η := by
      apply closure_minimal _ (isClosed_tsupport η)
      intro x hx
      refine subset_tsupport η (Function.mem_support.mpr ?_)
      intro he
      exact (Function.mem_support.mp hx) (by simp [w, he])
    have hwc : HasCompactSupport w := hηc.of_isClosed_subset (isClosed_tsupport _) hsupport
    have hwΩ : tsupport w ⊆ Ω := by
      apply tsupport_squared_cutoff_level_subset η f hf.continuous (δ n) Ω
      intro x hx hxΩ
      have hx' : inner ℝ x ν ≤ ε n := le_of_not_gt hxΩ
      apply (le_abs_self (f x)).trans_lt
      rw [hfn x]
      exact hdn.2.1 x (hηsupp hx) hx'
    have hzero := energyForm_eq_zero_of_compact_distributional_test
      hd hs0 hs1 hlower hupper K₀ hK htrans f hf hwt Ω hΩ hpair w hbound.1 hwc hwΩ
    exact hbound.2 hzero.le M T hM
      (fun x hx => by rw [hfn x]; exact hsn x hx) (by rw [hft]; exact htn.2)
  refine ⟨htest (u n) (hu n) (fun _ => rfl) rfl hdn.2.2, ?_⟩
  apply htest (fun x => -u n x) (hu n).neg (fun x => abs_neg (u n x)) hnegTail
  intro φ hφ hφc hφΩ
  simp only [neg_mul, integral_neg, hdn.2.2 φ hφ hφc hφΩ, neg_zero]

/-- Local uniform convergence to a continuous zero-exterior profile produces
strict moving levels on each closed ball, even when the approximants need
only be harmonic above a shrinking translated hyperplane. -/
theorem exists_vanishing_levels_of_locally_uniform_halfspace_limit
    (ν x₀ : Space d) (R : ℝ) (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hu : ∀ n, Continuous (u n)) (hv : Continuous v)
    (hconv : TendstoLocallyUniformly u v atTop)
    (hzero : ∀ x, inner ℝ x ν ≤ 0 → v x = 0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n, 0 < δ n ∧
        ∀ x ∈ closedBall x₀ R, inner ℝ x ν ≤ ε n → |u n x| < δ n := by
  let K := closedBall x₀ R
  let q : Space d → ℝ := fun x => inner ℝ x ν
  have hq : Continuous q := continuous_id.inner continuous_const
  have hK : IsCompact K := isCompact_closedBall x₀ R
  have hcompact : TendstoUniformlyOn u v atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      hconv.tendstoLocallyUniformlyOn
  let S (n : ℕ) : Set ℝ := insert 0 ((fun x => |u n x|) '' (K ∩ {x | q x ≤ ε n}))
  have hbdd (n : ℕ) : BddAbove (S n) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu n).continuousOn
    refine ⟨max M 0, ?_⟩
    intro a ha
    rcases mem_insert_iff.mp ha with rfl | ⟨x, hx, rfl⟩
    · exact le_max_right _ _
    · have hbound : |u n x| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM x hx.1
      exact hbound.trans (le_max_left _ _)
  let m : ℕ → ℝ := fun n => sSup (S n)
  have hm (n : ℕ) : 0 ≤ m n := le_csSup (hbdd n) (mem_insert _ _)
  have hmlim : Tendsto m atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall
      (fun n => ha.trans_le (hm n)), ?_⟩
    intro a ha
    let P := K ∩ {x | a / 4 ≤ |v x|}
    have hP : IsCompact P := hK.inter_right (isClosed_le continuous_const hv.abs)
    have hpositive : ∀ x ∈ P, 0 < q x := by
      intro x hx
      by_contra hn
      have hzx := hzero x (le_of_not_gt hn)
      have hs : a / 4 ≤ |v x| := hx.2
      rw [hzx, abs_zero] at hs
      linarith
    obtain ⟨b, hb, hbP⟩ := hP.exists_forall_le' hq.continuousOn hpositive
    filter_upwards [hε.eventually (gt_mem_nhds hb),
      Metric.tendstoUniformlyOn_iff.mp hcompact (a / 4) (by positivity)]
      with n hn hclose
    suffices hle : m n ≤ a / 2 by linarith
    apply csSup_le ⟨0, mem_insert _ _⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨x, hx, rfl⟩
    · positivity
    have hxP : x ∉ P := fun h => (not_lt_of_ge (hbP x h)) (hx.2.trans_lt hn)
    have hxSmall : |v x| < a / 4 := lt_of_not_ge fun hh => hxP ⟨hx.1, hh⟩
    have hxClose : |u n x - v x| < a / 4 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hclose x hx.1
    have hxTri : |u n x| ≤ |u n x - v x| + |v x| := by
      simpa only [sub_add_cancel] using abs_add_le (u n x - v x) (v x)
    linarith
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hrlim : Tendsto r atTop (𝓝 0) := Filter.Tendsto.const_div_atTop hden 1
  refine ⟨fun n => m n + r n, by simpa only [zero_add] using hmlim.add hrlim, ?_⟩
  intro n
  refine ⟨add_pos_of_nonneg_of_pos (hm n) (hr n), ?_⟩
  intro x hx hqx
  have hxm : |u n x| ≤ m n :=
    le_csSup (hbdd n) (mem_insert_of_mem _ (mem_image_of_mem _ ⟨hx, hqx⟩))
  exact hxm.trans_lt (lt_add_of_pos_right _ (hr n))

/-- The signed harmonic regularizations and their tail budget recover the
regional carrier of the continuous zero-exterior limit on every ball. -/
theorem memLocalEnergy_of_smooth_halfspace_regularizations
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hv : Continuous v)
    (hconv : TendstoLocallyUniformly u v atTop)
    (hzero : ∀ x, inner ℝ x ν ≤ 0 → v x = 0)
    (T : ℝ)
    (htail : ∀ᶠ n in atTop, weightedTailNorm s (u n) < ⊤ ∧
      (weightedTailNorm s (u n)).toReal ≤ T)
    (hpair : ∀ᶠ n in atTop,
      ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x | ε n < inner ℝ x ν} →
        (∫ x : Space d, u n x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) = 0) :
    ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      MemLocalEnergy s (ball x₀ R) (ball x₀ R) v := by
  intro x₀ R hR
  obtain ⟨δ, hδ, hlevel⟩ := exists_vanishing_levels_of_locally_uniform_halfspace_limit
    ν x₀ (2 * R) u v ε hε (fun n => (hu n).continuous) hv hconv hzero
  apply memLocalEnergy_ball_of_smooth_halfspace_level_pairings
    hd hs0 hs1 hlower hupper K₀ hK htrans ν x₀ R hR u v ε δ hu hv hconv hδ T htail
  filter_upwards [hpair] with n hn
  exact ⟨(hlevel n).1.le, fun x hx => (hlevel n).2 x (ball_subset_closedBall hx), hn⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
