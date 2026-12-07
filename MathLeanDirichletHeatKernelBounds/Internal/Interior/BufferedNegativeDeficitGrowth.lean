/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnforcedTruncatedMixedBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeLevelDensity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedMixedCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Buffered negative-deficit growth with a quadratic spatial-loss cost.
The cutoff and its actual closed PDE identity come from the narrow split.
Spatial coercivity is reapplied to that same cutoff with the whole parent
ball as the outer regional domain. Its far ratio is uniformly bounded.
Only the known original form is integrated; the larger-split energy and
mixed terms are used pointwise and dropped by nonnegativity. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem bufferedDeficit_alpha_cost (alpha A e : ℝ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hA : 0 ≤ A) (he : 0 ≤ e)
    (h : e ≤ A / alpha) :
    e ^ 2 + 1 ≤ (A ^ 2 + 1) * alpha ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_two]
  apply (le_mul_inv_iff₀ (sq_pos_of_pos ha)).2
  have hm : e * alpha ≤ A := (le_div_iff₀ ha).1 h
  have hs : (e * alpha) ^ 2 ≤ A ^ 2 :=
    (sq_le_sq₀ (mul_nonneg he ha.le) hA).2 hm
  have has : alpha ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ ha.le zero_le_one).2 ha1
  calc
    (e ^ 2 + 1) * alpha ^ 2 = (e * alpha) ^ 2 + alpha ^ 2 := by ring
    _ ≤ A ^ 2 + 1 := by simpa only [one_pow] using add_le_add hs has

private theorem bufferedDeficit_rate_bound (d : ℕ)
    (s alpha R e A radial Lambda Ctail gap : ℝ)
    (hs : 0 < s) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hR : 0 < R)
    (he : 0 ≤ e) (hA : 0 ≤ A) (hrad : 0 ≤ radial)
    (hLambda : 0 ≤ Lambda) (htail : 0 ≤ Ctail)
    (heA : e ≤ A / alpha) (hgap : R / 2 ≤ gap)
    (hratio : 3 * R / gap ≤ 6) :
    (e ^ 2 + 1) * radial * Lambda * gap ^ (-2 * s) +
        Lambda * (3 * R / gap) ^ ((d : ℝ) + 2 * s) *
          (((3 * R / 2) / 2) ^ (-2 * s) * (1 + Ctail)) ≤
      ((A ^ 2 + 1) * radial * Lambda * (2 : ℝ) ^ (2 * s) +
        Lambda * (6 : ℝ) ^ ((d : ℝ) + 2 * s) *
          (3 / 4 : ℝ) ^ (-2 * s) * (1 + Ctail)) *
        alpha ^ (-2 : ℝ) * R ^ (-2 * s) := by
  have hg : 0 < gap := (half_pos hR).trans_le hgap
  have hneg : -2 * s = -(2 * s) := by ring
  have hpow : gap ^ (-2 * s) ≤ (2 : ℝ) ^ (2 * s) * R ^ (-2 * s) := by
    have hle := Real.rpow_le_rpow_of_nonpos (half_pos hR) hgap
      (show -2 * s ≤ 0 by linarith only [hs])
    have heq : (R / 2) ^ (-2 * s) = (2 : ℝ) ^ (2 * s) * R ^ (-2 * s) := by
      rw [Real.div_rpow hR.le (by norm_num), hneg,
        Real.rpow_neg hR.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      ring
    exact hle.trans_eq heq
  have hparent : ((3 * R / 2) / 2) ^ (-2 * s) =
      (3 / 4 : ℝ) ^ (-2 * s) * R ^ (-2 * s) := by
    rw [show (3 * R / 2) / 2 = (3 / 4 : ℝ) * R by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) hR.le]
  have hm : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hratio0 : 0 ≤ 3 * R / gap := div_nonneg (by positivity) hg.le
  have hratioPow := Real.rpow_le_rpow hratio0 hratio hm
  have hacost := bufferedDeficit_alpha_cost alpha A e ha ha1 hA he heA
  have haPow0 : 0 ≤ alpha ^ (-2 : ℝ) := Real.rpow_nonneg ha.le _
  have haPow1 : 1 ≤ alpha ^ (-2 : ℝ) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos ha ha1 (by norm_num : (-2 : ℝ) ≤ 0)
  have hRpow0 : 0 ≤ R ^ (-2 * s) := Real.rpow_nonneg hR.le _
  have htail0 : 0 ≤ 1 + Ctail := add_nonneg zero_le_one htail
  have hnear : (e ^ 2 + 1) * radial * Lambda * gap ^ (-2 * s) ≤
      ((A ^ 2 + 1) * radial * Lambda * (2 : ℝ) ^ (2 * s)) *
        alpha ^ (-2 : ℝ) * R ^ (-2 * s) := by
    calc
      _ ≤ (((A ^ 2 + 1) * alpha ^ (-2 : ℝ)) * radial * Lambda) *
          ((2 : ℝ) ^ (2 * s) * R ^ (-2 * s)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hacost hrad) hLambda)
          hpow (Real.rpow_nonneg hg.le _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) haPow0) hrad) hLambda)
      _ = _ := by ring
  let F : ℝ := Lambda * (6 : ℝ) ^ ((d : ℝ) + 2 * s) *
    (3 / 4 : ℝ) ^ (-2 * s) * (1 + Ctail)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hfar : Lambda * (3 * R / gap) ^ ((d : ℝ) + 2 * s) *
      (((3 * R / 2) / 2) ^ (-2 * s) * (1 + Ctail)) ≤
        F * alpha ^ (-2 : ℝ) * R ^ (-2 * s) := by
    calc
      _ ≤ Lambda * (6 : ℝ) ^ ((d : ℝ) + 2 * s) *
          (((3 * R / 2) / 2) ^ (-2 * s) * (1 + Ctail)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratioPow hLambda)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) htail0)
      _ = F * R ^ (-2 * s) := by rw [hparent]; dsimp only [F]; ring
      _ ≤ (F * alpha ^ (-2 : ℝ)) * R ^ (-2 * s) :=
        mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left haPow1 hF) hRpow0
  have hsum := add_le_add hnear hfar
  dsimp only [F] at hsum
  exact hsum.trans_eq (by ring)

private theorem bufferedDeficit_drop_left (L f n t : ℝ)
    (hL : 0 ≤ L) (h : L ≤ f + n + t) : -f ≤ n + t := by
  linarith only [hL, h]

private theorem bufferedDeficit_integral_upper {a b c e : ℝ}
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e)
    (f : ℝ → ℝ) (hf : Integrable f (volume.restrict (Ioo a b)))
    (D : ℝ) (hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), f t ≤ D) :
    (∫ t in c..e, f t) ≤ (e - c) * D := by
  have hsub : Ioo c e ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  let : IsFiniteMeasure (volume.restrict (Ioo c e)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hfOn : IntegrableOn f (Ioo a b) volume := hf
  have hi := integral_mono_ae (hfOn.mono_set hsub) (integrable_const D)
    (ae_restrict_of_ae_restrict_of_subset hsub hbound)
  have hi' : (∫ t in c..e, f t) ≤ ∫ _ in c..e, D := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using hi
  exact hi'.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])

private theorem bufferedDeficit_geometry {d : ℕ} (hd : 0 < d)
    {s alpha R Cchi Ctail radial Lambda : ℝ}
    (hs0 : 0 < s) (halpha : 0 < alpha) (halpha1 : alpha ≤ 1) (hR : 0 < R)
    (hCchi : 0 ≤ Cchi) (hCtail : 0 ≤ Ctail) (hrad : 0 ≤ radial) (hLambda0 : 0 ≤ Lambda)
    (x₀ : Space d) :
    let beta := 1 - alpha / (4 * (d : ℝ))
    let gamma := (4 - beta) / 3
    let Parent := 3 * R / 2
    let rho := beta * R
    let sigma := gamma * R
    let theta := (rho + 3 * sigma) / 4
    let gap := Parent - rho
    let Ceff := Cchi * gap / (sigma - rho)
    let A0 := 3 * (d : ℝ) * Cchi
    let K0 := (A0 ^ 2 + 1) * radial * Lambda * (2 : ℝ) ^ (2 * s) +
      Lambda * (6 : ℝ) ^ ((d : ℝ) + 2 * s) * (3 / 4 : ℝ) ^ (-2 * s) * (1 + Ctail)
    let Vratio := (3 / 2 : ℝ) ^ d
    0 < Parent ∧ Parent / 2 ≤ rho ∧ rho < sigma ∧ sigma ≤ Parent ∧ theta = R ∧
    0 < gap ∧ 0 ≤ Ceff ∧ Ceff / (Parent - rho) = Cchi / (sigma - rho) ∧
    ((Ceff ^ 2 + 1) * radial * Lambda * gap ^ (-2 * s) +
        Lambda * (2 * Parent / gap) ^ ((d : ℝ) + 2 * s) *
          ((Parent / 2) ^ (-2 * s) * (1 + Ctail)) ≤ K0 * alpha ^ (-2 : ℝ) * R ^ (-2 * s)) ∧
    (volume : Measure (Space d)).real (Metric.ball x₀ Parent) =
      Vratio * (volume : Measure (Space d)).real (Metric.ball x₀ R) := by
  intro beta gamma Parent rho sigma theta gap Ceff A0 K0 Vratio
  have hA0 : 0 ≤ A0 := by dsimp only [A0]; positivity
  have hdreal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1 ≤ (d : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hfrac : alpha / (4 * (d : ℝ)) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (d : ℝ))).2
    nlinarith only [halpha1, hd1]
  have hbeta0 : (3 / 4 : ℝ) ≤ beta := by dsimp only [beta]; linarith only [hfrac]
  have hbeta1 : beta < 1 := by
    dsimp only [beta]
    exact sub_lt_self _ (div_pos halpha (by positivity))
  have hrhoR : rho < R := by
    have hm := mul_lt_mul_of_pos_right hbeta1 hR
    simpa only [rho, one_mul] using hm
  have hParent : 0 < Parent := by dsimp only [Parent]; positivity
  have hhalf : Parent / 2 ≤ rho := by
    have hm := mul_le_mul_of_nonneg_right hbeta0 hR.le
    dsimp only [rho, Parent]
    linarith only [hm]
  have hsigParent : sigma ≤ Parent := by
    have hg : gamma ≤ (3 / 2 : ℝ) := by dsimp only [gamma]; linarith only [hbeta0]
    have hm := mul_le_mul_of_nonneg_right hg hR.le
    dsimp only [sigma, Parent]
    linarith only [hm]
  have hgapN : sigma - rho = alpha * R / (3 * (d : ℝ)) := by
    dsimp only [sigma, rho, gamma, beta]
    field_simp [hdreal.ne']
    ring
  have hgapN0 : 0 < sigma - rho := by rw [hgapN]; positivity
  have hrs : rho < sigma := sub_pos.mp hgapN0
  have htheta : theta = R := by dsimp only [theta, rho, sigma, gamma]; ring
  have hgapLower : R / 2 ≤ gap := by dsimp only [gap, Parent]; linarith only [hrhoR]
  have hgap0 : 0 < gap := (half_pos hR).trans_le hgapLower
  have hgapUpper : gap ≤ R := by
    have hRho0 : R / 2 ≤ rho := by
      have hp : R / 2 ≤ Parent / 2 := by dsimp only [Parent]; linarith only [hR]
      exact hp.trans hhalf
    dsimp only [gap, Parent]
    linarith only [hRho0]
  have hratio : 3 * R / gap ≤ 6 := by
    apply (div_le_iff₀ hgap0).2
    linarith only [hgapLower]
  have hCeff : 0 ≤ Ceff := div_nonneg (mul_nonneg hCchi hgap0.le) hgapN0.le
  have hCeffBound : Ceff ≤ A0 / alpha := by
    apply (div_le_iff₀ hgapN0).2
    change Cchi * gap ≤ A0 / alpha * (sigma - rho)
    calc
      _ ≤ Cchi * R := mul_le_mul_of_nonneg_left hgapUpper hCchi
      _ = _ := by rw [hgapN]; dsimp only [A0]; field_simp [halpha.ne', hdreal.ne']
  have hEffectiveQuotient : Ceff / (Parent - rho) = Cchi / (sigma - rho) := by
    change (Cchi * gap / (sigma - rho)) / gap = Cchi / (sigma - rho)
    field_simp [hgapN0.ne', hgap0.ne']
  have hRate :
      (Ceff ^ 2 + 1) * radial * Lambda * gap ^ (-2 * s) +
        Lambda * (2 * Parent / gap) ^ ((d : ℝ) + 2 * s) *
          ((Parent / 2) ^ (-2 * s) * (1 + Ctail)) ≤
        K0 * alpha ^ (-2 : ℝ) * R ^ (-2 * s) := by
    have hnum : 2 * Parent = 3 * R := by dsimp only [Parent]; ring
    rw [hnum]
    exact bufferedDeficit_rate_bound d s alpha R Ceff A0 radial Lambda Ctail gap
      hs0 halpha halpha1 hR hCeff hA0 hrad hLambda0 hCtail hCeffBound hgapLower hratio
  have hVolParent : (volume : Measure (Space d)).real (Metric.ball x₀ Parent) =
      Vratio * (volume : Measure (Space d)).real (Metric.ball x₀ R) := by
    rw [ball_volume_real_eq_radius_pow hd x₀ hParent,
      ball_volume_real_eq_radius_pow hd x₀ hR]
    dsimp only [Vratio]
    rw [show Parent = (3 / 2 : ℝ) * R by dsimp only [Parent]; ring, mul_pow]
    ring
  exact ⟨hParent, hhalf, hrs, hsigParent, htheta, hgap0, hCeff, hEffectiveQuotient,
    hRate, hVolParent⟩

private theorem bufferedDeficit_form_cost {d : ℕ} (hd : 0 < d)
    {s alpha R Parent rho M Ceff radial lambda Lambda Ctail K0 Vratio C a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (halpha : 0 < alpha) (hR : 0 < R)
    (hParent : 0 < Parent) (hhalf : Parent / 2 ≤ rho) (hgap0 : 0 < Parent - rho)
    (hCeff : 0 ≤ Ceff) (hrad : 0 ≤ radial) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hRadial : radial = (d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    (hCbound : Vratio * K0 ≤ C)
    (x₀ : Space d) (eta : Space d → ℝ) (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (hSupportLarge : tsupport eta ⊆ Metric.ball x₀ ((rho + Parent) / 2))
    (hLipLarge : LipschitzWith (Real.toNNReal (Ceff / (Parent - rho))) eta)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K) (negu : SpaceTime d → ℝ) :
    let I := Ioo a b
    let N := Metric.ball x₀ Parent
    let gap := Parent - rho
    let T := (1 + Ctail) * M
    let v := fun z => levelPositivePart (-M) (negu z)
    let rawForm := fun t => energyForm K t (fun x => negu (t, x)) (fun x => eta x ^ 2 * v (t, x))
    let mass := fun t => ∫ x in N, v (t, x) ^ 2
    let far := fun t => (∫ x in N, |v (t, x)|) *
      ((Parent / 2) ^ (-2 * s) * (tail s (Parent / 2) x₀ v t).toReal)
    let nearCoeff := (Ceff ^ 2 + 1) * radial * Lambda * gap ^ (-2 * s)
    let farCoeff := Lambda * (2 * Parent / gap) ^ ((d : ℝ) + 2 * s)
    let rateLarge := nearCoeff + farCoeff * ((Parent / 2) ^ (-2 * s) * (1 + Ctail))
    let Dcost := C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) * M ^ 2 *
      (volume : Measure (Space d)).real (Metric.ball x₀ R)
    IsWeakSolution s K I N negu 0 →
    rateLarge ≤ K0 * alpha ^ (-2 : ℝ) * R ^ (-2 * s) →
    (volume : Measure (Space d)).real N = Vratio *
      (volume : Measure (Space d)).real (Metric.ball x₀ R) →
    (∀ᵐ t ∂volume.restrict I,
      mass t ≤ M ^ 2 * (volume : Measure (Space d)).real N ∧
      far t ≤ M * (volume : Measure (Space d)).real N * ((Parent / 2) ^ (-2 * s) * T)) →
    ∀ᵐ t ∂volume.restrict I, -rawForm t ≤ Dcost := by
  intro I N gap T v rawForm mass far nearCoeff farCoeff rateLarge Dcost
    hNegWeak hRate hVolParent hDensityBounds
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hNear0 : 0 ≤ nearCoeff := by dsimp only [nearCoeff]; positivity
  have hFar0 : 0 ≤ farCoeff := by dsimp only [farCoeff]; positivity
  have hVol0 : 0 ≤ (volume : Measure (Space d)).real N := ENNReal.toReal_nonneg
  have hum : AEStronglyMeasurable negu (volume.restrict (I ×ˢ univ)) := hNegWeak.2.2.2.1
  have hNmeas : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hzeroN : negu =ᵐ[volume.restrict (I ×ˢ (N \ N))] 0 := by
    apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod (hNmeas.diff hNmeas))
    intro z hz
    exact (hz.2.2 hz.2.1).elim
  have regional := publicWeak_localZero_regionalData hd hs0 a b K N N negu (fun _ => 0)
    hNegWeak hNmeas hzeroN
  have hweighted : (∫⁻ t in I, weightedTailNorm s (fun x => negu (t, x))) < ∞ :=
    hNegWeak.2.2.2.2.2.2.2.2.1
  have sections := localEnergy_tail_ae s I N N negu hum regional.1 regional.2.1 hweighted
  filter_upwards [sections, regional.2.2, hDensityBounds] with t ht hlocal hdens
  have sharp := givenCutoff_arbitraryLevel_truncated_mixed_coercivity
    hd hs0 hs1 Ceff hCeff x₀ Parent rho Parent hParent hhalf
    (sub_pos.mp hgap0) le_rfl eta hsmooth hrange hone hSupportLarge hLipLarge
    hlambda hLambda hK t negu (-M) hlocal ht.1.aemeasurable.restrict ht.2.2.2
  rcases sharp with ⟨_, _, _, _, _hFinite, _, _, _, hbound⟩
  have hMixedNonneg : 0 ≤
      (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
        (∫ x in Metric.ball x₀ rho, levelPositivePart (-M) (negu (t, x))) *
        (∫ y in Metric.ball x₀ rho, negativePart (negu (t, y) - (-M))) := by
    apply mul_nonneg (mul_nonneg (div_nonneg hlambda.le ?_) ?_) ?_
    · exact Real.rpow_nonneg (by linarith only [hhalf, hParent]) _
    · exact integral_nonneg (fun _ => le_max_right _ _)
    · exact integral_nonneg (fun _ => le_max_right _ _)
  have hLeft0 : 0 ≤ (lambda / 2) *
      (fractionalEnergy s univ univ
        (fun x => eta x * levelPositivePart (-M) (negu (t, x)))).toReal +
      (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
        (∫ x in Metric.ball x₀ rho, levelPositivePart (-M) (negu (t, x))) *
        (∫ y in Metric.ball x₀ rho, negativePart (negu (t, y) - (-M))) :=
    add_nonneg (mul_nonneg (by linarith only [hlambda]) ENNReal.toReal_nonneg) hMixedNonneg
  have hDrop : -rawForm t ≤ nearCoeff * mass t + farCoeff * far t := by
    have hh := bufferedDeficit_drop_left _ _ _ _ hLeft0 hbound
    simpa only [rawForm, nearCoeff, farCoeff, mass, far, v, N, hRadial, gap, mul_assoc] using hh
  have hNearMass := mul_le_mul_of_nonneg_left hdens.1 hNear0
  have hFarMass := mul_le_mul_of_nonneg_left hdens.2 hFar0
  have hVolR0 : 0 ≤ (volume : Measure (Space d)).real (Metric.ball x₀ R) := ENNReal.toReal_nonneg
  have hAlphaPow0 : 0 ≤ alpha ^ (-2 : ℝ) := Real.rpow_nonneg halpha.le _
  have hRpow0 : 0 ≤ R ^ (-2 * s) := Real.rpow_nonneg hR.le _
  calc
    -rawForm t ≤ nearCoeff * mass t + farCoeff * far t := hDrop
    _ ≤ nearCoeff * (M ^ 2 * (volume : Measure (Space d)).real N) +
        farCoeff * (M * (volume : Measure (Space d)).real N * ((Parent / 2) ^ (-2 * s) * T)) :=
      add_le_add hNearMass hFarMass
    _ = rateLarge * M ^ 2 * (volume : Measure (Space d)).real N := by
      dsimp only [rateLarge, T]
      ring
    _ ≤ (K0 * alpha ^ (-2 : ℝ) * R ^ (-2 * s)) * M ^ 2 *
        (volume : Measure (Space d)).real N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRate (sq_nonneg M)) hVol0
    _ = (Vratio * K0) * (alpha ^ (-2 : ℝ) * R ^ (-2 * s) * M ^ 2 *
        (volume : Measure (Space d)).real (Metric.ball x₀ R)) := by
      change (K0 * alpha ^ (-2 : ℝ) * R ^ (-2 * s)) * M ^ 2 *
          (volume : Measure (Space d)).real (Metric.ball x₀ Parent) = _
      rw [hVolParent]
      ring
    _ ≤ C * (alpha ^ (-2 : ℝ) * R ^ (-2 * s) * M ^ 2 *
        (volume : Measure (Space d)).real (Metric.ball x₀ R)) :=
      mul_le_mul_of_nonneg_right hCbound
        (mul_nonneg (mul_nonneg (mul_nonneg hAlphaPow0 hRpow0) (sq_nonneg M)) hVolR0)
    _ = Dcost := by dsimp only [Dcost]; ring

private theorem bufferedDeficit_potential_growth {d : ℕ} {E : Set (Space d)} {a b Dcost : ℝ}
    (hdef : ℝ → Lp ℝ 2 (volume.restrict E)) (rawForm : ℝ → ℝ)
    (hFormInt : Integrable rawForm (volume.restrict (Ioo a b)))
    (hPoint : ∀ᵐ t ∂volume.restrict (Ioo a b), -rawForm t ≤ Dcost)
    (hEndpoint : ∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      positivePartPotential (hdef e) - positivePartPotential (hdef c) +
        (∫ t in c..e, rawForm t) = 0) :
    ∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      positivePartPotential (hdef e) ≤ positivePartPotential (hdef c) + (e - c) * Dcost := by
  intro c e hc he hce
  have hInt := bufferedDeficit_integral_upper hc he hce (fun t => -rawForm t)
    hFormInt.neg Dcost hPoint
  rw [intervalIntegral.integral_neg] at hInt
  have hb : positivePartPotential (hdef e) - positivePartPotential (hdef c) +
      (∫ t in c..e, rawForm t) = 0 := hEndpoint c e hc he hce
  have hscalar (p q j z : ℝ) (h : q - p + j = 0) (hi : -j ≤ z) : q ≤ p + z := by
    linarith only [h, hi]
  exact hscalar _ _ _ _ hb hInt

private theorem bufferedDeficit_original_trace {d : ℕ} {a b : ℝ} {E : Set (Space d)}
    (hnegative : ℝ → Lp ℝ 2 (volume.restrict E)) (eta : Space d → ℝ) (u : SpaceTime d → ℝ)
    (hcont : ContinuousOn hnegative (Icc a b))
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hnegative t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * (-u (t, x)))) :
    let hbase := fun t => -hnegative t
    ContinuousOn hbase (Icc a b) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (hbase t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * u (t, x))) := by
  intro hbase
  let I := Ioo a b
  have hbaseCont : ContinuousOn hbase (Icc a b) := hcont.neg
  have hbaseRep : ∀ᵐ t ∂volume.restrict I,
      (hbase t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * u (t, x)) := by
    filter_upwards [hrep] with t ht
    filter_upwards [ht, Lp.coeFn_neg (hnegative t)] with x hx hneg
    simp only [Pi.neg_apply] at hneg
    rw [hneg, hx]
    ring
  exact ⟨hbaseCont, hbaseRep⟩

/-- A buffered negative deficit has an `alpha⁻²` potential-growth cost.
The data-only constants precede alpha, the radius, and every solution/height.
The displayed theta is proved equal to R; all traces and paths use this same
native ball carrier, avoiding any re-selection of cutoff witnesses. -/
theorem publicWeak_buffered_negativeDeficit_growth_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∃ Cchi : ℝ, 0 < Cchi ∧
      ∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 →
      ∀ (R : ℝ) (x₀ : Space d), 0 < R →
        let beta := 1 - alpha / (4 * (d : ℝ))
        let gamma := (4 - beta) / 3
        let Parent := 3 * R / 2
        let rho := beta * R
        let sigma := gamma * R
        let theta := (rho + 3 * sigma) / 4
        ∃ eta : Space d → ℝ,
          theta = R ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧ HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∀ (a b : ℝ), a < b → ∀ K : Kernel d,
          IsEllipticKernel s lambda Lambda K → ∀ u : SpaceTime d → ℝ,
          IsWeakSolution s K (Ioo a b) (Metric.ball x₀ Parent) u (fun _ => 0) →
          MemLp (fun t => (tail s (Parent / 2) x₀ u t).toReal) 2
            (volume.restrict (Ioo a b)) →
          (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Metric.ball x₀ Parent), 0 ≤ u z) →
          let I := Ioo a b
          let E := Metric.ball x₀ theta
          letI : NormedAddCommGroup (HsZero d s E) := inferInstance
          letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
          ∃ hbase : ℝ → Lp ℝ 2 (volume.restrict E),
            ContinuousOn hbase (Icc a b) ∧
            (∀ᵐ t ∂volume.restrict I, (hbase t : Space d → ℝ) =ᵐ[volume.restrict E]
              (fun x => eta x * u (t, x))) ∧
            ∀ M : ℝ, 0 ≤ M →
              (∀ᵐ t ∂volume.restrict I,
                tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
              ∃ (hdef : ℝ → Lp ℝ 2 (volume.restrict E)) (Q : ParabolicEnergy d s E I),
                ContinuousOn hdef (Icc a b) ∧
                (∀ᵐ t ∂volume.restrict I, (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * (M - u (t, x)))) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (positivePartL2 (hdef t) : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * positivePart (M - u (t, x)))) ∧
                ParabolicEnergy.Represents Q (fun z => eta z.2 * positivePart (M - u z)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  HsZero.toL2Domain s E (Q.val.1 t) = positivePartL2 (hdef t)) ∧
                AbsolutelyContinuousOnInterval (fun t => positivePartPotential (hdef t)) a b ∧
                (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict E, (hdef t : Space d → ℝ) x ≤ M) ∧
                ∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  positivePartPotential (hdef e) ≤ positivePartPotential (hdef c) +
                    (e - c) * C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) * M ^ 2 *
                      (volume : Measure (Space d)).real (Metric.ball x₀ R) := by
  have base :=
    publicWeak_unforced_interiorCutoff_arbitraryLevel_truncated_mixed_weighted_balance_exists
    hd hs0 hs1
  refine base.elim ?_
  intro Cchi chiData
  refine chiData.2.elim ?_
  intro _Cnear nearData
  have tails := ordinaryTail_positivePart_sub_le_negativePart_add_constant hd hs0
  refine tails.elim ?_
  intro Ctail tailData
  let radial : ℝ := (d : ℝ) * (volume : Measure (Space d)).real
    (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  have hrad : 0 ≤ radial := by
    dsimp only [radial]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg)
      (add_nonneg (inv_nonneg.mpr (by linarith only [hs1]))
        (inv_nonneg.mpr (by linarith only [hs0])))
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hCchi0 : 0 ≤ Cchi := chiData.1.le
  have hCtail0 : 0 ≤ Ctail := tailData.1.le
  let A0 : ℝ := 3 * (d : ℝ) * Cchi
  have hA0 : 0 ≤ A0 := by dsimp only [A0]; positivity
  let K0 : ℝ := (A0 ^ 2 + 1) * radial * Lambda * (2 : ℝ) ^ (2 * s) +
    Lambda * (6 : ℝ) ^ ((d : ℝ) + 2 * s) * (3 / 4 : ℝ) ^ (-2 * s) * (1 + Ctail)
  have hK0 : 0 ≤ K0 := by dsimp only [K0]; positivity
  let Vratio : ℝ := (3 / 2 : ℝ) ^ d
  have hVratio : 0 ≤ Vratio := pow_nonneg (by norm_num) _
  let C : ℝ := 1 + Vratio * K0
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, Cchi, chiData.1, ?_⟩
  intro alpha halpha halpha1 R x₀ hR beta gamma Parent rho sigma theta
  let gap : ℝ := Parent - rho
  let Ceff : ℝ := Cchi * gap / (sigma - rho)
  obtain ⟨hParent, hhalf, hrs, hsigParent, htheta, hgap0, hCeff, hEffectiveQuotient,
      hRate, hVolParent⟩ :=
    bufferedDeficit_geometry hd hs0 halpha halpha1 hR chiData.1.le tailData.1.le hrad hLambda0 x₀
  change sigma ≤ Parent at hsigParent
  change theta = R at htheta
  change Ceff / (Parent - rho) = Cchi / (sigma - rho) at hEffectiveQuotient
  have geometry := nearData.2.2 x₀ Parent rho sigma hParent hhalf hrs hsigParent
  refine geometry.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩
  have hSupportLarge : tsupport eta ⊆ Metric.ball x₀ ((rho + Parent) / 2) :=
    hsupport'.trans (Metric.ball_subset_ball (by linarith only [hsigParent]))
  have hLipLarge : LipschitzWith (Real.toNNReal (Ceff / (Parent - rho))) eta := by
    rw [hEffectiveQuotient]
    exact hlip
  refine ⟨eta, htheta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab K hK u hu hTail2 hNonneg I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let negu : SpaceTime d → ℝ := fun z => -u z
  have hNegWeak : IsWeakSolution s K I (Metric.ball x₀ Parent) negu (fun _ => 0) := by
    simpa only [neg_zero] using publicWeak_neg s K I (Metric.ball x₀ Parent) u (fun _ => 0) hu
  have hTailNeg (t : ℝ) : tail s (Parent / 2) x₀ negu t = tail s (Parent / 2) x₀ u t := by
    unfold tail
    simp only [negu, abs_neg]
  have hTailNeg2 : MemLp (fun t => (tail s (Parent / 2) x₀ negu t).toReal) 2
      (volume.restrict I) := by simpa only [hTailNeg] using hTail2
  have paths := hpaths a b hab lambda Lambda K hK hlambda hLambda negu hNegWeak hTailNeg2
  refine paths.elim ?_
  intro hnegative negativeData
  let hbase : ℝ → Lp ℝ 2 (volume.restrict E) := fun t => -hnegative t
  obtain ⟨hbaseCont, hbaseRep⟩ :=
    bufferedDeficit_original_trace hnegative eta u negativeData.1 negativeData.2.1
  refine ⟨hbase, hbaseCont, hbaseRep, ?_⟩
  intro M hM hTailMinus
  have levels := negativeData.2.2 (-M)
  refine levels.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hdef afterH
  refine afterH.elim ?_
  intro Q qdata
  rcases qdata with ⟨_, _, _, _, hcont, hshift, hpositive, hPrep, hPdomain,
    _, hFormInt, _, _, _, _, _, _, hAC, hEndpoint, _, _⟩
  have hShift (z : SpaceTime d) : negu z - (-M) = M - u z := by dsimp only [negu]; ring
  have hPart (z : SpaceTime d) : levelPositivePart (-M) (negu z) = positivePart (M - u z) := by
    change max (negu z - (-M)) 0 = max (M - u z) 0
    rw [hShift]
  have hshiftDef : ∀ᵐ t ∂volume.restrict I,
      (hdef t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * (M - u (t, x))) := by
    filter_upwards [hshift] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg (fun z : ℝ => eta x * z) (hShift (t, x)))
  have hpositiveDef : ∀ᵐ t ∂volume.restrict I,
      (positivePartL2 (hdef t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * positivePart (M - u (t, x))) := by
    filter_upwards [hpositive] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg (fun z : ℝ => eta x * z) (hPart (t, x)))
  have hPrepDef : ParabolicEnergy.Represents Q (fun z => eta z.2 * positivePart (M - u z)) := by
    simpa only [hPart] using hPrep
  have hEParent : E ⊆ Metric.ball x₀ Parent := Metric.ball_subset_ball (by
    rw [htheta]
    dsimp only [Parent]
    linarith only [hR])
  have hNonnegE : ∀ᵐ z ∂volume.restrict (I ×ˢ E), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono (Subset.refl I) hEParent) hNonneg
  have hUpperClosed :=
    negative_level_trace_upper hab hM measure_ball_lt_top eta hrange u hdef hcont hNonnegE hshiftDef
  let N := Metric.ball x₀ Parent
  let v : SpaceTime d → ℝ := fun z => levelPositivePart (-M) (negu z)
  let T : ℝ := (1 + Ctail) * M
  let rawForm : ℝ → ℝ := fun t => energyForm K t (fun x => negu (t, x))
    (fun x => eta x ^ 2 * v (t, x))
  have hT : 0 ≤ T := mul_nonneg (add_nonneg zero_le_one tailData.1.le) hM
  have hBound : ∀ᵐ z ∂volume.restrict (I ×ˢ N), v z ≤ M := by
    filter_upwards [hNonneg] with z hz
    change levelPositivePart (-M) (negu z) ≤ M
    rw [hPart]
    exact max_le (sub_le_self M hz) hM
  have hTailHeight : ∀ᵐ t ∂volume.restrict I,
      tail s (Parent / 2) x₀ v t ≤ ENNReal.ofReal T := by
    filter_upwards [hTailMinus] with t ht
    have hDeficit := tailData.2 (Parent / 2) (half_pos hParent) x₀ M hM u t
    have hp : (fun z => positivePart (M - u z)) = v := funext fun z => (hPart z).symm
    rw [hp] at hDeficit
    calc
      _ ≤ tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t + ENNReal.ofReal (Ctail * M) :=
        hDeficit
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal (Ctail * M) := add_le_add ht le_rfl
      _ = ENNReal.ofReal T := by
        rw [← ENNReal.ofReal_add hM (mul_nonneg tailData.1.le hM)]
        congr 1
        dsimp only [T]
        ring
  have hum : AEStronglyMeasurable negu (volume.restrict (I ×ˢ univ)) := hNegWeak.2.2.2.1
  have hDensityBounds :=
    negative_level_density_bounds x₀ N measure_ball_lt_top (half_pos hParent).le
      hM hT negu hum hBound hTailHeight
  let Dcost : ℝ := C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) * M ^ 2 *
    (volume : Measure (Space d)).real (Metric.ball x₀ R)
  have hPoint := bufferedDeficit_form_cost hd hs0 hs1 halpha hR hParent hhalf hgap0
    hCeff hrad hlambda hLambda rfl (le_add_of_nonneg_left zero_le_one : Vratio * K0 ≤ C)
    x₀ eta hsmooth hrange hone hSupportLarge hLipLarge K hK negu hNegWeak hRate hVolParent
    hDensityBounds
  refine ⟨hdef, Q, hcont, hshiftDef, hpositiveDef, hPrepDef, hPdomain, hAC, hUpperClosed, ?_⟩
  intro c e hc he hce
  calc
    _ ≤ positivePartPotential (hdef c) + (e - c) * Dcost :=
      bufferedDeficit_potential_growth hdef rawForm hFormInt hPoint hEndpoint c e hc he hce
    _ = _ := by dsimp only [Dcost]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
