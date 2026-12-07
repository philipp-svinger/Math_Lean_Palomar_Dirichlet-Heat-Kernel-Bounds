/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveRawEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedIterationIdentities
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCombinedRhs
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unit positive-level Caccioppoli estimate for the original public weak
solution. The cutoffs precede the domain, kernel, solution and level. Regional
L², the shifted trace and the finite global energy class are derived inside
the proof; the final absorption uses the actual represented energy. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval

private theorem unitFinal_half_absorb (L B : ℝ≥0∞) (hL : L < ∞)
    (h : L ≤ ENNReal.ofReal (1 / 2 : ℝ) * L + B) :
    L ≤ 2 * B := by
  by_cases hB : B = ∞
  · simp only [hB, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0), le_top]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) * L < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL
  have hright : ENNReal.ofReal (1 / 2 : ℝ) * L + B < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hhalf, lt_top_iff_ne_top.mpr hB⟩
  have hr := ENNReal.toReal_mono hright.ne h
  simp only [ENNReal.toReal_add hhalf.ne hB, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
  have hreal : L.toReal ≤ 2 * B.toReal := by linarith only [hr]
  have hENN := ENNReal.ofReal_le_ofReal hreal
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_toReal hL.ne, ENNReal.ofReal_toReal hB,
    ENNReal.ofReal_ofNat] using hENN

private theorem unitFinal_absorb (a c G D : ℝ) (ha : 0 < a)
    (L M : ℝ≥0∞) (hL : L < ∞)
    (hraw : L ≤ ENNReal.ofReal (a * D))
    (hrhs : ENNReal.ofReal D ≤ ENNReal.ofReal (1 / (2 * a)) * L +
      ENNReal.ofReal (c * (1 + 1 / (1 / (2 * a))) * G) * M) :
    L ≤ ENNReal.ofReal ((2 * a * c * (1 + 2 * a)) * G) * M := by
  let eps : ℝ := 1 / (2 * a)
  let H : ℝ := c * (1 + 1 / eps) * G
  have haeps : a * eps = 1 / 2 := by
    dsimp [eps]
    field_simp [ha.ne']
  have hinv : 1 / eps = 2 * a := by
    dsimp [eps]
    field_simp [ha.ne']
  have hhalf : L ≤ ENNReal.ofReal (1 / 2 : ℝ) * L +
      ENNReal.ofReal (a * H) * M := by
    calc
      L ≤ ENNReal.ofReal a * ENNReal.ofReal D := by
        simpa only [ENNReal.ofReal_mul ha.le] using hraw
      _ ≤ ENNReal.ofReal a *
          (ENNReal.ofReal eps * L + ENNReal.ofReal H * M) :=
        mul_le_mul_right hrhs _
      _ = (ENNReal.ofReal a * ENNReal.ofReal eps) * L +
          (ENNReal.ofReal a * ENNReal.ofReal H) * M := by ring
      _ = ENNReal.ofReal (1 / 2 : ℝ) * L + ENNReal.ofReal (a * H) * M := by
        rw [← ENNReal.ofReal_mul ha.le, haeps, ← ENNReal.ofReal_mul ha.le]
  have hc : (2 : ℝ≥0∞) * ENNReal.ofReal (a * H) =
      ENNReal.ofReal ((2 * a * c * (1 + 2 * a)) * G) := by
    calc
      _ = ENNReal.ofReal (2 * (a * H)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ = _ := congrArg ENNReal.ofReal (by dsimp [H]; rw [hinv]; ring)
  calc
    L ≤ 2 * (ENNReal.ofReal (a * H) * M) := unitFinal_half_absorb L _ hL hhalf
    _ = ENNReal.ofReal ((2 * a * c * (1 + 2 * a)) * G) * M := by
      rw [← mul_assoc, hc]

/-- Positive-level Caccioppoli on the unit cylinder with fixed cutoffs. The mixed-source exponents
may be infinite and the spatial domain may have zero volume. -/
theorem publicWeak_unit_positiveLevel_caccioppoli_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    ∃ C : ℝ, 0 < C ∧ ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Ctime : ℝ, 0 < Ctime ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      ∃ (eta : Space d → ℝ) (zeta : ℝ → ℝ),
        ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) ∧
        LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧ (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
        (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
        (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K → ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
        u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ k : ℝ, 0 < k →
        mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal k →
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
          tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      let I := Ioo (-sigma ^ (2 * s)) 0
      let w := fun z : SpaceTime d => zeta z.1 * (eta z.2 * levelPositivePart k (u z))
      mixedLpNorm ∞ 2 I univ w < ∞ ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        (mixedLpNorm ∞ 2 I univ w) ^ 2 +
          (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
        ENNReal.ofReal (C * (sigma - rho) ^ (-((d : ℝ) + 2))) *
          ((∫⁻ z in I ×ˢ Metric.ball (0 : Space d) sigma,
              ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
            ENNReal.ofReal (k ^ 2) *
              (mixedLpNorm Q P I (Metric.ball (0 : Space d) sigma)
                (fun z => if k < u z then (1 : ℝ) else 0)) ^ (2 * (1 + κ))) := by
  intro κ Q P
  have raw := publicWeak_unit_positiveLevel_raw_energy_exists hd hs0 hs1 hds q r hq hr hgap
  refine raw.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Cnear hCnear
  refine hCnear.2.2.elim ?_
  intro Ctime hCtime
  have combined := unit_positiveLevel_raw_rhs_bound s hs0 hs1 hds
    q r qprime rprime hgap Lambda Cnear Ctime
    (hlambda.le.trans hLambda) hCnear.1 hCtime.1
  refine combined.elim ?_
  intro C0 hC0
  let acoef : ℝ := 2 + 2 / lambda
  have hacoef : 0 < acoef := by dsimp [acoef]; positivity
  let C : ℝ := 2 * acoef * C0 * (1 + 2 * acoef)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hacoef) hC0.1) (by positivity)
  refine ⟨C, hC, Cchi, hCchi.1, Ctime, hCtime.1, ?_⟩
  intro rho sigma hhalf hrs hsigma
  have geometry := hCtime.2 rho sigma hhalf hrs hsigma
  refine geometry.elim ?_
  intro eta afterEta
  refine afterEta.elim ?_
  intro zeta cutoffData
  rcases cutoffData with ⟨hsmooth, hrange, hone, hcompact, hsupport, hlip,
    hzeta, hzrange, hzzero, hzone, hzderiv, hactual⟩
  refine ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupport, hlip,
    hzeta, hzrange, hzzero, hzone, hzderiv, ?_⟩
  intro Ω hΩ K hK u f hu hzero k hk hfheight htailheight I w
  let a : ℝ := -sigma ^ (2 * s)
  let N : Set (Space d) := Metric.ball (0 : Space d) sigma
  let E : Set (Space d) := Ω ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
  let D1 : Set (Space d) := Ω ∩ Metric.ball (0 : Space d) 1
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hhalf.trans hrs.le)
  have hsigmapow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hI : I ⊆ Ioo (-1) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hsigmapow1) ht.1, ht.2⟩
  have htheta : (rho + 3 * sigma) / 4 < sigma := by linarith only [hrs]
  have hmid : (rho + sigma) / 2 < sigma := by linarith only [hrs]
  have hN1 : N ⊆ Metric.ball (0 : Space d) 1 := Metric.ball_subset_ball hsigma
  have hEN : E ⊆ N := fun _ hx => (Metric.ball_subset_ball htheta.le) hx.2
  have hED : E ⊆ D1 := fun _ hx => ⟨hx.1, hN1 (hEN hx)⟩
  have hE : MeasurableSet E := (hΩ.inter Metric.isOpen_ball).measurableSet
  have hetaSupport : Function.support eta ⊆ N :=
    (subset_tsupport eta).trans (hsupport.trans (Metric.ball_subset_ball hmid.le))
  have huI := IsWeakSolution.restrict_time s K (Ioo (-1) 0) I D1 u f hu isOpen_Ioo hI
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D1))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hI ?_) hzero
    intro x hx
    exact ⟨hN1 hx.1, fun hxΩ => hx.2 ⟨hxΩ, hN1 hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 a 0 K D1 N u f huI
    Metric.isOpen_ball.measurableSet hzeroN
  have huMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := huI.2.2.2.1
  have hfUnit : AEStronglyMeasurable f
      (volume.restrict (Ioo (-1) 0 ×ˢ D1)) := hu.2.2.2.2.1
  have hIE : I ×ˢ E ⊆ Ioo (-1) 0 ×ˢ D1 := Set.prod_mono hI hED
  have hfE : AEStronglyMeasurable f (volume.restrict (I ×ˢ E)) :=
    hfUnit.mono_measure (Measure.restrict_mono hIE le_rfl)
  -- Spatial norm restriction is applied only to this justified measurable model.
  let fm : SpaceTime d → ℝ := hfUnit.mk f
  have hfm : Measurable fm := hfUnit.measurable_mk
  have heqUnit : f =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ D1)] fm := hfUnit.ae_eq_mk
  have heqE : f =ᵐ[volume.restrict (I ×ˢ E)] fm :=
    ae_restrict_of_ae_restrict_of_subset hIE heqUnit
  have hfheightE : mixedLpNorm q r I E f ≤ ENNReal.ofReal k := by
    calc
      mixedLpNorm q r I E f = mixedLpNorm q r I E fm :=
        mixedLpNorm_congr_ae q r I E heqE
      _ ≤ mixedLpNorm q r I D1 fm := mixedLpNorm_mono_space q r I hED fm hfm
      _ ≤ mixedLpNorm q r (Ioo (-1) 0) D1 fm := mixedLpNorm_mono_time q r hI D1 fm
      _ = mixedLpNorm q r (Ioo (-1) 0) D1 f :=
        (mixedLpNorm_congr_ae q r (Ioo (-1) 0) D1 heqUnit).symm
      _ ≤ ENNReal.ofReal k := hfheight
  have htailI := ae_restrict_of_ae_restrict_of_subset hI htailheight
  have actual := hactual Ω hΩ lambda Lambda K hK hlambda hLambda
    u f hu hzero k hk hfheight htailheight
  refine actual.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro Plevel afterP
  refine afterP.elim ?_
  intro W actualData
  rcases actualData with ⟨hcont, hshift, _hPrep, _hPdomain, _hWrep, hAfin, hEfin, hraw⟩
  refine ⟨hAfin, hEfin, ?_⟩
  let L : ℝ≥0∞ := (mixedLpNorm ∞ 2 I univ w) ^ 2 +
    ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
  have hL : L < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.pow_lt_top hAfin, hEfin⟩
  have rhs := hC0.2 rho sigma hhalf hrs hsigma E hE hEN
    eta hsmooth.continuous.measurable hrange hetaSupport
    zeta (hzeta.of_le (by simp)) hzrange hzderiv
    u f huMeas regional.1 hfE k hk hfheightE htailI hlevel hcont hshift hAfin hEfin
  let Draw : ℝ :=
    (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| * positivePartPotential (hlevel t)) +
    Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
      (∫ t in a..0, zeta t ^ 2 * (∫ x in N, levelPositivePart k (u (t, x)) ^ 2)) +
    Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
      (∫ t in a..0, zeta t ^ 2 *
        ((∫ x in N, |levelPositivePart k (u (t, x))|) *
          ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal))) +
    ∫ t in a..0, |zeta t ^ 2 *
      (∫ x in E, f (t, x) * (eta x ^ 2 * levelPositivePart k (u (t, x))))|
  let M : ℝ≥0∞ := (∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
    ENNReal.ofReal (k ^ 2) *
      (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^ (2 * (1 + κ))
  change 0 ≤ Draw ∧ L ≤ ENNReal.ofReal (acoef * Draw) at hraw
  change ∀ epsilon : ℝ, 0 < epsilon → ENNReal.ofReal Draw ≤ ENNReal.ofReal epsilon * L +
    ENNReal.ofReal (C0 * (1 + 1 / epsilon) * (sigma - rho) ^ (-((d : ℝ) + 2))) * M at rhs
  have hepsilon : 0 < 1 / (2 * acoef) := by positivity
  exact unitFinal_absorb acoef C0 ((sigma - rho) ^ (-((d : ℝ) + 2))) Draw hacoef
    L M hL hraw.2 (rhs (1 / (2 * acoef)) hepsilon)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
