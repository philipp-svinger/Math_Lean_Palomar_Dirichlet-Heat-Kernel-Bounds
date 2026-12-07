/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelTensor
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedLevelData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedUpperPositiveForm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing

/-! Positive-level testing of the original PDE through
one given cutoff. The auxiliary kernel is zero; the constructed dual retains
the entire original kernel action. No shifted PDE or commutator is assumed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem givenPositive_zero_form {d : ℕ} (t : ℝ) (v w : Space d → ℝ) :
    energyForm (fun _ _ _ => 0) t v w = 0 := by
  simp only [energyForm, ENNReal.toReal_zero, mul_zero, integral_zero]

private theorem givenPositive_pair_congr {d : ℕ} (K : Kernel d) (t : ℝ)
    (u v w : Space d → ℝ) (hv : v =ᵐ[volume] w) :
    energyIntegrand K t u v =ᵐ[volume] energyIntegrand K t u w := by
  rw [space_pair_volume_eq_prod]
  filter_upwards [ae_pair_of_ae hv hv] with z hz
  simp only [energyIntegrand, hz.1, hz.2]

private theorem givenPositive_neg_scalar {a b : ℝ} (h : a = -b) : -a = b := by
  linarith only [h]

private theorem givenPositive_balance_scalar {δ g e f : ℝ}
    (h : δ = g + f) (hg : g = -e) : δ + e = f := by
  linarith only [h, hg]

private theorem givenPositive_interval_neg {c e : ℝ} (hce : c ≤ e)
    (g f : ℝ → ℝ) (h : g =ᵐ[volume.restrict (Ioo c e)] (fun t => -f t)) :
    (∫ t in c..e, g t) = -(∫ t in c..e, f t) := by
  simp only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  exact (integral_congr_ae h).trans (integral_neg f)

/-- The actual original-kernel positive-level balance for one supplied cutoff,
its multiplier and continuous unshifted trace. All nonlinear response data,
physical pair integrability and endpoint identities are derived internally. -/
theorem publicWeak_givenCutoff_positiveLevel_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R r₀ r₁ sigma : ℝ) (hR : 0 < R)
    (hhalf : R / 2 ≤ sigma) (hsigmaR : sigma ≤ R)
    (hr₀ : 0 < r₀) (hr₀r₁ : r₀ < r₁) (hr₁sigma : r₁ < sigma)
    (eta : Space d → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hηrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hηsupport : tsupport eta ⊆ Metric.ball x₀ r₀)
    (L : ℝ≥0) (hηlip : LipschitzWith L eta)
    {lambda Lambda : ℝ} (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (hN : mixedLpNorm q r (Ioo a b) (Ω ∩ Metric.ball x₀ R) f < ∞) :
    let E := Ω ∩ Metric.ball x₀ r₁
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E)
      (_hM : ∀ v : HsZero d s E,
        (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
      (h : ℝ → Lp ℝ 2 (volume.restrict E)) (_hcont : ContinuousOn h (Icc a b))
      (_htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * u (t, x)))
      (k : ℝ) (_hk : 0 ≤ k),
      ∃ (cE : Lp ℝ 2 (volume.restrict E)) (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
        (P : ParabolicEnergy d s E (Ioo a b)),
        (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
        hlevel = (fun t => h t - cE) ∧ ContinuousOn hlevel (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
        ParabolicEnergy.Represents P (fun z => eta z.2 * levelPositivePart k (u z)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          Integrable (energyIntegrand K t (fun x => u (t, x))
            (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume) ∧
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
          (volume.restrict (Ioo a b)) ∧
        Integrable (fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))
          (volume.restrict (Ioo a b ×ˢ E)) ∧
        ∀ c e : ℝ, a ≤ c → c ≤ e → e ≤ b →
          positivePartPotential (hlevel e) - positivePartPotential (hlevel c) +
            (∫ t in c..e, energyForm K t (fun x => u (t, x))
              (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) =
            ∫ z in Ioo c e ×ˢ E, f z * (eta z.2 ^ 2 * levelPositivePart k (u z)) := by
  intro E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  intro M_E hM h hcont htrace k hk
  let I := Ioo a b
  let D := Ω ∩ Metric.ball x₀ R
  let N := Metric.ball x₀ sigma
  let w : SpaceTime d → ℝ := fun z => eta z.2 * (u z - k)
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hED : E ⊆ D := fun x hx =>
    ⟨hx.1, Metric.ball_subset_ball (hr₁sigma.le.trans hsigmaR) hx.2⟩
  have hNR : N ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hsigmaR
  have hzND : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (prod_mono_right ?_) hzero
    intro x hx
    exact ⟨hNR hx.1, fun hxΩ => hx.2 ⟨hxΩ, hNR hx.1⟩⟩
  have hregional := publicWeak_localZero_regionalData hd hs0 a b K D N u f hu
    Metric.isOpen_ball.measurableSet hzND
  have hzN : u =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I)
        (show N \ Ω ⊆ Metric.ball x₀ R \ Ω from fun x hx => ⟨hNR hx.1, hx.2⟩)) hzero
  have physicalExists := nestedCutoff_level_physicalData hd hs0 hs1 a b Ω hΩ.measurableSet
    x₀ r₀ r₁ sigma hr₀ hr₀r₁ hr₁sigma eta hη hηrange hηsupport L hηlip
    u hu.2.2.2.1 hregional.1 hregional.2.1 hzN k hk
  refine physicalExists.elim ?_
  intro W pdata
  have hwMeas := pdata.2.1
  have hwL2 := pdata.2.2.1.mono_measure
    (Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl)
  have hwEnergy : (∫⁻ t in I, fractionalEnergy s E univ (fun x => w (t, x))) < ∞ :=
    (lintegral_mono fun t => fractionalEnergy_mono s (fun x => w (t, x))
      (subset_univ E) Subset.rfl).trans_lt pdata.2.2.2.1
  have hwTail := pdata.2.2.2.2.1
  have hwExterior := pdata.2.2.2.2.2.1
  have hpositivePoint := pdata.2.2.2.2.2.2
  have tensorExists := publicWeak_givenCutoff_level_tensor hd hs0 hs1 a b hab Ω hΩ
    x₀ R sigma r₁ hR hhalf (hr₀.le.trans hr₀r₁.le) hr₁sigma hsigmaR K hK hlambda hLambda
    u f hu hzero hTail2 eta hη.continuous.measurable hηrange M_E hM h hcont htrace k
  refine tensorExists.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro g tdata
  let fcut : SpaceTime d → ℝ := fun z => eta z.2 * f z
  let fzero : SpaceTime d → ℝ := fun _ => 0
  let kfar : ℝ → Lp ℝ 2 (volume.restrict E) := fun _ => 0
  have hcut := mixedLpNorm_spatial_mul_restrict_le q r I hE.measurableSet hED eta
    hη.continuous.measurable (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hηrange x).1]; exact (hηrange x).2)
    f hu.2.2.2.2.1
  have hNcut : mixedLpNorm q r I E fcut < ∞ := hcut.2.trans_lt hN
  have hNzero : mixedLpNorm ⊤ ⊤ I E fzero < ∞ := by simp [mixedLpNorm, fzero]
  have htop : 1 ≤ (⊤ : ℝ≥0∞) := by simp
  have hgapTop : 2 * s * invExponent (⊤ : ℝ≥0∞) +
      (d : ℝ) * invExponent (⊤ : ℝ≥0∞) < 2 * s := by
    simpa using (show (0 : ℝ) < 2 * s by linarith only [hs0])
  let rt : ℝ := (b - a) ^ ((2 * s)⁻¹)
  let S : ℝ := max R rt
  have hrt : 0 < rt := Real.rpow_pos_of_pos (sub_pos.mpr hab) _
  have hS : 0 < S := hR.trans_le (le_max_left R rt)
  have htimePow : b - a ≤ S ^ (2 * s) := by
    have hp : rt ^ (2 * s) = b - a :=
      Real.rpow_inv_rpow (sub_pos.mpr hab).le (by positivity)
    exact hp.symm.trans_le (Real.rpow_le_rpow hrt.le (le_max_right R rt) (by positivity))
  have hEBall : E ⊆ Metric.ball x₀ S :=
    (hED.trans inter_subset_right).trans (Metric.ball_subset_ball (le_max_left R rt))
  have hIR : Ioo a b ⊆ Ioo (b - S ^ (2 * s)) b := by
    intro t ht
    exact ⟨lt_of_le_of_lt (by linarith only [htimePow]) ht.1, ht.2⟩
  have hweak : ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ I → ∀ v : HsZero d s E,
      -(∫ t in I, deriv ζ t * (energyTriple hd s hs0 hs1 E hE).pivot (hlevel t) v) +
        (∫ t in I, ζ t * energyForm (fun _ _ _ => 0) t (fun x => w (t, x)) (energyTestRep v)) =
      (∫ t in I, ζ t * g t v) +
        (∫ t in I, ζ t * inner ℝ (kfar t) (HsZero.toL2Domain s E v)) +
        (∫ t in I, ζ t * ∫ x in E, fcut (t, x) * energyTestRep v x) -
        (∫ t in I, ζ t * ∫ x in E, fzero (t, x) * energyTestRep v x) := by
    intro ζ hζ hc hζI v
    simpa only [givenPositive_zero_form, kfar, fzero, inner_zero_left, mul_zero,
      zero_mul, integral_zero, add_zero, sub_zero] using tdata.2.2.2.2.2.2 ζ hζ hc hζI v
  have chainExists := orderedTimeMollify_positivePart_upper_form_balance_all_endpoints
    hd s a b hs0 hs1 hab E hE w hwMeas hwL2 hwEnergy hwTail hwExterior
    hlevel tdata.2.2.1 tdata.2.2.2.1 hds q r ⊤ ⊤ hq hr htop htop hgap hgapTop
    S hS b x₀ hEBall hIR fcut fzero hcut.1 hNcut aestronglyMeasurable_const hNzero
    (K := fun _ _ _ => 0) (Lambda := 0) le_rfl measurable_const (fun _ _ _ _ => bot_le)
    g kfar (integrable_zero _ _ _) hweak
  refine chainExists.elim ?_
  intro P chain
  have hPrep := chain.1
  have hPRep : ParabolicEnergy.Represents P
      (fun z => eta z.2 * levelPositivePart k (u z)) := by
    refine ⟨hPrep.1.congr (Eventually.of_forall hpositivePoint), ?_⟩
    filter_upwards [hPrep.2] with t ht
    exact ht.trans (Eventually.of_forall fun x => hpositivePoint (t, x))
  have hPtest : ∀ᵐ t ∂volume.restrict I, energyTestRep (P.val.1 t) =ᵐ[volume]
      (fun x => eta x * levelPositivePart k (u (t, x))) := by
    filter_upwards [hPRep.2] with t ht
    exact (energyTestRep_spec hE.measurableSet (P.val.1 t)).1.trans ht
  let rawForm : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))
  have hpath : ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
      g t (P.val.1 t) = -rawForm t := by
    filter_upwards [hPtest, tdata.2.2.2.2.2.1] with t ht hgt
    have htest : (fun x => eta x * energyTestRep (P.val.1 t) x) =ᵐ[volume]
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) := by
      filter_upwards [ht] with x hx
      exact (congrArg (fun y : ℝ => eta x * y) hx).trans (by ring)
    refine ⟨((hgt (P.val.1 t)).1).congr
      (givenPositive_pair_congr K t _ _ _ htest), ?_⟩
    exact ((hgt (P.val.1 t)).2).trans
      (congrArg Neg.neg (energyForm_congr_ae K t EventuallyEq.rfl htest))
  have hgInt := chain.2.2.1
  have hrawInt : Integrable rawForm (volume.restrict I) :=
    hgInt.neg.congr (hpath.mono fun _ ht => givenPositive_neg_scalar ht.2)
  let source : SpaceTime d → ℝ := fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z))
  have hsourcePoint (z : SpaceTime d) : fcut z * positivePart (w z) = source z := by
    rw [hpositivePoint z]
    dsimp only [fcut, source]
    ring
  have hsourceInt : Integrable source (volume.restrict (I ×ˢ E)) :=
    chain.2.2.2.2.1.congr (Eventually.of_forall hsourcePoint)
  refine ⟨cE, hlevel, P, tdata.1, tdata.2.1, tdata.2.2.1,
    tdata.2.2.2.1, tdata.2.2.2.2.1, hPRep, chain.2.1,
    hpath.mono (fun _ ht => ht.1), hrawInt, hsourceInt, ?_⟩
  intro c e hac hce heb
  have hb := chain.2.2.2.2.2.2.2 c e hac hce heb
  simp only [givenPositive_zero_form, kfar, fzero, inner_zero_left, integral_zero,
    intervalIntegral.integral_zero, zero_mul, add_zero, sub_zero] at hb
  have hsub : Ioo c e ⊆ I := fun _ ht =>
    ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 heb⟩
  have hneg := givenPositive_interval_neg hce (fun t => g t (P.val.1 t)) rawForm
    (ae_restrict_of_ae_restrict_of_subset hsub (hpath.mono fun _ ht => ht.2))
  have hbalance := givenPositive_balance_scalar hb hneg
  exact hbalance.trans (integral_congr_ae (Eventually.of_forall hsourcePoint))

end MathLeanDirichletHeatKernelBounds.Internal.Interior
