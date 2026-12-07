/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceIntervalFunctional

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.AllDimensionMixedApproximatingSolutions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AllDimensionMixedSourceIntervalFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedBounds

/-! Strong limits and tensor equations for all-dimension strict mixed-source
approximations solved on an arbitrary finite interval. The original source
norm, continuous trace, initial datum, and actual tensor equation are retained. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

private theorem allDimensionMixedInterval_functional_data {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      MeasurableSet D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      ∀ f : SpaceTime d → ℝ,
      (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D))) →
      (hN : mixedLpNorm q r (Ioo a b) D f < ∞) →
      ∃ (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
        (Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
        ‖F‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r (Ioo a b) D f).toReal ∧
        (∀ n, ‖Fₙ n‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r (Ioo a b) D f).toReal) ∧
        (∀ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents U w →
          Integrable (fun z => f z * w z) (volume.restrict (Ioo a b ×ˢ D)) ∧
          F U = ∫ z in Ioo a b ×ˢ D, f z * w z) ∧
        (∀ n (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents U w →
          Integrable (fun z => boundedSourceApprox (hf.mk f) n z * w z)
            (volume.restrict (Ioo a b ×ˢ D)) ∧
          Fₙ n U = ∫ z in Ioo a b ×ˢ D,
            boundedSourceApprox (hf.mk f) n z * w z) ∧
        Tendsto Fₙ atTop (𝓝 F) := by
  obtain ⟨C, hC, hdata⟩ :=
    all_dimension_mixedSource_interval_energyFunctional_approximation hs hdNat q r hq hr hgap
  refine ⟨C, hC, ?_⟩
  intro a b hab D hD hbD
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hp : 0 < 2 * s := mul_pos (by norm_num) hs.1
  let ρ : ℝ := (b - a) ^ ((2 * s)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hlen _
  obtain ⟨R, hρR, hDB⟩ := hbD.subset_ball_lt ρ (0 : Space d)
  have hR : 0 < R := lt_trans hρ hρR
  have hρpower : ρ ^ (2 * s) = b - a := by
    dsimp only [ρ]
    exact Real.rpow_inv_rpow hlen.le hp.ne'
  have htime : b - a < R ^ (2 * s) := by
    rw [← hρpower]
    exact Real.rpow_lt_rpow hρ.le hρR hp
  have hleft : b - R ^ (2 * s) < a := by linarith
  have hI : Ioo a b ⊆ Ioo (b - R ^ (2 * s)) b := by
    intro t ht
    exact ⟨hleft.trans ht.1, ht.2⟩
  refine ⟨R, hR, hDB, htime, ?_⟩
  intro f hf hN
  have hbound := hdata R hR b 0 D hDB (Ioo a b) measurableSet_Ioo hI f hf hN
  exact hbound

private theorem allDimensionMixedInterval_approximation_pairing
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (hG : ∀ n, ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      G n t v = ∫ x in D,
        boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x)
    (Fₙ : ℕ → ParabolicEnergy d s D I →L[ℝ] ℝ)
    (hFₙ : ∀ n (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w →
      Integrable (fun z => boundedSourceApprox (hf.mk f) n z * w z)
        (volume.restrict (I ×ˢ D)) ∧
      Fₙ n U = ∫ z in I ×ˢ D,
        boundedSourceApprox (hf.mk f) n z * w z) :
    ∀ n (W : ParabolicEnergy d s D I),
      (∫ t in I, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W := by
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro n W
  have hrep : ∃ w : SpaceTime d → ℝ, ParabolicEnergy.Represents W w :=
    EnergyIntersection.exists_representative (V := HsZero d s D) (d := d) (I := I)
      (parabolicEnergyInclusion d s D) W
  let w : SpaceTime d → ℝ := Classical.choose hrep
  have hw : ParabolicEnergy.Represents W w := Classical.choose_spec hrep
  have hi := (hFₙ n W w hw).1
  have hval := (hFₙ n W w hw).2
  have hbridge : (∫ t in I, G n t ((W.val.1 : ℝ → HsZero d s D) t)) =
      ∫ z in I ×ˢ D, boundedSourceApprox (hf.mk f) n z * w z :=
    parabolicEnergy_dualPair_eq_spacetime (d := d) (s := s) (D := D) (I := I)
      (G n) (boundedSourceApprox (hf.mk f) n) (hG n) W w hw hi
  exact hbridge.trans hval.symm

private theorem allDimensionMixedInterval_young (x y ε : ℝ) (hε : 0 < ε) :
    x * y ≤ ε * y ^ 2 + x ^ 2 / (4 * ε) := by
  have hden : 0 < 4 * ε := mul_pos (by norm_num) hε
  have hsq : (x * y - ε * y ^ 2) * (4 * ε) ≤ x ^ 2 := by
    nlinarith only [sq_nonneg (2 * ε * y - x)]
  have h := (le_div_iff₀ hden).mpr hsq
  linarith only [h]

private theorem allDimensionMixedInterval_sub_common_solution
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
    {F₀ G₁ G₂ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → H} {h₀ : H}
    {u₁ u₂ : Lp V 2 (volume.restrict (Ioo a b))}
    {g₁ g₂ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {h₁ h₂ : ℝ → H}
    (hsol₁ : IsParabolicSolutionL1H T A a b (F₀ + G₁) k h₀ u₁ g₁ h₁)
    (hsol₂ : IsParabolicSolutionL1H T A a b (F₀ + G₂) k h₀ u₂ g₂ h₂) :
    IsParabolicSolutionL1H T A a b (G₁ - G₂) 0 0
      (u₁ - u₂) (g₁ - g₂) (h₁ - h₂) := by
  simpa only [add_sub_add_left_eq_sub] using hsol₁.sub_common_data hsol₂

/-- Actual bounded-source solves on an arbitrary requested interval are Cauchy
in L²(V) and uniformly Cauchy in H. The interval functionals are obtained
from the strict mixed source itself; no convergence estimate is assumed. -/
theorem all_dimension_mixedSource_approximating_cauchy_interval {d : ℕ} {s a b : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (hab : a < b) (D : Set (Space d)) (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D)
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T) (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D)) (h₀ : Lp ℝ 2 (volume.restrict D))
    (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (u : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
    (hsol : ∀ n, IsParabolicSolutionL1H T A a b
      (F₀ + G n) k h₀ (u n) (g n) (h n))
    (hG : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ v : HsZero d s D,
        G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    CauchySeq u ∧ UniformCauchySeqOn h atTop (Icc a b) := by
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨C, hC, hdata⟩ :=
    allDimensionMixedInterval_functional_data hs hdNat q r hq hr hgap
  obtain ⟨R, _, _, _, hforData⟩ := hdata a b hab D hD hbD
  obtain ⟨F, Fₙ, hprops⟩ := hforData f hf hN
  have hFₙpair := hprops.2.2.2.1
  have hFₙtendsto : Tendsto Fₙ atTop (𝓝 F) := hprops.2.2.2.2
  apply parabolic_approximations_cauchy_of_pairing_absorption T A hab F₀ k h₀
    G u g h hsol
  intro ε hε
  let e : ℕ × ℕ → ℝ := fun p => ‖Fₙ p.1 - Fₙ p.2‖ ^ 2 / (4 * ε)
  have he0 : ∀ p, 0 ≤ e p := by
    intro p
    dsimp [e]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hdiff : Tendsto (fun p : ℕ × ℕ => Fₙ p.1 - Fₙ p.2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h : Tendsto (fun p : ℕ × ℕ => Fₙ p.1 - Fₙ p.2)
        (atTop ×ˢ atTop) (𝓝 (F - F)) :=
      (hFₙtendsto.comp tendsto_fst).sub (hFₙtendsto.comp tendsto_snd)
    rw [sub_self] at h
    exact h
  have he : Tendsto e (atTop ×ˢ atTop) (𝓝 0) := by
    dsimp [e]
    simpa only [Function.comp_def, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_div] using
        ((hdiff.norm.pow 2).div_const (4 * ε))
  refine ⟨e, he0, he, ?_⟩
  intro n m M hM hh t ht
  have hdif : IsParabolicSolutionL1H T A a b (G n - G m) 0 0
      (u n - u m) (g n - g m) (h n - h m) := by
    exact allDimensionMixedInterval_sub_common_solution (hsol n) (hsol m)
  have hsd : 0 ≤ (d : ℝ) + 2 * s :=
    add_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hs.1.le)
  have hex : ∃ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
      U.val.1 = u n - u m ∧ ParabolicEnergy.Represents U w :=
    hdif.parabolicEnergy_representative hsd hD hbD hT
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hex
  let hexw := Classical.choose_spec hex
  let w : SpaceTime d → ℝ := Classical.choose hexw
  have hwdata := Classical.choose_spec hexw
  have hU : U.val.1 = u n - u m := hwdata.1
  have hw : ParabolicEnergy.Represents U w := hwdata.2
  let S : Set ℝ := Ioo a t
  have hSI : S ⊆ Ioo a b := fun τ hτ => ⟨hτ.1, hτ.2.trans_le ht.2⟩
  let W : ParabolicEnergy d s D (Ioo a b) := U.timeIndicator S measurableSet_Ioo
  have hwW : ParabolicEnergy.Represents W ((S ×ˢ (univ : Set (Space d))).indicator w) := by
    exact ParabolicEnergy.represents_timeIndicator hw S measurableSet_Ioo
  have hfulln := hFₙpair n U w hw
  have hfullm := hFₙpair m U w hw
  have hcutn := hFₙpair n W ((S ×ˢ (univ : Set (Space d))).indicator w) hwW
  have hcutm := hFₙpair m W ((S ×ˢ (univ : Set (Space d))).indicator w) hwW
  let fₙ : SpaceTime d → ℝ := boundedSourceApprox (hf.mk f) n
  let fₘ : SpaceTime d → ℝ := boundedSourceApprox (hf.mk f) m
  have hAEₙ : (fun z => fₙ z * ((S ×ˢ (univ : Set (Space d))).indicator w z)) =ᵐ[
      volume.restrict (Ioo a b ×ˢ D)]
        (S ×ˢ (univ : Set (Space d))).indicator (fun z => fₙ z * w z) := by
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ S ×ˢ (univ : Set (Space d)) <;>
      simp [Set.indicator, hz]
  have hAEₘ : (fun z => fₘ z * ((S ×ˢ (univ : Set (Space d))).indicator w z)) =ᵐ[
      volume.restrict (Ioo a b ×ˢ D)]
        (S ×ˢ (univ : Set (Space d))).indicator (fun z => fₘ z * w z) := by
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ S ×ˢ (univ : Set (Space d)) <;>
      simp [Set.indicator, hz]
  have hcutIntegralN := integral_timeZeroExtend_pair measurableSet_Ioo hSI D
    fₙ w fₙ hcutn.1 hAEₙ
  have hSn := hcutIntegralN.1
  have hvalSn := hcutIntegralN.2
  have hcutIntegralM := integral_timeZeroExtend_pair measurableSet_Ioo hSI D
    fₘ w fₘ hcutm.1 hAEₘ
  have hSm := hcutIntegralM.1
  have hvalSm := hcutIntegralM.2
  have hvalDiff : (Fₙ n - Fₙ m) W =
      ∫ z in S ×ˢ D, (fₙ z - fₘ z) * w z := by
    rw [_root_.sub_apply, hcutn.2, hcutm.2, hvalSn, hvalSm,
      ← integral_sub hSn hSm]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by ring
  have hdual := parabolicEnergy_dualPair_sub_eq_spacetime_restrict hSI
    (G n) (G m) fₙ fₘ (hG n) (hG m) U w hw hfulln.1 hfullm.1
  have heq := parabolicEnergy_dualPairDifference_interval_eq (G n) (G m) U
    (u n - u m) hU t ht.1
  have hpairEq : (∫ τ in a..t, (G n - G m) τ ((u n - u m) τ)) =
      (Fₙ n - Fₙ m) W := by
    calc
      _ = ∫ τ in S, ParabolicEnergy.dualPairDifference (G n) (G m) U τ :=
        heq.symm
      _ = ∫ z in S ×ˢ D, (fₙ z - fₘ z) * w z := by exact hdual
      _ = (Fₙ n - Fₙ m) W := hvalDiff.symm
  have hoperator : |∫ τ in a..t, (G n - G m) τ ((u n - u m) τ)| ≤
      ‖Fₙ n - Fₙ m‖ * ‖W‖ := by
    rw [hpairEq, ← Real.norm_eq_abs]
    exact (Fₙ n - Fₙ m).le_opNorm W
  have hYoung : ‖Fₙ n - Fₙ m‖ * ‖W‖ ≤ ε * ‖W‖ ^ 2 + e (n, m) := by
    exact allDimensionMixedInterval_young _ _ ε hε
  have hmain : |∫ τ in a..t, (G n - G m) τ ((u n - u m) τ)| ≤
      ε * ‖W‖ ^ 2 + e (n, m) := hoperator.trans hYoung
  have hh' : ∀ τ ∈ Icc a b, ‖(h n - h m) τ‖ ≤ M := hh
  have hcut := hdif.energyIntersection_cutoff_sq_le hD hT U hU M hM hh'
    S measurableSet_Ioo
  have hbound : ε * ‖W‖ ^ 2 + e (n, m) ≤
      ε * (‖u n - u m‖ ^ 2 + M ^ 2) + e (n, m) :=
    add_le_add (mul_le_mul_of_nonneg_left hcut hε.le) (le_refl _)
  exact hmain.trans hbound

/-- Strong convergence of arbitrary-interval approximations retains the
continuous compatible H trace and the prescribed initial datum at `a`. -/
theorem all_dimension_mixedSource_approximating_energy_limit_interval {d : ℕ} {s a b : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (hab : a < b) (D : Set (Space d)) (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D)
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T) (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D)) (h₀ : Lp ℝ 2 (volume.restrict D))
    (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (u : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
    (hsol : ∀ n, IsParabolicSolutionL1H T A a b
      (F₀ + G n) k h₀ (u n) (g n) (h n))
    (hG : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ v : HsZero d s D,
        G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ (uLimit : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (hLimit : ℝ → Lp ℝ 2 (volume.restrict D)),
      Tendsto u atTop (𝓝 uLimit) ∧
      TendstoUniformlyOn h hLimit atTop (Icc a b) ∧
      ContinuousOn hLimit (Icc a b) ∧
      hLimit =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion (uLimit t)) ∧ hLimit a = h₀ := by
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let : CompleteSpace (HsZero d s D) := T.completeV
  let : CompleteSpace (Lp ℝ 2 (volume.restrict D)) := T.completeH
  have hc : CauchySeq u ∧ UniformCauchySeqOn h atTop (Icc a b) :=
    all_dimension_mixedSource_approximating_cauchy_interval hs hdNat q r hq hr hgap
      hab D hD hbD T A hT f hf hN F₀ k h₀ G u g h hsol hG
  apply energyPath_limit_of_cauchy T a b hab u h
    (fun n => (hsol n).2.2.2.1) (fun n => (hsol n).2.2.2.2.1)
    hc.1 hc.2 h₀
  have heq : (fun n => h n a) = (fun _ : ℕ => h₀) :=
    funext fun n => (hsol n).2.2.2.2.2
  rw [heq]
  exact tendsto_const_nhds

private theorem allDimensionMixedInterval_select_approximation_family
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T) (hab : a < b)
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (hs : 0 < s) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    ∃ (G : ℕ → Lp (V →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (u : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (V →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n)) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
        G n t v = ∫ x in D,
          boundedSourceApprox (hf.mk f) n (t, x) * (T.inclusion v) x) := by
  obtain ⟨_, _, G, u, g, h, _, _, _, _, _, _, _, hfamily, _, _, _⟩ :=
    all_dimension_mixedSource_approximating_solutions T A hab hD hbD hs hdNat q r hq hr hgap
      f hf hN F₀ k hk h₀
  refine ⟨G, u, g, h, ?_, ?_⟩
  · intro n
    exact (hfamily n).1
  · intro n
    exact (hfamily n).2.1

/-- Arbitrary-interval strict mixed forcing produces a genuine continuous
energy path and the tensor weak equation. The approximating solves are built
on the requested interval, so the arbitrary initial datum is imposed at `a`. -/
theorem all_dimension_mixedSource_exists_tensor_solution_interval {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      MeasurableSet D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
        (A : MeasurableEnergyForm T)
        (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
        (f : SpaceTime d → ℝ)
        (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
        (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
        (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (k : ℝ → Lp ℝ 2 (volume.restrict D))
        (_hk : Integrable k (volume.restrict (Ioo a b)))
        (h₀ : Lp ℝ 2 (volume.restrict D)),
      ∃ (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
        (h : ℝ → Lp ℝ 2 (volume.restrict D))
        (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
        ‖F‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r (Ioo a b) D f).toReal ∧
        ContinuousOn h (Icc a b) ∧
        h =ᵐ[volume.restrict (Ioo a b)]
          (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
        h a = h₀ ∧
        (∀ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents U w →
          Integrable (fun z => f z * w z) (volume.restrict (Ioo a b ×ˢ D)) ∧
          F U = ∫ z in Ioo a b ×ˢ D, f z * w z) ∧
        (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
          (hc : HasCompactSupport η)
          (_hηI : tsupport η ⊆ Ioo a b),
          ∀ v : HsZero d s D,
            -(∫ t in Ioo a b,
                deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
              (∫ t in Ioo a b,
                η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
              (∫ t in Ioo a b, η t * F₀ t v) +
                (∫ t in Ioo a b, η t * T.pivot (k t) v) +
                F (EnergyIntersection.smoothTensor (V := HsZero d s D)
                  (parabolicEnergyInclusion d s D) (Ioo a b) η
                  hη.continuous hc v)) := by
  obtain ⟨C, hC, hdata⟩ :=
    allDimensionMixedInterval_functional_data hs hdNat q r hq hr hgap
  refine ⟨C, hC, ?_⟩
  intro a b hab D hD hbD
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨R, hR, hDB, htime, hforData⟩ := hdata a b hab D hD hbD
  refine ⟨R, hR, hDB, htime, ?_⟩
  intro T A hT f hf hN F₀ k hk h₀
  obtain ⟨F, Fₙ, hprops⟩ := hforData f hf hN
  have hFbound := hprops.1
  have hFpair := hprops.2.2.1
  have hFₙpair := hprops.2.2.2.1
  have hFₙtendsto : Tendsto Fₙ atTop (𝓝 F) := hprops.2.2.2.2
  have hfamily :
    ∃ (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (u : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n)) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        G n t v = ∫ x in D,
          boundedSourceApprox (hf.mk f) n (t, x) * (T.inclusion v) x) :=
    allDimensionMixedInterval_select_approximation_family
      (V := HsZero d s D) T A hab hD hbD hs.1 hdNat q r hq hr hgap f hf hN F₀ k hk h₀
  let G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := Classical.choose hfamily
  have hfamilyG := Classical.choose_spec hfamily
  let U : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hfamilyG
  have hfamilyU := Classical.choose_spec hfamilyG
  let g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := Classical.choose hfamilyU
  have hfamilyg := Classical.choose_spec hfamilyU
  let hFam : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hfamilyg
  have hfamilyH := Classical.choose_spec hfamilyg
  have hsol : ∀ n, IsParabolicSolutionL1H T A a b
      (F₀ + G n) k h₀ (U n) (g n) (hFam n) := hfamilyH.1
  have hG := hfamilyH.2
  have hG' : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      G n t v = ∫ x in D,
        boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x := by
    intro n
    filter_upwards [hG n] with t ht
    intro v
    simpa only [hT, HsZero.toL2DomainCLM_apply] using ht v
  have hlimit :
    ∃ (uLimit : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (hLimit : ℝ → Lp ℝ 2 (volume.restrict D)),
      Tendsto U atTop (𝓝 uLimit) ∧
      TendstoUniformlyOn hFam hLimit atTop (Icc a b) ∧
      ContinuousOn hLimit (Icc a b) ∧
      hLimit =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion (uLimit t)) ∧ hLimit a = h₀ :=
    all_dimension_mixedSource_approximating_energy_limit_interval hs hdNat q r hq hr hgap
      hab D hD hbD T A hT f hf hN F₀ k h₀ G U g hFam hsol hG'
  let u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hlimit
  have hlimitU := Classical.choose_spec hlimit
  let hLimit : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hlimitU
  have hlimitH := Classical.choose_spec hlimitU
  have hU : Tendsto U atTop (𝓝 u) := hlimitH.1
  have hcont : ContinuousOn hLimit (Icc a b) := hlimitH.2.2.1
  have hae : hLimit =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) := hlimitH.2.2.2.1
  have hinit : hLimit a = h₀ := hlimitH.2.2.2.2
  have hpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W :=
    allDimensionMixedInterval_approximation_pairing f hf G hG' Fₙ hFₙpair
  refine ⟨u, hLimit, F, hFbound, hcont, hae, hinit, hFpair, ?_⟩
  intro η hη hc hηI v
  exact parabolic_energyDual_tensor_equation_limit
    (V := HsZero d s D) (H := Lp ℝ 2 (volume.restrict D))
    (K := Lp ℝ 2 (volume : Measure (Space d))) T A
    (parabolicEnergyInclusion d s D) a b F₀ k h₀ G U g hFam hsol u hU
    Fₙ F hFₙtendsto hpair η hη hc hηI v

/-- The arbitrary-interval strict mixed-source solution also satisfies the
energy estimate in the original mixed norm. The source constant and enclosing
radius are selected before source data; the energy constant is selected once
the interval form is fixed, still before any forcing or solution data. -/
theorem all_dimension_mixedSource_exists_bounded_tensor_solution_interval {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source : ℝ, 0 < C_source ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      MeasurableSet D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
        (A : MeasurableEnergyForm T)
        (_hT : T.inclusion = HsZero.toL2DomainCLM s D),
        ∃ C_energy : ℝ, 0 < C_energy ∧
        ∀ (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
          (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (k : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hk : Integrable k (volume.restrict (Ioo a b)))
          (h₀ : Lp ℝ 2 (volume.restrict D)),
        ∃ (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
          (h : ℝ → Lp ℝ 2 (volume.restrict D))
          (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
          (‖u‖ ^ 2 ≤ C_energy * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
            (∫ τ in Ioo a b, ‖k τ‖) ^ 2 +
            (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
              (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2) ∧
            ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C_energy * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
              (∫ τ in Ioo a b, ‖k τ‖) ^ 2 +
              (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2)) ∧
          ‖F‖ ≤ C_source * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D f).toReal ∧
          ContinuousOn h (Icc a b) ∧
          h =ᵐ[volume.restrict (Ioo a b)]
            (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
          h a = h₀ ∧
          (∀ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
            ParabolicEnergy.Represents U w →
            Integrable (fun z => f z * w z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            F U = ∫ z in Ioo a b ×ˢ D, f z * w z) ∧
          (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
            (hc : HasCompactSupport η)
            (_hηI : tsupport η ⊆ Ioo a b),
            ∀ v : HsZero d s D,
              -(∫ t in Ioo a b,
                  deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
                (∫ t in Ioo a b,
                  η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
                (∫ t in Ioo a b, η t * F₀ t v) +
                  (∫ t in Ioo a b, η t * T.pivot (k t) v) +
                  F (EnergyIntersection.smoothTensor (V := HsZero d s D)
                    (parabolicEnergyInclusion d s D) (Ioo a b) η
                    hη.continuous hc v)) := by
  obtain ⟨C_source, hC_source, hSourceGeometry⟩ :=
    allDimensionMixedInterval_functional_data hs hdNat q r hq hr hgap
  refine ⟨C_source, hC_source, ?_⟩
  intro a b hab D hD hbD
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨R, hR, hDB, htime, hforData⟩ := hSourceGeometry a b hab D hD hbD
  refine ⟨R, hR, hDB, htime, ?_⟩
  intro T A hT
  have hsd : 0 ≤ (d : ℝ) + 2 * s :=
    add_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hs.1.le)
  have hEnergyConstant :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (k : ℝ → Lp ℝ 2 (volume.restrict D)) (h₀ : Lp ℝ 2 (volume.restrict D))
        (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
        (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (h : ℝ → Lp ℝ 2 (volume.restrict D))
        (E : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ) (B : ℝ),
      IsParabolicSolutionL1H T A a b (F₀ + G) k h₀ u g h →
      (∀ W : ParabolicEnergy d s D (Ioo a b),
        E W = ∫ τ in Ioo a b, G τ ((W.val.1 : ℝ → HsZero d s D) τ)) →
      ‖E‖ ≤ B →
      ‖u‖ ^ 2 ≤ C * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
        (∫ τ in Ioo a b, ‖k τ‖) ^ 2 + B ^ 2) ∧
      ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
        (∫ τ in Ioo a b, ‖k τ‖) ^ 2 + B ^ 2) :=
    mixedSource_energy_bound_of_energyFunctional hsd hD hbD hab T A hT
  let C_energy : ℝ := Classical.choose hEnergyConstant
  have hC_energy : 0 < C_energy := (Classical.choose_spec hEnergyConstant).1
  have hEnergyData := (Classical.choose_spec hEnergyConstant).2
  refine ⟨C_energy, hC_energy, ?_⟩
  intro f hf hN F₀ k hk h₀
  obtain ⟨F, Fₙ, hprops⟩ := hforData f hf hN
  have hFbound := hprops.1
  have hFₙbound := hprops.2.1
  have hFpair := hprops.2.2.1
  have hFₙpair := hprops.2.2.2.1
  have hFₙtendsto : Tendsto Fₙ atTop (𝓝 F) := hprops.2.2.2.2
  have hfamily :
    ∃ (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (u : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n)) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        G n t v = ∫ x in D,
          boundedSourceApprox (hf.mk f) n (t, x) * (T.inclusion v) x) :=
    allDimensionMixedInterval_select_approximation_family
      (V := HsZero d s D) T A hab hD hbD hs.1 hdNat q r hq hr hgap f hf hN F₀ k hk h₀
  let G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := Classical.choose hfamily
  have hfamilyG := Classical.choose_spec hfamily
  let U : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hfamilyG
  have hfamilyU := Classical.choose_spec hfamilyG
  let g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := Classical.choose hfamilyU
  have hfamilyg := Classical.choose_spec hfamilyU
  let hFam : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hfamilyg
  have hfamilyH := Classical.choose_spec hfamilyg
  have hsol : ∀ n, IsParabolicSolutionL1H T A a b
      (F₀ + G n) k h₀ (U n) (g n) (hFam n) := hfamilyH.1
  have hG := hfamilyH.2
  have hG' : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      G n t v = ∫ x in D,
        boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x := by
    intro n
    filter_upwards [hG n] with t ht
    intro v
    simpa only [hT, HsZero.toL2DomainCLM_apply] using ht v
  have hlimit :
    ∃ (uLimit : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (hLimit : ℝ → Lp ℝ 2 (volume.restrict D)),
      Tendsto U atTop (𝓝 uLimit) ∧
      TendstoUniformlyOn hFam hLimit atTop (Icc a b) ∧
      ContinuousOn hLimit (Icc a b) ∧
      hLimit =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion (uLimit t)) ∧ hLimit a = h₀ :=
    all_dimension_mixedSource_approximating_energy_limit_interval hs hdNat q r hq hr hgap
      hab D hD hbD T A hT f hf hN F₀ k h₀ G U g hFam hsol hG'
  let u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hlimit
  have hlimitU := Classical.choose_spec hlimit
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hlimitU
  have hlimitH := Classical.choose_spec hlimitU
  have hU : Tendsto U atTop (𝓝 u) := hlimitH.1
  have hcont : ContinuousOn h (Icc a b) := hlimitH.2.2.1
  have hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) := hlimitH.2.2.2.1
  have hinit : h a = h₀ := hlimitH.2.2.2.2
  have hpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W :=
    allDimensionMixedInterval_approximation_pairing f hf G hG' Fₙ hFₙpair
  let B : ℝ := C_source * R ^ ((d : ℝ) / 2 + 2 * s -
    (d : ℝ) * invExponent r - 2 * s * invExponent q) *
      (mixedLpNorm q r (Ioo a b) D f).toReal
  have hFₙB : ∀ n, ‖Fₙ n‖ ≤ B := by
    intro n
    simpa only [B] using hFₙbound n
  have happroxBounds : ∀ n,
      ‖U n‖ ^ 2 ≤ C_energy * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
        (∫ τ in Ioo a b, ‖k τ‖) ^ 2 + B ^ 2) ∧
      ∀ t ∈ Icc a b, ‖hFam n t‖ ^ 2 ≤ C_energy * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
        (∫ τ in Ioo a b, ‖k τ‖) ^ 2 + B ^ 2) := by
    intro n
    exact hEnergyData F₀ k h₀ (G n) (U n) (g n) (hFam n) (Fₙ n) B
      (hsol n) (fun W => (hpair n W).symm) (hFₙB n)
  have huBound : ‖u‖ ^ 2 ≤ C_energy * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
      (∫ τ in Ioo a b, ‖k τ‖) ^ 2 + B ^ 2) := by
    apply le_of_tendsto (hU.norm.pow 2)
    exact Filter.Eventually.of_forall fun n => (happroxBounds n).1
  have hhBound : ∀ t ∈ Icc a b,
      ‖h t‖ ^ 2 ≤ C_energy * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
        (∫ τ in Ioo a b, ‖k τ‖) ^ 2 + B ^ 2) := by
    intro t ht
    apply le_of_tendsto (((hlimitH.2.1.tendsto_at ht).norm).pow 2)
    exact Filter.Eventually.of_forall fun n => (happroxBounds n).2 t ht
  refine ⟨u, h, F, ⟨?_, ?_⟩, hFbound, hcont, hae, hinit, hFpair, ?_⟩
  · simpa only [B] using huBound
  · intro t ht
    simpa only [B] using hhBound t ht
  · intro η hη hc hηI v
    exact parabolic_energyDual_tensor_equation_limit
      (V := HsZero d s D) (H := Lp ℝ 2 (volume.restrict D))
      (K := Lp ℝ 2 (volume : Measure (Space d))) T A
      (parabolicEnergyInclusion d s D) a b F₀ k h₀ G U g hFam hsol u hU
      Fₙ F hFₙtendsto hpair η hη hc hηI v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
