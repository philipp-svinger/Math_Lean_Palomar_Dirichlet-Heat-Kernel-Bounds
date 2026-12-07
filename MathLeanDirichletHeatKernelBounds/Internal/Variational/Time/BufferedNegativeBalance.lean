/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BufferedPositiveBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BufferedMixedPositiveBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation

/-! Negative-part balance for original buffered public solutions, obtained by
applying the positive-part balance to literal solution and source negations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval

private theorem bufferedNegative_energyForm_neg_left {d : ℕ} (K : Kernel d)
    (t : ℝ) (v w : Space d → ℝ) :
    energyForm K t (fun x => -v x) w = -energyForm K t v w := by
  unfold energyForm
  have hinner (x : Space d) :
      (∫ y,
        ((-v x) - (-v y)) * (w x - w y) * (K t x y).toReal) =
      -(∫ y, (v x - v y) * (w x - w y) * (K t x y).toReal) := by
    have hpoint :
        (fun y : Space d =>
          ((-v x) - (-v y)) * (w x - w y) * (K t x y).toReal) =
        (fun y => -((v x - v y) * (w x - w y) * (K t x y).toReal)) := by
      funext y
      ring
    rw [hpoint, integral_neg]
  have houter :
      (fun x : Space d =>
        ∫ y, ((-v x) - (-v y)) * (w x - w y) * (K t x y).toReal) =
      (fun x => -(∫ y, (v x - v y) * (w x - w y) * (K t x y).toReal)) := by
    funext x
    exact hinner x
  rw [houter, integral_neg]
  ring

private theorem bufferedNegative_mixedNorm_neg {d : ℕ}
    (q r : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d))
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    mixedLpNorm q r I D (fun z => -f z) = mixedLpNorm q r I D f := by
  let fRep := hf.mk f
  have hfRepMeas : Measurable fRep := hf.measurable_mk
  have hfRepAE : f =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)] fRep :=
    hf.ae_eq_mk
  have hneg : (fun z => -f z) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)]
      (fun z => (-1 : ℝ) * fRep z) := by
    filter_upwards [hfRepAE] with z hz
    rw [hz]
    ring
  calc
    _ = mixedLpNorm q r I D (fun z => (-1 : ℝ) * fRep z) :=
      mixedLpNorm_congr_ae q r I D hneg
    _ = ‖(-1 : ℝ)‖ₑ * mixedLpNorm q r I D fRep :=
      mixedLpNorm_smul q r I D (-1) fRep hfRepMeas
    _ = mixedLpNorm q r I D fRep := by simp
    _ = mixedLpNorm q r I D f :=
      (mixedLpNorm_congr_ae q r I D hfRepAE).symm

private theorem bufferedNegative_trace_neg {d : ℕ} {a b : ℝ}
    {D : Set (Space d)} {u : SpaceTime d → ℝ}
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x))) :
    ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      ((-(h τ) : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[volume.restrict D] (fun x =>
        -u (τ, x)) := by
  filter_upwards [htrace] with τ hτ
  have hcoe : ((-(h τ) : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun x => -(h τ : Space d → ℝ) x) := by
    simpa only [Pi.neg_def] using Lp.coeFn_neg (h τ)
  have hτneg : (fun x => -(h τ : Space d → ℝ) x) =ᵐ[volume.restrict D]
      (fun x => -u (τ, x)) := by
    filter_upwards [hτ] with x hx
    exact congrArg Neg.neg hx
  exact hcoe.trans hτneg

private theorem bufferedNegative_form_point {d : ℕ} (K : Kernel d)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    energyForm K t (fun x => -u (t, x))
        (fun x => positivePart (-u (t, x))) =
      -(energyForm K t (fun x => u (t, x))
        (fun x => negativePart (u (t, x)))) := by
  calc
    _ = energyForm K t (fun x => -u (t, x))
          (fun x => negativePart (u (t, x))) := by
      apply energyForm_congr_ae K t Filter.EventuallyEq.rfl
      exact Filter.Eventually.of_forall fun x => rfl
    _ = _ := bufferedNegative_energyForm_neg_left K t
      (fun x => u (t, x)) (fun x => negativePart (u (t, x)))

private theorem bufferedNegative_form_interval {d : ℕ} (K : Kernel d)
    (u : SpaceTime d → ℝ) (r t : ℝ) :
    (∫ τ in r..t, energyForm K τ (fun x => -u (τ, x))
        (fun x => positivePart (-u (τ, x)))) =
      -(∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
        (fun x => negativePart (u (τ, x)))) := by
  calc
    _ = ∫ τ in r..t, -(energyForm K τ (fun x => u (τ, x))
          (fun x => negativePart (u (τ, x)))) := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      exact bufferedNegative_form_point K u τ
    _ = _ := intervalIntegral.integral_neg

private theorem bufferedNegative_source_point {d : ℕ}
    (f u : SpaceTime d → ℝ) (z : SpaceTime d) :
    (-f z) * positivePart (-u z) = -(f z * negativePart (u z)) := by
  change (-f z) * negativePart (u z) = -(f z * negativePart (u z))
  ring

private theorem bufferedNegative_homogeneous_scalar
    {pn p e en : ℝ} (hpot : pn = p) (hform : en = -e)
    (hbalance : p + en = 0) : pn - e = 0 := by
  linarith only [hpot, hform, hbalance]

private theorem bufferedNegative_mixed_scalar
    {pn p e en f fn : ℝ} (hpot : pn = p) (hform : en = -e)
    (hsource : fn = -f) (hbalance : p + en = fn) : pn - e = -f := by
  linarith only [hpot, hform, hsource, hbalance]

/-- An original homogeneous buffered public solution with nonnegative exterior
values has an actual negative-part energy representative and the original form
balance at every closed pair of genuine trace times. -/
theorem publicWeak_zero_buffered_negativePart_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (hExterior : 0 ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] u)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => negativePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = Lp.negPart (h τ)) ∧
      Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => negativePart (u (τ, x)))) (volume.restrict (Ioo a b)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        negativePartPotential (h t) - negativePartPotential (h r) -
          (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
            (fun x => negativePart (u (τ, x)))) = 0 := by
  classical
  let uNeg : SpaceTime d → ℝ := fun z => -u z
  let hNeg : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => -h τ
  have huNeg : IsWeakSolution s K (Ioo a b) D uNeg (fun _ => 0) := by
    simpa only [uNeg, neg_zero] using
      (publicWeak_neg s K (Ioo a b) D u (fun _ => 0) hu)
  have hExteriorNeg : uNeg ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    exact neg_nonpos.mpr hz
  have hcontNeg : ContinuousOn hNeg (Icc a b) := by
    simpa only [hNeg, Pi.neg_def] using hcont.neg
  have htraceNeg : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (hNeg τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => uNeg (τ, x)) := by
    simpa only [hNeg, uNeg, Pi.neg_def] using bufferedNegative_trace_neg h htrace
  have hpositive :=
    publicWeak_zero_buffered_positivePart_balance_all_endpoints
      hd hs0 hs1 hab uNeg huNeg hExteriorNeg hNeg hcontNeg htraceNeg
      hK hlambda hLambda
  let P : ParabolicEnergy d s D (Ioo a b) := Classical.choose hpositive
  have hfacts := Classical.choose_spec hpositive
  have hPRep : ParabolicEnergy.Represents P (fun z => negativePart (u z)) :=
    hfacts.1
  have hPdomain : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (P.val.1 τ) = Lp.negPart (h τ) := by
    simpa only [P, hNeg, positivePartL2, Lp.negPart] using hfacts.2.1
  have hformPositive : Integrable
      (fun τ => energyForm K τ (fun x => uNeg (τ, x))
        (fun x => positivePart (uNeg (τ, x))))
      (volume.restrict (Ioo a b)) := hfacts.2.2.1
  have hformNegative : Integrable
      (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => negativePart (u (τ, x)))) (volume.restrict (Ioo a b)) := by
    have hneg : Integrable (fun τ => -(energyForm K τ (fun x => u (τ, x))
        (fun x => negativePart (u (τ, x))))) (volume.restrict (Ioo a b)) :=
      hformPositive.congr (Filter.Eventually.of_forall fun τ =>
        bufferedNegative_form_point K u τ)
    exact integrable_neg_iff.mp hneg
  refine ⟨P, hPRep, hPdomain, hformNegative, ?_⟩
  intro r t har hrt htb
  have hpot : negativePartPotential (h t) - negativePartPotential (h r) =
      positivePartPotential (hNeg t) - positivePartPotential (hNeg r) := rfl
  have hform := bufferedNegative_form_interval K u r t
  have hbalance := hfacts.2.2.2 r t har hrt htb
  exact bufferedNegative_homogeneous_scalar hpot hform hbalance

/-- An original strict-mixed buffered public solution with nonnegative exterior
values has an actual negative-part energy representative, source/form
integrability, and the original balance at every closed pair of trace times. -/
theorem publicWeak_mixed_buffered_negativePart_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hExterior : 0 ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] u)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hmix : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (hDB : D ⊆ Metric.ball x₀ R)
    (hIR : Ioo a b ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (hN : mixedLpNorm q r (Ioo a b) D f < (∞ : ℝ≥0∞)) :
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => negativePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = Lp.negPart (h τ)) ∧
      Integrable (fun z => f z * negativePart (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => negativePart (u (τ, x)))) (volume.restrict (Ioo a b)) ∧
      ∀ r₀ t, a ≤ r₀ → r₀ ≤ t → t ≤ b →
        negativePartPotential (h t) - negativePartPotential (h r₀) -
          (∫ τ in r₀..t, energyForm K τ (fun x => u (τ, x))
            (fun x => negativePart (u (τ, x)))) =
          -(∫ z in Ioo r₀ t ×ˢ D, f z * negativePart (u z)) := by
  classical
  let uNeg : SpaceTime d → ℝ := fun z => -u z
  let fNeg : SpaceTime d → ℝ := fun z => -f z
  let hNeg : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => -h τ
  have huNeg : IsWeakSolution s K (Ioo a b) D uNeg fNeg := by
    exact publicWeak_neg s K (Ioo a b) D u f hu
  have hExteriorNeg : uNeg ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    exact neg_nonpos.mpr hz
  have hcontNeg : ContinuousOn hNeg (Icc a b) := by
    simpa only [hNeg, Pi.neg_def] using hcont.neg
  have htraceNeg : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (hNeg τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => uNeg (τ, x)) := by
    simpa only [hNeg, uNeg, Pi.neg_def] using bufferedNegative_trace_neg h htrace
  have hf : AEStronglyMeasurable f
      (volume.restrict (Ioo a b ×ˢ D)) := hu.2.2.2.2.1
  have hNneg : mixedLpNorm q r (Ioo a b) D fNeg < (∞ : ℝ≥0∞) := by
    rw [bufferedNegative_mixedNorm_neg q r (Ioo a b) D f hf]
    exact hN
  have hpositive :=
    publicWeak_mixed_buffered_positivePart_balance_all_endpoints
      hd hs0 hs1 hab huNeg hExteriorNeg hNeg hcontNeg htraceNeg
      hK hlambda hLambda hmix q r hq hr hgap R hR t₀ x₀ hDB hIR hNneg
  let P : ParabolicEnergy d s D (Ioo a b) := Classical.choose hpositive
  have hfacts := Classical.choose_spec hpositive
  have hPRep : ParabolicEnergy.Represents P (fun z => negativePart (u z)) :=
    hfacts.1
  have hPdomain : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (P.val.1 τ) = Lp.negPart (h τ) := by
    simpa only [P, hNeg, positivePartL2, Lp.negPart] using hfacts.2.1
  have hsourcePositive : Integrable
      (fun z => fNeg z * positivePart (uNeg z))
      (volume.restrict (Ioo a b ×ˢ D)) := hfacts.2.2.1
  have hsourceNegative : Integrable
      (fun z => -(f z * negativePart (u z)))
      (volume.restrict (Ioo a b ×ˢ D)) :=
    hsourcePositive.congr (Filter.Eventually.of_forall fun z =>
      bufferedNegative_source_point f u z)
  have hsource : Integrable (fun z => f z * negativePart (u z))
      (volume.restrict (Ioo a b ×ˢ D)) := integrable_neg_iff.mp hsourceNegative
  have hformPositive : Integrable
      (fun τ => energyForm K τ (fun x => uNeg (τ, x))
        (fun x => positivePart (uNeg (τ, x))))
      (volume.restrict (Ioo a b)) := hfacts.2.2.2.1
  have hformNegative : Integrable
      (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => negativePart (u (τ, x)))) (volume.restrict (Ioo a b)) := by
    have hneg : Integrable (fun τ => -(energyForm K τ (fun x => u (τ, x))
        (fun x => negativePart (u (τ, x))))) (volume.restrict (Ioo a b)) :=
      hformPositive.congr (Filter.Eventually.of_forall fun τ =>
        bufferedNegative_form_point K u τ)
    exact integrable_neg_iff.mp hneg
  refine ⟨P, hPRep, hPdomain, hsource, hformNegative, ?_⟩
  intro r₀ t har hrt htb
  have hpot : negativePartPotential (h t) - negativePartPotential (h r₀) =
      positivePartPotential (hNeg t) - positivePartPotential (hNeg r₀) := rfl
  have hform := bufferedNegative_form_interval K u r₀ t
  have hsourceInterval :
      (∫ z in Ioo r₀ t ×ˢ D, fNeg z * positivePart (uNeg z)) =
        -(∫ z in Ioo r₀ t ×ˢ D, f z * negativePart (u z)) := by
    calc
      _ = ∫ z in Ioo r₀ t ×ˢ D, -(f z * negativePart (u z)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => bufferedNegative_source_point f u z
      _ = _ := by rw [integral_neg]
  have hbalance := hfacts.2.2.2.2 r₀ t har hrt htb
  exact bufferedNegative_mixed_scalar hpot hform hsourceInterval hbalance

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
