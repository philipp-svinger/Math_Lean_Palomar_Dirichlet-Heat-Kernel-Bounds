/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic weighted temporal bounds for a scalar balance.  The spatial
inequality and coarse signed estimate are explicit inputs; a PDE consumer has
to prove those inputs from its actual power balance. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Interval

private theorem weighted_power_time_intervalIntegral_mono_ae
    {c d : ℝ} (hcd : c ≤ d) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume c d)
    (hg : IntervalIntegrable g volume c d)
    (hfg : ∀ᵐ t ∂(volume.restrict (Ioo c d)), f t ≤ g t) :
    (∫ t in c..d, f t) ≤ ∫ t in c..d, g t := by
  have hfOn : IntegrableOn f (Ioo c d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mp hf
  have hgOn : IntegrableOn g (Ioo c d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mp hg
  have hIoo : (∫ t in Ioo c d, f t) ≤ ∫ t in Ioo c d, g t :=
    integral_mono_ae hfOn hgOn hfg
  calc
    (∫ t in c..d, f t) = ∫ t in Ioo c d, f t := by
      rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ t in Ioo c d, g t := hIoo
    _ = ∫ t in c..d, g t := by
      rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]

private theorem weighted_power_time_trace_bound
    {a b theta B : ℝ} (H E M chi : ℝ → ℝ)
    (htheta0 : theta ≠ 0)
    (hMnonneg : ∀ᵐ t ∂(volume.restrict (Ioo a b)), 0 ≤ M t)
    (hHnonneg : ∀ t ∈ Icc a b, 0 ≤ H t)
    (hHM : ∀ᵐ t ∂(volume.restrict (Ioo a b)), H t ≤ M t)
    (hcoarse : ∀ᵐ t ∂(volume.restrict (Ioo a b)), E t ≤ B * M t)
    (hchiNonneg : ∀ t ∈ Icc a b, 0 ≤ chi t)
    (hchiA : chi a = 0) (hchiB : chi b = 0) :
    let rho : ℝ → ℝ := fun t => -theta * E t
    let K : ℝ → ℝ := fun t => |deriv chi t| + |theta| * B * |chi t|
    let Q : ℝ → ℝ := fun t => ‖M t‖ * K t
    (∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun t => deriv chi t * H t) volume c d ∧
      IntervalIntegrable (fun t => chi t * rho t) volume c d ∧
      chi d * H d - chi c * H c =
        (∫ t in c..d, deriv chi t * H t) + ∫ t in c..d, chi t * rho t) →
    (∀ t : ℝ, 0 ≤ Q t) → IntervalIntegrable Q volume a b →
    IntegrableOn Q (Ioo a b) volume →
    ((∫ t in a..b, (|deriv chi t| + |theta| * B * chi t) * M t) =
      ∫ t in a..b, Q t) →
    ∀ t ∈ Icc a b, chi t * H t ≤
      ∫ τ in a..b, (|deriv chi τ| + |theta| * B * chi τ) * M τ := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  intro rho K Q hweightedOn hQnonneg hQInt hQOn hQtargetIntegral
  let balanceDensity : ℝ → ℝ := fun t => deriv chi t * H t + chi t * rho t
  intro t ht
  rcases lt_or_gt_of_ne htheta0 with hthetaNeg | hthetaPos
  · have hsub : Ioo a t ⊆ Ioo a b := by
      intro s hs
      exact ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hμsub : volume.restrict (Ioo a t) ≤ μ := Measure.restrict_mono hsub le_rfl
    have hHMsub := hHM.filter_mono (ae_mono hμsub)
    have hcoarseSub := hcoarse.filter_mono (ae_mono hμsub)
    have hMsub := hMnonneg.filter_mono (ae_mono hμsub)
    have hlocal := hweightedOn a t le_rfl ht.1 ht.2
    have hlocalInt : IntervalIntegrable balanceDensity volume a t := by
      change IntervalIntegrable
        (fun s => deriv chi s * H s + chi s * rho s) volume a t
      exact hlocal.1.add hlocal.2.1
    have hQlocal : IntervalIntegrable Q volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (hQOn.mono_set hsub)
    have hlocalPoint :
        ∀ᵐ s ∂(volume.restrict (Ioo a t)), balanceDensity s ≤ Q s := by
      filter_upwards [hHMsub, hcoarseSub, hMsub,
        ae_restrict_mem measurableSet_Ioo] with s hHs hEs hMs hs
      have hsIcc : s ∈ Icc a b :=
        ⟨le_of_lt hs.1, le_trans hs.2.le ht.2⟩
      have hHpos := hHnonneg s hsIcc
      have hχpos := hchiNonneg s hsIcc
      have hthetaAbs : -theta = |theta| := by rw [abs_of_neg hthetaNeg]
      have hderivTerm : deriv chi s * H s ≤ |deriv chi s| * M s := by
        calc
          deriv chi s * H s ≤ |deriv chi s| * H s :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hHpos
          _ ≤ |deriv chi s| * M s :=
            mul_le_mul_of_nonneg_left hHs (abs_nonneg _)
      have hchiE : chi s * E s ≤ chi s * (B * M s) :=
        mul_le_mul_of_nonneg_left hEs hχpos
      have hrhoTerm : chi s * rho s ≤ |theta| * B * chi s * M s := by
        calc
          chi s * rho s = |theta| * (chi s * E s) := by
            dsimp [rho]
            rw [hthetaAbs]
            ring
          _ ≤ |theta| * (chi s * (B * M s)) :=
            mul_le_mul_of_nonneg_left hchiE (abs_nonneg _)
          _ = |theta| * B * chi s * M s := by ring
      change deriv chi s * H s + chi s * rho s ≤ Q s
      calc
        deriv chi s * H s + chi s * rho s ≤
            |deriv chi s| * M s + |theta| * B * chi s * M s :=
          add_le_add hderivTerm hrhoTerm
        _ = Q s := by
          dsimp [Q, K]
          rw [abs_of_nonneg hMs, abs_of_nonneg hχpos]
          ring
    have htrace : chi t * H t = ∫ s in a..t, balanceDensity s := by
      have hsum : (∫ s in a..t, balanceDensity s) =
          (∫ s in a..t, deriv chi s * H s) +
            ∫ s in a..t, chi s * rho s := by
        simpa only [balanceDensity, Pi.add_def] using
          (intervalIntegral.integral_add hlocal.1 hlocal.2.1)
      calc
        chi t * H t = chi t * H t - chi a * H a := by rw [hchiA]; simp
        _ = (∫ s in a..t, deriv chi s * H s) +
              ∫ s in a..t, chi s * rho s := hlocal.2.2
        _ = ∫ s in a..t, balanceDensity s := hsum.symm
    calc
      chi t * H t = ∫ s in a..t, balanceDensity s := htrace
      _ ≤ ∫ s in a..t, Q s :=
        weighted_power_time_intervalIntegral_mono_ae ht.1 hlocalInt hQlocal hlocalPoint
      _ ≤ ∫ s in a..b, Q s :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall hQnonneg) hQInt
      _ = ∫ τ in a..b, (|deriv chi τ| + |theta| * B * chi τ) * M τ :=
        hQtargetIntegral.symm
  · have hthetaPos' : 0 < theta := hthetaPos
    have hsub : Ioo t b ⊆ Ioo a b := by
      intro s hs
      exact ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩
    have hμsub : volume.restrict (Ioo t b) ≤ μ := Measure.restrict_mono hsub le_rfl
    have hHMsub := hHM.filter_mono (ae_mono hμsub)
    have hcoarseSub := hcoarse.filter_mono (ae_mono hμsub)
    have hMsub := hMnonneg.filter_mono (ae_mono hμsub)
    have hlocal := hweightedOn t b ht.1 ht.2 le_rfl
    have hlocalInt : IntervalIntegrable balanceDensity volume t b := by
      change IntervalIntegrable
        (fun s => deriv chi s * H s + chi s * rho s) volume t b
      exact hlocal.1.add hlocal.2.1
    have hnegLocalInt : IntervalIntegrable (fun s => -balanceDensity s) volume t b :=
      hlocalInt.neg
    have hQlocal : IntervalIntegrable Q volume t b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2).mpr
        (hQOn.mono_set hsub)
    have hlocalPoint :
        ∀ᵐ s ∂(volume.restrict (Ioo t b)), -balanceDensity s ≤ Q s := by
      filter_upwards [hHMsub, hcoarseSub, hMsub,
        ae_restrict_mem measurableSet_Ioo] with s hHs hEs hMs hs
      have hsIcc : s ∈ Icc a b :=
        ⟨le_trans ht.1 (le_of_lt hs.1), hs.2.le⟩
      have hHpos := hHnonneg s hsIcc
      have hχpos := hchiNonneg s hsIcc
      have hthetaAbs : theta = |theta| := (abs_of_pos hthetaPos').symm
      have hderivTerm : -(deriv chi s * H s) ≤ |deriv chi s| * M s := by
        calc
          -(deriv chi s * H s) = (-deriv chi s) * H s := by ring
          _ ≤ |deriv chi s| * H s := by
            apply mul_le_mul_of_nonneg_right _ hHpos
            calc
              -deriv chi s ≤ |-deriv chi s| := le_abs_self _
              _ = |deriv chi s| := abs_neg _
          _ ≤ |deriv chi s| * M s :=
            mul_le_mul_of_nonneg_left hHs (abs_nonneg _)
      have hchiE : chi s * E s ≤ chi s * (B * M s) :=
        mul_le_mul_of_nonneg_left hEs hχpos
      have hrhoTerm : -(chi s * rho s) ≤ |theta| * B * chi s * M s := by
        calc
          -(chi s * rho s) = theta * (chi s * E s) := by
            dsimp [rho]
            ring
          _ = |theta| * (chi s * E s) := by rw [← hthetaAbs]
          _ ≤ |theta| * (chi s * (B * M s)) :=
            mul_le_mul_of_nonneg_left hchiE (abs_nonneg _)
          _ = |theta| * B * chi s * M s := by ring
      change -(deriv chi s * H s + chi s * rho s) ≤ Q s
      calc
        -(deriv chi s * H s + chi s * rho s) ≤
            |deriv chi s| * M s + |theta| * B * chi s * M s := by
          rw [neg_add]
          exact add_le_add hderivTerm hrhoTerm
        _ = Q s := by
          dsimp [Q, K]
          rw [abs_of_nonneg hMs, abs_of_nonneg hχpos]
          ring
    have htrace : chi t * H t = ∫ s in t..b, -balanceDensity s := by
      have hsum : (∫ s in t..b, balanceDensity s) =
          (∫ s in t..b, deriv chi s * H s) +
            ∫ s in t..b, chi s * rho s := by
        simpa only [balanceDensity, Pi.add_def] using
          (intervalIntegral.integral_add hlocal.1 hlocal.2.1)
      calc
        chi t * H t = -(chi b * H b - chi t * H t) := by rw [hchiB]; ring
        _ = -((∫ s in t..b, deriv chi s * H s) +
              ∫ s in t..b, chi s * rho s) := by rw [hlocal.2.2]
        _ = -(∫ s in t..b, balanceDensity s) := by rw [hsum]
        _ = ∫ s in t..b, -balanceDensity s := by rw [intervalIntegral.integral_neg]
    calc
      chi t * H t = ∫ s in t..b, -balanceDensity s := htrace
      _ ≤ ∫ s in t..b, Q s :=
        weighted_power_time_intervalIntegral_mono_ae ht.2
          hnegLocalInt hQlocal hlocalPoint
      _ ≤ ∫ s in a..b, Q s :=
        intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
          (Filter.Eventually.of_forall hQnonneg) hQInt
      _ = ∫ τ in a..b, (|deriv chi τ| + |theta| * B * chi τ) * M τ :=
        hQtargetIntegral.symm

private theorem weighted_power_time_dissipation_bound
    {a b theta alpha C : ℝ} (H E M D chi : ℝ → ℝ)
    (hab : a < b) (htheta0 : theta ≠ 0)
    (hEInt : IntervalIntegrable E volume a b)
    (hMInt : IntervalIntegrable M volume a b)
    (hDInt : IntervalIntegrable D volume a b)
    (hHnonneg : ∀ t ∈ Icc a b, 0 ≤ H t)
    (hHM : ∀ᵐ t ∂(volume.restrict (Ioo a b)), H t ≤ M t)
    (hspatial : ∀ᵐ t ∂(volume.restrict (Ioo a b)), alpha * D t ≤ -E t + C * M t)
    (hchi : ContDiff ℝ 1 chi) (hchiNonneg : ∀ t ∈ Icc a b, 0 ≤ chi t)
    (hchiA : chi a = 0) (hchiB : chi b = 0) :
    let rho : ℝ → ℝ := fun t => -theta * E t
    (IntervalIntegrable (fun t => deriv chi t * H t) volume a b ∧
      IntervalIntegrable (fun t => chi t * rho t) volume a b ∧
      chi b * H b - chi a * H a =
        (∫ t in a..b, deriv chi t * H t) + ∫ t in a..b, chi t * rho t) →
    alpha * (∫ τ in a..b, chi τ * D τ) ≤
      (1 / |theta|) * (∫ τ in a..b, |deriv chi τ| * M τ) +
        C * (∫ τ in a..b, chi τ * M τ) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  intro rho hweightedFull
  have hchiE : IntervalIntegrable (fun t => chi t * E t) volume a b :=
    hEInt.continuousOn_mul hchi.continuous.continuousOn
  have hchiM : IntervalIntegrable (fun t => chi t * M t) volume a b :=
    hMInt.continuousOn_mul hchi.continuous.continuousOn
  have hchiD : IntervalIntegrable (fun t => chi t * D t) volume a b :=
    hDInt.continuousOn_mul hchi.continuous.continuousOn
  have hAbsDerivM : IntervalIntegrable
      (fun t => |deriv chi t| * M t) volume a b :=
    hMInt.continuousOn_mul hchi.continuous_deriv_one.continuousOn.abs
  have hscaledChiDInt : IntervalIntegrable
      (fun t => alpha * (chi t * D t)) volume a b := hchiD.const_mul alpha
  have hspatialWeightedInt : IntervalIntegrable
      (fun t => -(chi t * E t) + C * (chi t * M t)) volume a b :=
    by simpa only [Pi.neg_def, Pi.add_def] using
      hchiE.neg.add (hchiM.const_mul C)
  have hspatialWeighted :
      ∀ᵐ t ∂μ, alpha * (chi t * D t) ≤ -(chi t * E t) + C * (chi t * M t) := by
    filter_upwards [hspatial, ae_restrict_mem measurableSet_Ioo] with t hsp ht
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hχt := hchiNonneg t htIcc
    calc
      alpha * (chi t * D t) = chi t * (alpha * D t) := by ring
      _ ≤ chi t * (-E t + C * M t) :=
        mul_le_mul_of_nonneg_left hsp hχt
      _ = -(chi t * E t) + C * (chi t * M t) := by ring
  have hspatialIntegral := weighted_power_time_intervalIntegral_mono_ae hab.le
    hscaledChiDInt hspatialWeightedInt hspatialWeighted
  let X : ℝ := ∫ t in a..b, deriv chi t * H t
  let Y : ℝ := ∫ t in a..b, chi t * E t
  let Z : ℝ := ∫ t in a..b, |deriv chi t| * M t
  let U : ℝ := ∫ t in a..b, chi t * M t
  let V : ℝ := ∫ t in a..b, chi t * D t
  have hρweighted : (∫ t in a..b, chi t * rho t) = -theta * Y := by
    calc
      _ = ∫ t in a..b, (-theta) * (chi t * E t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp [rho]
        ring
      _ = -theta * Y := by rw [intervalIntegral.integral_const_mul]
  have hbalanceChi : 0 =
      (∫ t in a..b, deriv chi t * H t) +
        ∫ t in a..b, chi t * rho t := by
    simpa [hchiA, hchiB] using hweightedFull.2.2
  have hXY : X = theta * Y := by
    rw [hρweighted] at hbalanceChi
    dsimp [X, Y]
    linarith only [hbalanceChi]
  have hAbsDerivH : IntervalIntegrable
      (fun t => |deriv chi t * H t|) volume a b := by
    simpa only [Real.norm_eq_abs] using hweightedFull.1.norm
  have hAbsPoint : ∀ᵐ t ∂μ,
      |deriv chi t * H t| ≤ |deriv chi t| * M t := by
    filter_upwards [hHM, ae_restrict_mem measurableSet_Ioo] with t hHt ht
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hHpos := hHnonneg t htIcc
    calc
      |deriv chi t * H t| = |deriv chi t| * H t := by
        rw [abs_mul, abs_of_nonneg hHpos]
      _ ≤ |deriv chi t| * M t :=
        mul_le_mul_of_nonneg_left hHt (abs_nonneg _)
  have hXabs : |X| ≤ Z := by
    dsimp [X, Z]
    calc
      |∫ t in a..b, deriv chi t * H t| =
          ‖∫ t in a..b, deriv chi t * H t‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ t in a..b, ‖deriv chi t * H t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab.le
      _ = ∫ t in a..b, |deriv chi t * H t| := by
        simp only [Real.norm_eq_abs]
      _ ≤ ∫ t in a..b, |deriv chi t| * M t :=
        weighted_power_time_intervalIntegral_mono_ae hab.le hAbsDerivH hAbsDerivM hAbsPoint
  have hratio : -(X / theta) ≤ (1 / |theta|) * Z := by
    calc
      -(X / theta) ≤ |X / theta| := neg_le_abs _
      _ = |X| / |theta| := by rw [abs_div]
      _ ≤ Z / |theta| := div_le_div_of_nonneg_right hXabs (abs_nonneg theta)
      _ = (1 / |theta|) * Z := by ring
  have hYeq : Y = X / theta := by
    field_simp [htheta0]
    nlinarith only [hXY]
  have hnegY : -Y ≤ (1 / |theta|) * Z := by
    rw [hYeq]
    exact hratio
  have hspatialRaw : alpha * V ≤ -Y + C * U := by
    calc
      alpha * V = ∫ t in a..b, alpha * (chi t * D t) := by
        dsimp [V]
        rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ t in a..b, (-(chi t * E t) + C * (chi t * M t)) :=
        hspatialIntegral
      _ = -Y + C * U := by
        dsimp [Y, U]
        have hadd := intervalIntegral.integral_add hchiE.neg (hchiM.const_mul C)
        simpa only [Pi.neg_def, Pi.add_def, intervalIntegral.integral_neg,
          intervalIntegral.integral_const_mul] using hadd
  have hspatialFinal : alpha * V ≤ (1 / |theta|) * Z + C * U := by
    calc
      alpha * V ≤ -Y + C * U := hspatialRaw
      _ ≤ (1 / |theta|) * Z + C * U := add_le_add hnegY le_rfl
  simpa [U, V, Z] using hspatialFinal

/-- The two weighted temporal estimates for an ordered scalar endpoint
balance.  In applications to powers, `alpha * D ≤ -E + C*M` is the actual
spatial energy input and `E ≤ B*M` is a separate coarse signed input. -/
theorem weighted_power_time_bounds
    {a b theta alpha B C : ℝ} (H E M D chi : ℝ → ℝ)
    (hab : a < b) (htheta0 : theta ≠ 0) (halpha : 0 < alpha)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hEInt : IntervalIntegrable E volume a b)
    (hMInt : IntervalIntegrable M volume a b)
    (hMnonneg : ∀ᵐ t ∂(volume.restrict (Ioo a b)), 0 ≤ M t)
    (hHnonneg : ∀ t ∈ Icc a b, 0 ≤ H t)
    (hHM : ∀ᵐ t ∂(volume.restrict (Ioo a b)), H t ≤ M t)
    (hbalance : ∀ r t, a ≤ r → r ≤ t → t ≤ b →
      H t - H r + theta * (∫ τ in r..t, E τ) = 0)
    (hDsm : AEStronglyMeasurable D (volume.restrict (Ioo a b)))
    (hDnonneg : ∀ᵐ t ∂(volume.restrict (Ioo a b)), 0 ≤ D t)
    (hspatial : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      alpha * D t ≤ -E t + C * M t)
    (hcoarse : ∀ᵐ t ∂(volume.restrict (Ioo a b)), E t ≤ B * M t)
    (hchi : ContDiff ℝ 1 chi)
    (hchiNonneg : ∀ t ∈ Icc a b, 0 ≤ chi t)
    (hchiA : chi a = 0) (hchiB : chi b = 0) :
    (∀ t ∈ Icc a b,
      chi t * H t ≤
        ∫ τ in a..b, (|deriv chi τ| + |theta| * B * chi τ) * M τ) ∧
      alpha * (∫ τ in a..b, chi τ * D τ) ≤
        (1 / |theta|) * (∫ τ in a..b, |deriv chi τ| * M τ) +
          C * (∫ τ in a..b, chi τ * M τ) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let rho : ℝ → ℝ := fun t => -theta * E t
  have hEOn : Integrable E μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hEInt
  have hMOn : Integrable M μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hMInt
  -- The spatial inequality and E's integrability produce D's integrability.
  let G : ℝ → ℝ := fun t => (‖E t‖ + C * ‖M t‖) / alpha
  have hGInt : Integrable G μ := by
    dsimp [G]
    exact (hEOn.norm.add (hMOn.norm.const_mul C)).div_const alpha
  have hDdom : ∀ᵐ t ∂μ, ‖D t‖ ≤ G t := by
    filter_upwards [hDnonneg, hspatial] with t hDt hsp
    have hEabs : -E t ≤ ‖E t‖ := by
      calc
        -E t ≤ |-E t| := le_abs_self _
        _ = ‖E t‖ := by rw [abs_neg, Real.norm_eq_abs]
    have hMabs : M t ≤ ‖M t‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    have hupper : alpha * D t ≤ ‖E t‖ + C * ‖M t‖ := by
      calc
        alpha * D t ≤ -E t + C * M t := hsp
        _ ≤ ‖E t‖ + C * ‖M t‖ :=
          add_le_add hEabs (mul_le_mul_of_nonneg_left hMabs hC)
    have hDle : D t ≤ G t := by
      apply (le_div_iff₀ halpha).2
      dsimp [G]
      calc
        D t * alpha = alpha * D t := mul_comm _ _
        _ ≤ ‖E t‖ + C * ‖M t‖ := hupper
    calc
      ‖D t‖ = D t := by rw [Real.norm_eq_abs, abs_of_nonneg hDt]
      _ ≤ G t := hDle
  have hDOn : Integrable D μ := hGInt.mono' hDsm hDdom
  have hDInt : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hDOn
  have hrhoInt : IntervalIntegrable rho volume a b := hEInt.const_mul (-theta)
  have hrhoOn : IntegrableOn rho (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hrhoInt
  -- Rebuild the primitive from the original all-endpoint balance, then use
  -- the production AC and weighted-identity APIs on each closed subinterval.
  have hprimitiveOn : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      ∀ t ∈ uIcc c d, H t = H c + (∫ τ in c..t, rho τ) := by
    intro c d hc hcd hd t ht
    have ht' : t ∈ Icc c d := by
      simpa only [uIcc_of_le hcd] using ht
    have hρeq : (∫ τ in c..t, rho τ) =
        -theta * (∫ τ in c..t, E τ) := by
      dsimp [rho]
      rw [intervalIntegral.integral_const_mul]
    have hbal := hbalance c t hc ht'.1 (le_trans ht'.2 hd)
    have hvalue : H t = H c - theta * (∫ τ in c..t, E τ) := by
      linarith only [hbal]
    calc
      H t = H c - theta * (∫ τ in c..t, E τ) := hvalue
      _ = H c + (∫ τ in c..t, rho τ) := by rw [hρeq]; ring
  have hHac : AbsolutelyContinuousOnInterval H a b :=
    energyBalance_absolutelyContinuous H rho hrhoInt
      (hprimitiveOn a b le_rfl hab.le le_rfl)
  have hHcont : ContinuousOn H (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hHac.continuousOn
  have hweightedOn (c d : ℝ) (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
      IntervalIntegrable (fun t => deriv chi t * H t) volume c d ∧
      IntervalIntegrable (fun t => chi t * rho t) volume c d ∧
      chi d * H d - chi c * H c =
        (∫ t in c..d, deriv chi t * H t) +
          ∫ t in c..d, chi t * rho t := by
    have hIooSub : Ioo c d ⊆ Ioo a b := by
      intro t ht
      exact ⟨lt_of_le_of_lt hc ht.1, lt_of_lt_of_le ht.2 hd⟩
    have hrhoCD : IntervalIntegrable rho volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr
        (hrhoOn.mono_set hIooSub)
    have hIccSub : Icc c d ⊆ Icc a b := by
      intro t ht
      exact ⟨le_trans hc ht.1, le_trans ht.2 hd⟩
    have hderivH_cont :
        ContinuousOn (fun t => deriv chi t * H t) (uIcc c d) := by
      simpa only [uIcc_of_le hcd, Pi.mul_def] using
        (hchi.continuous_deriv_one.continuousOn.mul (hHcont.mono hIccSub))
    have hderivH : IntervalIntegrable (fun t => deriv chi t * H t) volume c d :=
      hderivH_cont.intervalIntegrable
    have hprimitive := hprimitiveOn c d hc hcd hd
    have hraw := energyBalance_weighted_identity H rho hrhoCD hprimitive chi hchi
    exact ⟨hderivH, hraw.2.1, hraw.2.2⟩
  let K : ℝ → ℝ := fun t => |deriv chi t| + |theta| * B * |chi t|
  let Q : ℝ → ℝ := fun t => ‖M t‖ * K t
  have hKcont : ContinuousOn K (Icc a b) := by
    have hderiv : ContinuousOn (fun t => |deriv chi t|) (Icc a b) :=
      hchi.continuous_deriv_one.continuousOn.abs
    have hchiAbs : ContinuousOn (fun t => |chi t|) (Icc a b) :=
      hchi.continuous.continuousOn.abs
    have hconst : ContinuousOn (fun _ : ℝ => |theta| * B) (Icc a b) :=
      continuousOn_const
    exact hderiv.add (hconst.mul hchiAbs)
  have hKnonneg (t : ℝ) : 0 ≤ K t := by
    dsimp [K]
    exact add_nonneg (abs_nonneg _) (mul_nonneg
      (mul_nonneg (abs_nonneg _) hB) (abs_nonneg _))
  have hQnonneg (t : ℝ) : 0 ≤ Q t := by
    dsimp [Q]
    exact mul_nonneg (abs_nonneg _) (hKnonneg t)
  have hKcontU : ContinuousOn K (uIcc a b) := by
    simpa only [uIcc_of_le hab.le] using hKcont
  have hQInt : IntervalIntegrable Q volume a b := hMInt.norm.mul_continuousOn hKcontU
  have hQOn : IntegrableOn Q (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hQInt
  have hQtarget : (fun t => Q t) =ᵐ[μ]
      (fun t => (|deriv chi t| + |theta| * B * chi t) * M t) := by
    filter_upwards [hMnonneg, ae_restrict_mem measurableSet_Ioo] with t hMt ht
    have hχt := hchiNonneg t (Ioo_subset_Icc_self ht)
    dsimp [Q, K]
    rw [abs_of_nonneg hMt, abs_of_nonneg hχt]
    ring
  have hQtargetIntegral :
      (∫ t in a..b, (|deriv chi t| + |theta| * B * chi t) * M t) =
        ∫ t in a..b, Q t := by
    calc
      _ = ∫ t in Ioo a b, (|deriv chi t| + |theta| * B * chi t) * M t := by
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      _ = ∫ t in Ioo a b, Q t := by
        apply integral_congr_ae
        filter_upwards [hQtarget] with t ht
        exact ht.symm
      _ = ∫ t in a..b, Q t := by
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hweightedFull := hweightedOn a b le_rfl hab.le le_rfl
  have htime := weighted_power_time_trace_bound H E M chi htheta0 hMnonneg
    hHnonneg hHM hcoarse hchiNonneg hchiA hchiB hweightedOn hQnonneg hQInt hQOn hQtargetIntegral
  exact ⟨htime, weighted_power_time_dissipation_bound H E M D chi hab htheta0
    hEInt hMInt hDInt hHnonneg hHM hspatial hchi hchiNonneg hchiA hchiB hweightedFull⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
