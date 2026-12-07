/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentityCore

/-! Selecting an earlier time in a closed energy balance. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

/-- An exact closed-time balance and a pointwise lower form bound give a
late-time energy estimate. The initial potential is bounded by its average
over the preceding time interval. -/
theorem level_balance_late_interval_le
    {a c b : ℝ} (hac : a < c) (hcb : c ≤ b) (H F E A : ℝ → ℝ)
    (hH : ContinuousOn H (Icc a b))
    (hF : Integrable F (volume.restrict (Ioo a b)))
    (hE : Integrable E (volume.restrict (Ioo a b)))
    (hA : Integrable A (volume.restrict (Ioo a b)))
    (hE₀ : 0 ≤ᵐ[volume.restrict (Ioo a b)] E)
    (hA₀ : 0 ≤ᵐ[volume.restrict (Ioo a b)] A)
    (hCoercive : ∀ᵐ t ∂volume.restrict (Ioo a b), E t ≤ F t + A t)
    (hBalance : ∀ r t, a ≤ r → r ≤ t → t ≤ b →
      H t - H r + (∫ z in r..t, F z) = 0) :
    ∀ t ∈ Icc c b, H t + (∫ z in Ioo c t, E z) ≤
      (∫ z in Ioo a c, H z) / (c - a) + ∫ z in Ioo a b, A z := by
  have hSmall : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
  obtain ⟨r, hr, hMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hac.le) (hH.mono hSmall)
  have hInitial : H r ≤ (∫ z in Ioo a c, H z) / (c - a) := by
    apply (le_div_iff₀ (sub_pos.mpr hac)).mpr
    have hInt : IntegrableOn H (Ioo a c) volume :=
      ((hH.mono hSmall).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hLo : (∫ z in Ioo a c, H r) ≤ ∫ z in Ioo a c, H z :=
      setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hInt measurableSet_Ioo
        (fun z hz => hMin (Ioo_subset_Icc_self hz))
    simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
      Real.volume_real_Ioo_of_le hac.le, mul_comm (c - a)] using hLo
  intro t ht
  have hrt : r ≤ t := hr.2.trans ht.1
  have hSub : Ioo r t ⊆ Ioo a b := Ioo_subset_Ioo hr.1 ht.2
  have hLate : Ioo c t ⊆ Ioo r t := Ioo_subset_Ioo hr.2 le_rfl
  have hMonoE : (∫ z in Ioo c t, E z) ≤ ∫ z in Ioo r t, E z :=
    setIntegral_mono_set (hE.mono_measure (Measure.restrict_mono_set _ hSub))
      (ae_restrict_of_ae_restrict_of_subset hSub hE₀) (ae_of_all _ fun _ hz => hLate hz)
  have hMonoA : (∫ z in Ioo r t, A z) ≤ ∫ z in Ioo a b, A z :=
    setIntegral_mono_set hA hA₀ (ae_of_all _ fun _ hz => hSub hz)
  have hFint := hF.mono_measure (Measure.restrict_mono_set (volume : Measure ℝ) hSub)
  have hAint := hA.mono_measure (Measure.restrict_mono_set (volume : Measure ℝ) hSub)
  have hCoerciveInt : (∫ z in Ioo r t, E z) ≤
      (∫ z in Ioo r t, F z) + ∫ z in Ioo r t, A z := by
    rw [← integral_add hFint hAint]
    exact integral_mono_ae (hE.mono_measure (Measure.restrict_mono_set _ hSub))
      (hFint.add hAint) (ae_restrict_of_ae_restrict_of_subset hSub hCoercive)
  have hExact := hBalance r t hr.1 hrt ht.2
  rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] at hExact
  linarith only [hExact, hCoerciveInt, hMonoE, hMonoA, hInitial]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
