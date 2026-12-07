/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalZeroRegionalEnergy

/-! Genuine all-time spatial sections of a continuous L² trace give a literal
time supremum bound, including on arbitrary sets under local zero exterior data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A genuine section at every time identifies the spatial norm with its
continuous L² trace, so the trace supremum bounds the literal time supremum. -/
theorem traceSectionSup_localZero_spatial_eLpNorm_sq_bound
    {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    (D N : Set (Space d)) (hD : MeasurableSet D)
    (w : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hh : ContinuousOn h (Icc a b))
    (hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => w (t, x)) = h t)
    (hzero : ∀ t x, x ∉ D → w (t, x) = 0) :
    (∀ t ∈ Icc a b,
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict N)) ^ 2 ≤
        ENNReal.ofReal (2 * traceWeightedSup a b (fun _ => (1 : ℝ)) h)) ∧
    (⨆ t : ℝ, ⨆ (_ht : t ∈ Icc a b),
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict N)) ^ 2) ≤
        ENNReal.ofReal (2 * traceWeightedSup a b (fun _ => (1 : ℝ)) h) ∧
    (⨆ t : ℝ, ⨆ (_ht : t ∈ Icc a b),
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict N)) ^ 2) < ∞ := by
  have hspec := traceWeightedSup_spec hab (fun _ : ℝ => (1 : ℝ)) continuous_const h hh
  have hpointwise : ∀ t ∈ Icc a b,
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict N)) ^ 2 ≤
        ENNReal.ofReal (2 * traceWeightedSup a b (fun _ => (1 : ℝ)) h) := by
    intro t ht
    obtain ⟨hm, htrace⟩ := hsections t ht
    have hzeroD : (fun x => w (t, x)) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
      apply ae_restrict_of_forall_mem hD.compl
      intro x hx
      exact hzero t x hx
    have hsubset : N \ D ⊆ Dᶜ := by
      intro x hx
      exact hx.2
    have hzeroN : (fun x => w (t, x)) =ᵐ[(volume : Measure (Space d)).restrict (N \ D)] 0 :=
      hzeroD.filter_mono (ae_mono (Measure.restrict_mono hsubset le_rfl))
    have hNleD := eLpNorm_localZero_le D N hD (fun x => w (t, x)) hzeroN
    have hnorm : ‖h t‖ =
        (eLpNorm (fun x => w (t, x)) 2 (volume.restrict D)).toReal := by
      calc
        ‖h t‖ = ‖hm.toLp (fun x => w (t, x))‖ := congrArg norm htrace.symm
        _ = _ := Lp.norm_toLp _ hm
    have hnormD : eLpNorm (fun x => w (t, x)) 2 (volume.restrict D) =
        ENNReal.ofReal ‖h t‖ := by
      calc
        _ = ENNReal.ofReal
            (eLpNorm (fun x => w (t, x)) 2 (volume.restrict D)).toReal :=
              (ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne).symm
        _ = _ := by rw [hnorm]
    have htraceBound := hspec.2.1 t ht
    have hnormSq : ‖h t‖ ^ 2 ≤ 2 * traceWeightedSup a b (fun _ => (1 : ℝ)) h := by
      norm_num at htraceBound
      linarith only [htraceBound]
    calc
      _ ≤ (eLpNorm (fun x => w (t, x)) 2 (volume.restrict D)) ^ 2 :=
        pow_le_pow_left' hNleD 2
      _ = ENNReal.ofReal (‖h t‖ ^ 2) := by
        rw [hnormD, ← ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hnormSq
  have hsup : (⨆ t : ℝ, ⨆ (_ht : t ∈ Icc a b),
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict N)) ^ 2) ≤
        ENNReal.ofReal (2 * traceWeightedSup a b (fun _ => (1 : ℝ)) h) := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    exact hpointwise t ht
  exact ⟨hpointwise, hsup, lt_of_le_of_lt hsup ENNReal.ofReal_lt_top⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
