/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TerminalClockMeasure
public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The derivative of a terminal-clock test has the opposite sign. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open MeasureTheory Set
open scoped ContDiff

/-- Pull a physical weak test back to elapsed time, including the distributional
time derivative, full fractional test energy and zero exterior values. -/
theorem weakTest_reflected_interval {d : ℕ}
    (s a b c : ℝ) (Ω : Set (Space d)) {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) Ω φ φt) :
    IsWeakTestFunction s (Ioo (c-b) (c-a)) Ω (fun z => φ (c-z.1,z.2))
      (fun z => -φt (c-z.1,z.2)) := by
  let e := Homeomorph.subLeft c
  let E := e.prodCongr (Homeomorph.refl (Space d))
  let J := Ioo (c-b) (c-a)
  have ht : MeasurePreserving e (volume.restrict J) (volume.restrict (Ioo a b)) :=
    Variational.energyTime_reflect_measurePreserving a b c
  have hz (D : Set (Space d)) : MeasurePreserving E (volume.restrict (J ×ˢ D))
      (volume.restrict (Ioo a b ×ˢ D)) := terminalClock_prod_measurePreserving c a b D
  have hI {t : ℝ} (h : c-t ∈ J) : t ∈ Ioo a b := by
    obtain ⟨h₁,h₂⟩ := h
    constructor <;> linarith
  have hJ {t : ℝ} (h : c-t ∈ Ioo a b) : t ∈ J := by
    obtain ⟨h₁,h₂⟩ := h
    constructor <;> linarith
  obtain ⟨⟨hf,hft,hder⟩,hzero,hcompact,hsupp,hfrac⟩ := hφ
  refine ⟨⟨hf.comp_measurePreserving (hz univ), (hft.comp_measurePreserving (hz univ)).neg, ?_⟩,
    (hz Ωᶜ).quasiMeasurePreserving.ae_eq_comp hzero, hcompact.comp_homeomorph E, ?_, ?_⟩
  · intro η hη hc hS
    have hC : ContDiff ℝ ∞ (fun t : ℝ => η (c-t)) := hη.comp (contDiff_const.sub contDiff_id)
    have hSupp : tsupport (η ∘ e) ⊆ Ioo a b := by
      rw [tsupport_comp_eq_preimage]
      intro t ht
      exact hI (hS ht)
    have hd (t : ℝ) : deriv (η ∘ e) (c-t) = -deriv η t := by
      have he : HasDerivAt (fun x : ℝ => c-x) (-1) (c-t) := (hasDerivAt_id _).const_sub c
      have heq := ((hη.differentiable (by simp)).differentiableAt.hasDerivAt.comp (c-t) he).deriv
      change deriv (η ∘ (fun x : ℝ => c-x)) (c-t) = -deriv η t
      simpa only [sub_sub_cancel, mul_neg_one] using heq
    filter_upwards [hder (η ∘ e) hC (hc.comp_homeomorph e) hSupp] with x hx
    have h₁ := ht.integral_comp e.measurableEmbedding (fun t => φ (t,x) * deriv (η ∘ e) t)
    have h₂ := ht.integral_comp e.measurableEmbedding (fun t => φt (t,x) * (η ∘ e) t)
    change (∫ t in J, φ (c-t,x) * deriv (η ∘ e) (c-t)) = _ at h₁
    change (∫ t in J, φt (c-t,x) * η (c-(c-t))) = _ at h₂
    simp only [hd, mul_neg, integral_neg] at h₁
    simp only [sub_sub_cancel] at h₂
    rw [← h₁, ← h₂] at hx
    simpa only [neg_mul, integral_neg, neg_neg] using neg_inj.mp hx
  · change tsupport (φ ∘ E) ⊆ J ×ˢ univ
    rw [tsupport_comp_eq_preimage]
    intro z hz'
    exact ⟨hJ (hsupp hz').1, mem_univ _⟩
  · have heq := ht.lintegral_comp_emb e.measurableEmbedding
      (fun t => fractionalEnergy s univ univ (fun x => φ (t,x)))
    exact heq.trans_lt hfrac

/-- Elapsed-time specialization at a terminal endpoint. -/
theorem weakTest_terminal_clock_reflection {d : ℕ}
    (s a b : ℝ) (Ω : Set (Space d)) {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) Ω φ φt) :
    IsWeakTestFunction s (Ioo 0 (b-a)) Ω (fun z => φ (b-z.1,z.2))
      (fun z => -φt (b-z.1,z.2)) := by
  simpa only [sub_self] using weakTest_reflected_interval s a b b Ω hφ

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
