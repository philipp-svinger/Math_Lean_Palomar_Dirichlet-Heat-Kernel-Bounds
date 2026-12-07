/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyFormOperators

/-! Uniform bounded-domain forms for a time-dependent elliptic kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

/-- The full fractional graph space is densely embedded in whole-space L². -/
def wholeSpaceEnergyTriple {d : ℕ} (hd : 0 < d) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) :
    HilbertTriple (Hs d s) (Lp ℝ 2 (volume : Measure (Space d))) where
  completeV := inferInstance
  completeH := inferInstance
  separableV := inferInstance
  separableH := by
    have : MeasurableSpace.CountablyGenerated (Space d) := inferInstance
    have : SFinite (volume : Measure (Space d)) := inferInstance
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    have : IsSeparable (volume : Measure (Space d)) := inferInstance
    infer_instance
  inclusion := Hs.toL2CLM s
  inclusion_injective := Hs.toL2_injective s
  inclusion_denseRange := Hs.toL2CLM_denseRange hd s hs hs1

/-- A whole-space elliptic kernel gives a Gårding form with its L² mass explicit. -/
def wholeSpaceKernelForm {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) :
    MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs hs1) := by
  exact {
    form := fun t => hsKernelBilin hd hK hlambda hΛ t
    M := Λ / 2
    α := min («λ» / 2) 1
    ω := 1
    M_nonneg := div_nonneg (le_trans hlambda.le hΛ) (by norm_num)
    α_pos := lt_min (div_pos hlambda (by norm_num)) (by norm_num)
    ω_nonneg := by norm_num
    bound := by
      intro t v w
      simpa only [hsKernelBilin_apply] using
        hsEnergyForm_norm_bound hd hK hlambda hΛ t v w
    measurable := by
      intro v w
      simpa only [hsKernelBilin_apply] using
        measurable_hsEnergyForm_time hd hK hlambda hΛ v w
    garding := by
      intro t v
      have hform := hsEnergyForm_lower_bound hd hK hlambda hΛ t v
      have hnorm := Hs.norm_sq_eq_energy s v
      have hαle : min («λ» / 2) 1 ≤ «λ» / 2 := min_le_left _ _
      have hαone : min («λ» / 2) 1 ≤ 1 := min_le_right _ _
      have he : 0 ≤ (fractionalEnergy s univ univ
        (Hs.toL2 s v : Space d → ℝ)).toReal := ENNReal.toReal_nonneg
      have hl2 : 0 ≤ ‖Hs.toL2 s v‖ ^ 2 := sq_nonneg _
      simp only [one_mul, show (wholeSpaceEnergyTriple hd s hs hs1).inclusion v =
        Hs.toL2 s v from rfl]
      change min («λ» / 2) 1 * ‖v‖ ^ 2 - ‖Hs.toL2 s v‖ ^ 2 ≤
        hsKernelBilin hd hK hlambda hΛ t v v
      rw [hsKernelBilin_apply]
      rw [hnorm]
      nlinarith
  }

/-- Adding one unit of L² mass makes the whole-space kernel form coercive. -/
theorem wholeSpace_massShift_coercive {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) :
    IsCoercive ((wholeSpaceKernelForm hd hs hs1 hK hlambda hΛ).shiftedForm 1 t) := by
  obtain ⟨c, hc, hbound⟩ := hsKernelPlusL2_isCoercive hd hK hlambda hΛ t
  refine ⟨c, hc, ?_⟩
  intro v
  have hv := hbound v
  change c * ‖v‖ * ‖v‖ ≤
    hsKernelBilin hd hK hlambda hΛ t v v + hsL2Bilin s v v at hv
  rw [hsKernelBilin_apply, hsL2Bilin_apply] at hv
  rw [MeasurableEnergyForm.shiftedForm_apply]
  change c * ‖v‖ * ‖v‖ ≤
    hsEnergyForm K t v v + 1 * inner ℝ (Hs.toL2 s v) (Hs.toL2 s v)
  simpa only [one_mul] using hv

set_option maxHeartbeats 800000 in
-- Elaborating the explicit fractional Poincaré constant needs extra heartbeats.
/-- One coercivity constant works for every time on a bounded domain. -/
theorem kernel_uniform_coercivity {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t (v : HsZero d s D),
      c * ‖v‖ ^ 2 ≤ kernelBilin hd hK hlambda hΛ D t v v := by
  obtain ⟨R, hR, hDB⟩ :
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball (0 : Space d) R :=
    hb.subset_ball_lt (0 : ℝ) (0 : Space d)
  let P : ℝ := ((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
      (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
        (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1))) * R ^ (2 * s)
  let c : ℝ := «λ» / (2 * (1 + max 0 P))
  have hden : 0 < 1 + max 0 P := by positivity
  have hc : 0 < c := div_pos hlambda (mul_pos (by norm_num) hden)
  have hscale : c * (1 + max 0 P) = «λ» / 2 := by
    dsimp [c]
    field_simp
  refine ⟨c, hc, ?_⟩
  intro t v
  have hn := hsZero_norm_sq_le_energy hd hs D hD.measurableSet 0 hR hDB v
  have hP : (1 + P) * (fractionalEnergy s univ univ
      (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal ≤
      (1 + max 0 P) * (fractionalEnergy s univ univ
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_right 0 P))
      ENNReal.toReal_nonneg
  calc
    c * ‖v‖ ^ 2 ≤ c * ((1 + max 0 P) * (fractionalEnergy s univ univ
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal) :=
      mul_le_mul_of_nonneg_left (hn.trans hP) hc.le
    _ = («λ» / 2) * (fractionalEnergy s univ univ
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal := by
      rw [← mul_assoc, hscale]
    _ ≤ kernelBilin hd hK hlambda hΛ D t v v := by
      rw [kernelBilin_apply]
      exact hsEnergyForm_lower_bound hd hK hlambda hΛ t (v : Hs d s)

/-- The measurable, uniformly coercive family induced by the kernel on `HsZero`. -/
def kernelEnergyForm {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) :
    MeasurableEnergyForm (energyTriple hd s hs hs1 D hD) := by
  let hco := kernel_uniform_coercivity hd hs D hD hb hK hlambda hΛ
  exact {
    form := fun t => kernelBilin hd hK hlambda hΛ D t
    M := Λ / 2
    α := hco.choose
    ω := 0
    M_nonneg := div_nonneg (le_trans hlambda.le hΛ) (by norm_num)
    α_pos := hco.choose_spec.1
    ω_nonneg := le_refl 0
    bound := by
      intro t v w
      change |kernelBilin hd hK hlambda hΛ D t v w| ≤
        (Λ / 2) * ‖v‖ * ‖w‖
      simpa only [kernelBilin_apply, hsEnergyForm, Submodule.norm_coe] using
        hsEnergyForm_norm_bound hd hK hlambda hΛ t (v : Hs d s) (w : Hs d s)
    measurable := measurable_kernelBilin_time hd hK hlambda hΛ D
    garding := by
      intro t v
      simpa only [zero_mul, sub_zero] using hco.choose_spec.2 t v
  }

/-- Equality as bounded operators into the continuous dual, with no extra factor. -/
theorem kernelEnergyForm_operator_eq {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) :
    (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).formOperator t =
      kernelBilin hd hK hlambda hΛ D t := rfl

/-- The operator evaluates to the half-normalized energy form. -/
theorem kernelEnergyForm_apply {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (v w : HsZero d s D) :
    (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).formOperator t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s))
        (Hs.toL2 s (w : Hs d s)) := by
  change kernelBilin hd hK hlambda hΛ D t v w = _
  exact kernelBilin_apply hd hK hlambda hΛ D t v w

set_option maxHeartbeats 800000 in
-- The time-action formula requires elaborating nested energy and integral expressions.
/-- The dual-valued time action represents the concrete energy form simultaneously
on all energy tests, outside one null set independent of the test. -/
theorem kernelEnergyForm_timeAction_apply_ae {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {μ : Measure ℝ} (u : Lp (HsZero d s D) 2 μ) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    ∀ᵐ t ∂μ, ∀ w : HsZero d s D,
      (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).timeAction μ u t w =
        energyForm K t (Hs.toL2 s (u t : Hs d s))
          (Hs.toL2 s (w : Hs d s)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  filter_upwards [(kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).timeAction_apply_ae u]
    with t ht
  intro w
  exact (congrArg (fun f : HsZero d s D →L[ℝ] ℝ => f w) ht).trans
    (kernelEnergyForm_apply hd hs hs1 D hD hb hK hlambda hΛ t (u t) w)

/-- The bounded-domain kernel family is symmetric at every time. -/
theorem kernelEnergyForm_symmetric {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (v w : HsZero d s D) :
    (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).form t v w =
      (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).form t w v := by
  change kernelBilin hd hK hlambda hΛ D t v w =
    kernelBilin hd hK hlambda hΛ D t w v
  calc
    kernelBilin hd hK hlambda hΛ D t v w =
        energyForm K t (Hs.toL2 s (v : Hs d s))
          (Hs.toL2 s (w : Hs d s)) := kernelBilin_apply hd hK hlambda hΛ D t v w
    _ = energyForm K t (Hs.toL2 s (w : Hs d s))
          (Hs.toL2 s (v : Hs d s)) := energyForm_symm K t _ _
    _ = kernelBilin hd hK hlambda hΛ D t w v :=
      (kernelBilin_apply hd hK hlambda hΛ D t w v).symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
