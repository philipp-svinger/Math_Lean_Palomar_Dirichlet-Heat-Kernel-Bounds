/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletForwardKernelColumns
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletColumnL2Trace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The physical weak solution and traces on positive transition column windows. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

/-- The data supplied by actual columns for a boundary comparison on an
open time strip with its continuous right face. -/
def HasDirichletColumnTraceOn {d : ℕ} (s : ℝ) (K : Kernel d) (a b : ℝ)
    (Ω : Set (Space d)) (w : SpaceTime d → ℝ) : Prop :=
  IsWeakSolution s K (Ioo a b) Ω w 0 ∧
    ContinuousOn w (Ioc a b ×ˢ Ω) ∧
    (∀ t ∈ Ioo a b, ∀ x, 0 ≤ w (t, x)) ∧
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict Ω), ContinuousOn H (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), (H t : Space d → ℝ) =ᵐ[volume.restrict Ω]
        fun x => w (t, x)

theorem HasDirichletColumnTraceOn.restrict_top {d : ℕ} {s a b c : ℝ} {K : Kernel d}
    {Ω : Set (Space d)} {w : SpaceTime d → ℝ} (h : HasDirichletColumnTraceOn s K a b Ω w)
    (hcb : c ≤ b) : HasDirichletColumnTraceOn s K a c Ω w := by
  obtain ⟨hWeak, hCont, hNonneg, H, hH, hRep⟩ := h
  have hI := Ioo_subset_Ioo (a₁ := a) le_rfl hcb
  exact ⟨IsWeakSolution.restrict_time s K (Ioo a b) (Ioo a c) Ω w 0 hWeak isOpen_Ioo hI,
    hCont.mono (prod_mono (Ioc_subset_Ioc_right hcb) Subset.rfl),
    fun t ht => hNonneg t (hI ht), H, hH.mono (Icc_subset_Icc_right hcb),
    ae_restrict_of_ae_restrict_of_subset hI hRep⟩

/-- Both columns are the canonical forward and reflected transitions,
including the terminal value of the reflected row at original time zero. -/
theorem dirichlet_boundary_column_windows_exist
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
    ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
      (∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) (x y : Ω),
        let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
        let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
        let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
        (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z) →
      (∀ (a b : ℝ) (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1) (y : Ω),
        ∃ w : SpaceTime d → ℝ,
          (∀ t, ∀ ht : t ∈ Ioc a b, ∀ x : Ω,
            w (t, x.val) = (k ⟨(a, t), ⟨ha, ht.1, ht.2.trans hb⟩⟩).density (x, y)) ∧
          ∀ ε ∈ Ioo a b, HasDirichletColumnTraceOn s K ε b Ω w) ∧
      (∀ (b : ℝ) (_hb0 : 0 < b) (hb : b ≤ 1) (x : Ω),
        ∃ w : SpaceTime d → ℝ,
          (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
            w (t, y.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
              sub_lt_self b ht.1, hb⟩⟩).density (x, y)) ∧
          ∀ ε ∈ Ioo (0 : ℝ) b, HasDirichletColumnTraceOn s (reverseKernel 0 b K) ε b Ω w) := by
  intro S P Q k hComp
  constructor
  · intro a b ha hab hb y
    obtain ⟨w, hValues, hZero, hOn⟩ :=
      dirichlet_forward_kernel_columns_with_sections_exist hd hs hs₁ hds hα hαs
        hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp a b ha hab hb y
    refine ⟨w, hValues, ?_⟩
    intro ε hε
    obtain ⟨hWeak, hCont, g, _, hSections⟩ := hOn ε hε
    obtain ⟨H, hH, _, hRep⟩ := dirichlet_column_l2_trace_exists hd hs hs₁ hε.2
      Ω hΩ.1 hBounded hK hlower hupper w g hSections
    refine ⟨hWeak, hCont, ?_, H, hH, hRep⟩
    intro t ht x
    let ht' : t ∈ Ioc a b := ⟨hε.1.trans ht.1, ht.2.le⟩
    by_cases hx : x ∈ Ω
    · rw [hValues t ht' ⟨x, hx⟩]
      exact (k _).nonnegative _
    · rw [hZero (t, x) (fun hz => hx hz.2)]
  · intro b hb0 hb x
    obtain ⟨w, hValues, hZero, hOn⟩ :=
      dirichlet_reversed_kernel_columns_with_sections_exist hd hs hs₁ hds hα hαs
        hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp b hb0 hb x
    refine ⟨w, hValues, ?_⟩
    intro ε hε
    obtain ⟨hWeak, hCont, g, _, hSections⟩ := hOn ε hε
    obtain ⟨H, hH, _, hRep⟩ := dirichlet_column_l2_trace_exists hd hs hs₁ hε.2
      Ω hΩ.1 hBounded (IsEllipticKernel.reverse hK 0 b) hlower hupper w g hSections
    refine ⟨hWeak, hCont, ?_, H, hH, hRep⟩
    intro t ht y
    let ht' : t ∈ Ioc (0 : ℝ) b := ⟨hε.1.trans ht.1, ht.2.le⟩
    by_cases hy : y ∈ Ω
    · rw [hValues t ht' ⟨y, hy⟩]
      exact (k _).nonnegative _
    · rw [hZero (t, y) (fun hz => hy hz.2)]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
