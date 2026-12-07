/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletRoughUpper
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletForwardKernelColumns
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryProfileFactors

/-! The forward and reflected columns with the same rough pointwise envelope. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational

private theorem rough_column_global_section {d : ℕ} {s t C : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hC : 0 ≤ C)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (y : Space d) (f : Space d → ℝ)
    (hf : ContinuousOn f Ω) (hZero : ∀ x ∉ Ω, f x = 0)
    (hLocal : ∀ x ∈ Ω, 0 ≤ f x ∧ f x ≤ C * wholeSpaceHeatKernelProfile s t x y) :
    Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ C * wholeSpaceHeatKernelProfile s t x y) := by
  have hSub : Measurable (fun x : Ω => f x.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have hOutside : (Ωᶜ.domRestrict f) = fun _ => 0 := funext fun x => hZero x.val x.property
  refine ⟨measurable_of_restrict_of_restrict_compl hΩ.measurableSet hSub ?_, ?_⟩
  · rw [hOutside]
    exact measurable_const
  · intro x
    by_cases hx : x ∈ Ω
    · exact hLocal x hx
    · rw [hZero x hx]
      have hP : 0 ≤ wholeSpaceHeatKernelProfile s t x y := by
        rw [wholeSpaceHeatKernelProfile_eq_div_max hs ht]
        exact div_nonneg ht.le (Real.rpow_nonneg ((norm_nonneg _).trans (le_max_right _ _)) _)
      exact ⟨le_rfl, mul_nonneg hC hP⟩

/-- Both time directions use the rough envelope of the same canonical
kernel. The bounds are stated on the actual zero-exterior sections,
including the terminal value of the reflected equation. -/
theorem dirichlet_rough_column_windows_exist
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
        (_hΩ' : IsOpen Ω') (_hSub : Ω ⊆ Ω')
        (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
        IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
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
          (∀ (a b : ℝ) (ha : 0 ≤ a) (_hab : a < b) (hb : b < 1) (y : Ω),
            ∃ w : SpaceTime d → ℝ,
              (∀ t, ∀ ht : t ∈ Ioc a b, ∀ x : Ω,
                w (t, x.val) = (k ⟨(a, t), ⟨ha, ht.1, ht.2.trans hb.le⟩⟩).density (x, y)) ∧
              (∀ t x, x ∉ Ω → w (t, x) = 0) ∧
              (∀ ε ∈ Ioo a b, IsWeakSolution s K (Ioo ε b) Ω w 0 ∧
                ContinuousOn w (Ioc ε b ×ˢ Ω)) ∧
              ∀ t ∈ Ioc a b, Measurable (fun x => w (t, x)) ∧
                ∀ x, 0 ≤ w (t, x) ∧
                  w (t, x) ≤ C * wholeSpaceHeatKernelProfile s (t - a) x y.val) ∧
          (∀ (b : ℝ) (_hb0 : 0 < b) (hb : b < 1) (x : Ω),
            ∃ w : SpaceTime d → ℝ,
              (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
                w (t, y.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
                  sub_lt_self b ht.1, hb.le⟩⟩).density (x, y)) ∧
              (∀ t y, y ∉ Ω → w (t, y) = 0) ∧
              (∀ ε ∈ Ioo (0 : ℝ) b, IsWeakSolution s (reverseKernel 0 b K) (Ioo ε b) Ω w 0 ∧
                ContinuousOn w (Ioc ε b ×ˢ Ω)) ∧
              ∀ t ∈ Ioc (0 : ℝ) b, Measurable (fun y => w (t, y)) ∧
                ∀ y, 0 ≤ w (t, y) ∧ w (t, y) ≤ C * wholeSpaceHeatKernelProfile s t y x.val) := by
  obtain ⟨C, hC, hRough⟩ :=
    dirichlet_endpoint_rough_upper_exists hd hs hs₁ hds hα hαs hσ hσs hlower hupper
  refine ⟨C, hC, ?_⟩
  intro Ω Ω' hΩ hBounded hΩ' hSub K hK hKH S P Q k hComp
  have hForward := dirichlet_forward_kernel_columns_with_sections_exist hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp
  have hReverse := dirichlet_reversed_kernel_columns_with_sections_exist hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp
  constructor
  · intro a b ha hab hb y
    obtain ⟨w, hValue, hZero, hWeak⟩ := hForward a b ha hab hb.le y
    have hExt (t : ℝ) (x : Space d) (hx : x ∉ Ω) : w (t, x) = 0 :=
      hZero (t, x) (fun hz => hx hz.2)
    refine ⟨w, hValue, hExt, fun ε hε => ⟨(hWeak ε hε).1, (hWeak ε hε).2.1⟩, ?_⟩
    intro t ht
    let ε := (a + t) / 2
    have hε : ε ∈ Ioo a b := by
      constructor <;> dsimp only [ε] <;> linarith only [ht.1, ht.2]
    have htε : t ∈ Ioc ε b := ⟨by dsimp only [ε]; linarith only [ht.1], ht.2⟩
    have hc : ContinuousOn (fun x => w (t, x)) Ω :=
      (hWeak ε hε).2.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨htε, hx⟩)
    apply rough_column_global_section hs (sub_pos.mpr ht.1) hC.le Ω hΩ.1 y.val
      (fun x => w (t, x)) hc (hExt t)
    intro x hx
    let knot : S := ⟨(a, t), ⟨ha, ht.1, ht.2.trans hb.le⟩⟩
    rw [hValue t ht ⟨x, hx⟩]
    exact ⟨(k knot).nonnegative _, hRough ha ht.1 (ht.2.trans_lt hb) le_rfl Ω Ω'
      hΩ hBounded hΩ' hSub K hK hKH (k knot) ⟨x, hx⟩ y⟩
  · intro b hb0 hb x
    obtain ⟨w, hValue, hZero, hWeak⟩ := hReverse b hb0 hb.le x
    have hExt (t : ℝ) (y : Space d) (hy : y ∉ Ω) : w (t, y) = 0 :=
      hZero (t, y) (fun hz => hy hz.2)
    refine ⟨w, hValue, hExt, fun ε hε => ⟨(hWeak ε hε).1, (hWeak ε hε).2.1⟩, ?_⟩
    intro t ht
    let ε := t / 2
    have hε : ε ∈ Ioo (0 : ℝ) b := by
      constructor <;> dsimp only [ε] <;> linarith only [ht.1, ht.2]
    have htε : t ∈ Ioc ε b := ⟨by dsimp only [ε]; linarith only [ht.1], ht.2⟩
    have hc : ContinuousOn (fun y => w (t, y)) Ω :=
      (hWeak ε hε).2.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨htε, hy⟩)
    apply rough_column_global_section hs ht.1 hC.le Ω hΩ.1 x.val (fun y => w (t, y)) hc (hExt t)
    intro y hy
    let knot : S := ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2, sub_lt_self b ht.1, hb.le⟩⟩
    rw [hValue t ht ⟨y, hy⟩]
    refine ⟨(k knot).nonnegative _, ?_⟩
    have h := hRough (sub_nonneg.mpr ht.2) (sub_lt_self b ht.1) hb le_rfl Ω Ω'
      hΩ hBounded hΩ' hSub K hK hKH (k knot) x ⟨y, hy⟩
    rw [show b - (b - t) = t by ring, wholeSpaceHeatKernelProfile_symm hs ht.1] at h
    exact h

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
