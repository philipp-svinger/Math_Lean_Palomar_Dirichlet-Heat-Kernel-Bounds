/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEndpointEvaluations
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousKernelRows
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionMaximum
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionPositivity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation

/-! A single continuous transition density represents both endpoint operators. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped InnerProductSpace

open Classical in
/-- A continuous endpoint density for measurable elliptic kernels on a bounded open domain. -/
theorem dirichlet_endpoint_density_on_interval_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le
    let Q :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le
    ∃ (p : Ω × Ω → ℝ) (F D : Ω → H →L[ℝ] ℝ),
      Continuous p ∧ Continuous F ∧ Continuous D ∧ (∀ z, 0 ≤ p z) ∧
      (∀ f : H, ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, F ⟨x, hx⟩ f = (P f) x) ∧
      (∀ f : H, ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, D ⟨y, hy⟩ f = (Q f) y) ∧
      (let row (x : Ω) (y : Space d) := if hy : y ∈ Ω then p (x, ⟨y, hy⟩) else 0
       let col (y : Ω) (x : Space d) := if hx : x ∈ Ω then p (⟨x, hx⟩, y) else 0
       (∀ x : Ω, MemLp (row x) 2 μ ∧ (∫ y, row x y ∂μ) ≤ 1 ∧
         ∀ g : H, Integrable (fun y => row x y * g y) μ ∧
           F x g = ∫ y, row x y * g y ∂μ) ∧
       ∀ y : Ω, MemLp (col y) 2 μ ∧ (∫ x, col y x ∂μ) ≤ 1 ∧
         ∀ g : H, Integrable (fun x => col y x * g x) μ ∧
           D y g = ∫ x, col y x * g x ∂μ) := by
  intro μ H P Q
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith only [hab]
  have hcb : c < b := by dsimp [c]; linarith only [hab]
  let E := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  let R := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  obtain ⟨_, B, _, hB, _, hBSec⟩ := dirichlet_endpoint_evaluations_on_interval_exist hd hac hs hs₁
    hds hlower hupper
    Ω hΩ hBounded K hK
  obtain ⟨A, _, hA, _, hASec, _⟩ := dirichlet_endpoint_evaluations_on_interval_exist hd hcb hs hs₁
    hds hlower hupper
    Ω hΩ hBounded K hK
  have hAC (g f : H) : ⟪g, E a c hac.le f⟫_ℝ = ⟪R a c hac.le g, f⟫_ℝ := by
    rw [← real_inner_comm g (E a c hac.le f), ← real_inner_comm (R a c hac.le g) f]
    exact dirichlet_evolution_operator_adjoint hd hs hs₁ hac Ω hΩ hBounded
      hK hlower hupper f g
  have hCB (g f : H) : ⟪g, R c b hcb.le f⟫_ℝ = ⟪E c b hcb.le g, f⟫_ℝ :=
    (dirichlet_evolution_operator_adjoint hd hs hs₁ hcb Ω hΩ hBounded
      hK hlower hupper g f).symm
  obtain ⟨p, hp, _, _, hPair, hRows⟩ := continuous_kernel_composition_density_and_columns_exists
    Ω hΩ A hA (E a c hac.le) (R a c hac.le) hAC B hB hBSec
  obtain ⟨q, _, _, _, hSwapPair, hCols⟩ := continuous_kernel_composition_density_and_columns_exists
    Ω hΩ B hB (R c b hcb.le) (E c b hcb.le) hCB A hA hASec
  have hSwap (x y : Ω) : q (y, x) = p (x, y) :=
    (hSwapPair y x).trans ((kernelEvaluationPairing_comm (B y) (A x)).trans (hPair x y).symm)
  let F (x : Ω) : H →L[ℝ] ℝ := (A x).comp (E a c hac.le)
  let D (y : Ω) : H →L[ℝ] ℝ := (B y).comp (R c b hcb.le)
  have hF : Continuous F := hA.clm_comp continuous_const
  have hD : Continuous D := hB.clm_comp continuous_const
  have hFSection (f : H) : ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, F ⟨x, hx⟩ f = (P f) x := by
    have hComp : E c b hcb.le (E a c hac.le f) = P f :=
      evolution_compose (energyTriple hd s hs hs₁ Ω hΩ)
        (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper) a c b hac.le hcb.le f
    filter_upwards [hASec (E a c hac.le f)] with x hx hxΩ
    exact (hx hxΩ).trans (congrArg (fun z : H => z x) hComp)
  have hDSection (f : H) : ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, D ⟨y, hy⟩ f = (Q f) y := by
    have hComp : R a c hac.le (R c b hcb.le f) = Q f :=
      dirichlet_adjoint_evolution_compose hd hs hs₁ hac hcb Ω hΩ hBounded hK hlower hupper f
    filter_upwards [hBSec (R c b hcb.le f)] with y hy hyΩ
    exact (hy hyΩ).trans (congrArg (fun z : H => z y) hComp)
  let row (x : Ω) (y : Space d) := if hy : y ∈ Ω then p (x, ⟨y, hy⟩) else 0
  let col (y : Ω) (x : Space d) := if hx : x ∈ Ω then p (⟨x, hx⟩, y) else 0
  have hCols' (y : Ω) : MemLp (col y) 2 μ ∧
      ∀ g : H, Integrable (fun x => col y x * g x) μ ∧
        D y g = ∫ x, col y x * g x ∂μ := by
    have hColEq : (fun x : Space d => if hx : x ∈ Ω then q (y, ⟨x, hx⟩) else 0) = col y := by
      funext x
      by_cases hx : x ∈ Ω
      · simpa only [col, dite_eq_left hx] using hSwap ⟨x, hx⟩ y
      · simp only [col, dite_eq_right hx]
    let l (x : Space d) := if hx : x ∈ Ω then q (y, ⟨x, hx⟩) else 0
    have hy := hCols y
    change MemLp l 2 μ ∧
      (∀ g : H, Integrable (fun x => l x * g x) μ ∧ D y g = ∫ x, l x * g x ∂μ) at hy
    have hEq : l = col y := hColEq
    exact hEq ▸ hy
  have hFEvalCont (f : H) :
      ContinuousOn (fun x : Space d => if hx : x ∈ Ω then F ⟨x, hx⟩ f else 0) Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := hF.clm_apply (continuous_const (y := f))
    convert hc using 1
    funext x
    exact dite_eq_left x.property
  have hPositive (x : Ω) (f : H) (hf : ∀ᵐ y ∂μ, 0 ≤ f y) : 0 ≤ F x f := by
    have hE := dirichlet_evolution_nonnegative hd hs hs₁ hab Ω hΩ hBounded hK
      hlower hupper f hf b ⟨hab.le, le_rfl⟩
    have hAE : ∀ᵐ y ∂μ,
        0 ≤ (if hy : y ∈ Ω then F ⟨y, hy⟩ f else 0) := by
      filter_upwards [hE, hFSection f, ae_restrict_mem hΩ.measurableSet] with y hy he hyΩ
      rw [dite_eq_left hyΩ, he hyΩ]
      exact hy
    have hx := leOn_of_ae_le_continuousOn volume hΩ continuousOn_const (hFEvalCont f) hAE
      x.val x.property
    simpa only [dite_eq_left x.property] using hx
  have hpPos (z : Ω × Ω) : 0 ≤ p z := by
    have hC : ContinuousOn (row z.1) Ω := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc := hp.comp (continuous_const (y := z.1) |>.prodMk continuous_id)
      convert hc using 1
      funext y
      exact dite_eq_left y.property
    have hPos := continuous_kernel_row_nonnegative Ω hΩ (row z.1) (hRows z.1).1 hC
      (fun g hg => (hPositive z.1 g hg).trans_eq ((hRows z.1).2 g).2) z.2.val z.2.property
    simpa only [row, dite_eq_left z.2.property] using hPos
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  let hOne : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ := memLp_const 1
  let one : H := hOne.toLp _
  have hOneLe : ∀ᵐ x ∂μ, one x ≤ 1 := hOne.coeFn_toLp.mono fun _ hx => hx.le
  have hMassLe (G : Ω → H →L[ℝ] ℝ) (hG : Continuous G)
      (hSec : ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, G ⟨x, hx⟩ one ≤ 1) (x : Ω) :
      G x one ≤ 1 := by
    let v (y : Space d) := if hy : y ∈ Ω then G ⟨y, hy⟩ one else 0
    have hv : ContinuousOn v Ω := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc := hG.clm_apply (continuous_const (y := one))
      convert hc using 1
      funext y
      exact dite_eq_left y.property
    have hAE : ∀ᵐ y ∂μ, v y ≤ 1 := by
      filter_upwards [hSec, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
      dsimp only [v]
      rw [dite_eq_left hyΩ]
      exact hy hyΩ
    have hx := leOn_of_ae_le_continuousOn volume hΩ hv continuousOn_const hAE x.val x.property
    simpa only [v, dite_eq_left x.property] using hx
  have hFM (x : Ω) : F x one ≤ 1 := by
    apply hMassLe F hF _ x
    have hE := dirichlet_evolution_operator_le_const hd hs hs₁ hab Ω hΩ hBounded
      hK hlower hupper one 1 zero_le_one hOneLe b ⟨hab.le, le_rfl⟩
    filter_upwards [hE, hFSection one] with y hy he hyΩ
    exact (he hyΩ).le.trans hy
  have hDM (y : Ω) : D y one ≤ 1 := by
    apply hMassLe D hD _ y
    have hE := dirichlet_evolution_operator_le_const hd hs hs₁ hab Ω hΩ hBounded
      (IsEllipticKernel.reverse hK a b) hlower hupper one 1 zero_le_one hOneLe b ⟨hab.le, le_rfl⟩
    filter_upwards [hE, hDSection one] with x hx he hxΩ
    exact (he hxΩ).le.trans hx
  have hOneInt (v : Space d → ℝ) : (∫ x, v x * one x ∂μ) = ∫ x, v x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hOne.coeFn_toLp] with x hx
    change one x = 1 at hx
    rw [hx, mul_one]
  refine ⟨p, F, D, hp, hF, hD, hpPos, hFSection, hDSection, ?_, ?_⟩
  · intro x
    have h := hRows x
    change MemLp (row x) 2 μ ∧ _ at h
    exact ⟨h.1, (hOneInt (row x)).symm.le.trans (((h.2 one).2).symm.le.trans (hFM x)), h.2⟩
  · intro y
    have h := hCols' y
    exact ⟨h.1, (hOneInt (col y)).symm.le.trans (((h.2 one).2).symm.le.trans (hDM y)), h.2⟩

open Classical in
/-- The same continuous density represents the forward operator and, with
the variables interchanged, its actual adjoint. Both rows and columns
belong to L² and have mass at most one. -/
theorem dirichlet_endpoint_density_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper a b : ℝ}
    (_ha : 0 ≤ a) (_hb : b ≤ 1) (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (_hΩ' : IsOpen Ω') (_hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (_hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a b hab.le
    let Q :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a b hab.le
    ∃ (p : Ω × Ω → ℝ) (F D : Ω → H →L[ℝ] ℝ),
      Continuous p ∧ Continuous F ∧ Continuous D ∧ (∀ z, 0 ≤ p z) ∧
      (∀ f : H, ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, F ⟨x, hx⟩ f = (P f) x) ∧
      (∀ f : H, ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, D ⟨y, hy⟩ f = (Q f) y) ∧
      (let row (x : Ω) (y : Space d) := if hy : y ∈ Ω then p (x, ⟨y, hy⟩) else 0
       let col (y : Ω) (x : Space d) := if hx : x ∈ Ω then p (⟨x, hx⟩, y) else 0
       (∀ x : Ω, MemLp (row x) 2 μ ∧ (∫ y, row x y ∂μ) ≤ 1 ∧
         ∀ g : H, Integrable (fun y => row x y * g y) μ ∧
           F x g = ∫ y, row x y * g y ∂μ) ∧
       ∀ y : Ω, MemLp (col y) 2 μ ∧ (∫ x, col y x ∂μ) ≤ 1 ∧
         ∀ g : H, Integrable (fun x => col y x * g x) μ ∧
           D y g = ∫ x, col y x * g x ∂μ) := by
  exact dirichlet_endpoint_density_on_interval_exists hd hab hs hs₁ hds hlower hupper Ω hΩ.1
    hBounded K hK

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
