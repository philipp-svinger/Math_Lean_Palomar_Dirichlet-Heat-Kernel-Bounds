/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletContinuousKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAdjointComposition
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvaluations
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletSharpPointEvaluation
import Mathlib.Tactic.FieldSimp

/-! The diagonal power bound for a continuous Dirichlet endpoint density. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal InnerProductSpace

/-- The midpoint Riesz pairing gives a diagonal power bound for every continuous
endpoint density of the measurable elliptic evolution on a bounded open domain. -/
theorem dirichlet_endpoint_diagonal_bound_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b : ℝ} (hab : a < b)
        (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
        (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
        let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le
        let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hK hlower hupper a b hab.le
        ∀ (k : ContinuousEndpointKernel Ω P Q) (x y : Ω),
          k.density (x, y) ≤ C / ((b - a) ^ (1 / (2 * s))) ^ d := by
  let e := -(d : ℝ) / (4 * s)
  let D := dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper
  let B := (1 / 2 : ℝ) ^ e
  have hD : 0 < D := dirichletPointEvaluationConstant_pos hd hs hs₁ hds hlower hupper
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(D * B) ^ 2, pow_pos (mul_pos hD hB) _, ?_⟩
  intro a b hab Ω hΩ hBounded K hK P Q k x y
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  let E := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  let R := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith only [hab]
  have hmb : m < b := by dsimp only [m]; linarith only [hab]
  have hev := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ hBounded
  let Kᵣ := reverseKernel a m K
  have hKᵣ : IsEllipticKernel s lower upper Kᵣ := IsEllipticKernel.reverse hK a m
  obtain ⟨evF, hEvF, hEvFSections⟩ := hev m b hmb K hK
  obtain ⟨evR, hEvR, hEvRSections⟩ := hev a m ham Kᵣ hKᵣ
  let θF (z : Ω) : Ioc m b ×ˢ Ω := ⟨(b, z.val), ⟨⟨hmb, le_rfl⟩, z.property⟩⟩
  let θR (z : Ω) : Ioc a m ×ˢ Ω := ⟨(m, z.val), ⟨⟨ham, le_rfl⟩, z.property⟩⟩
  have hθF : Continuous θF :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have hθR : Continuous θR :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  let F : Ω → H →L[ℝ] ℝ := evF ∘ θF
  let G : Ω → H →L[ℝ] ℝ := evR ∘ θR
  have hF : Continuous F := hEvF.comp hθF
  have hG : Continuous G := hEvR.comp hθR
  have hGSection (g : H) : ∀ᵐ z ∂μ, ∀ hz : z ∈ Ω,
      G ⟨z, hz⟩ g = (R a m ham.le g) z :=
    hEvRSections m ⟨ham, le_rfl⟩ g
  have hAdj (g f : H) : ⟪g, E a m ham.le f⟫_ℝ = ⟪R a m ham.le g, f⟫_ℝ := by
    rw [← real_inner_comm g (E a m ham.le f), ← real_inner_comm (R a m ham.le g) f]
    exact dirichlet_evolution_operator_adjoint hd hs hs₁ ham Ω hΩ hBounded
      hK hlower hupper f g
  obtain ⟨p, hp, _, hPairBound, _, hRows⟩ :=
    continuous_kernel_composition_density_and_columns_exists
      Ω hΩ F hF (E a m ham.le) (R a m ham.le) hAdj G hG hGSection
  let U (f : H) (z : Ω) := F z (E a m ham.le f)
  have hUCont (f : H) : Continuous (U f) := hF.clm_apply continuous_const
  have hUSec (f : H) : ∀ᵐ z ∂μ, ∀ hz : z ∈ Ω, U f ⟨z, hz⟩ = (P f) z := by
    have hComp : E m b hmb.le (E a m ham.le f) = P f :=
      evolution_compose (energyTriple hd s hs hs₁ Ω hΩ)
        (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper)
        a m b ham.le hmb.le f
    filter_upwards [hEvFSections b ⟨hmb, le_rfl⟩ (E a m ham.le f)] with z hz hzΩ
    exact (hz hzΩ).trans (congrArg (fun g : H => g z) hComp)
  have hRow (z : Ω) : ContinuousOn (kernelSectionZero (fun w => p (z, w))) Ω ∧
      MemLp (kernelSectionZero (fun w => p (z, w))) 2 μ ∧
      ∀ f : H, U f z = ∫ w, kernelSectionZero (fun v => p (z, v)) w * f w ∂μ :=
    ⟨continuousOn_kernelSectionZero (hp.comp (continuous_const.prodMk continuous_id)),
      (hRows z).1, fun f => ((hRows z).2 f).2⟩
  have hDensity : k.density (x, y) = p (x, y) :=
    (k.density_eq_of_representative hΩ _ U hUCont hUSec hRow x y).trans
      (kernelSectionZero_of_mem _ y.property)
  have hForward : ‖F x‖ ≤ D * (b - m) ^ e :=
    dirichlet_closed_point_evaluation_sharp_bound hd hs hs₁ hds hlower hupper
      m b hmb Ω hΩ hBounded K hK evF hEvF hEvFSections (θF x)
  have hBackward : ‖G y‖ ≤ D * (m - a) ^ e :=
    dirichlet_closed_point_evaluation_sharp_bound hd hs hs₁ hds hlower hupper
      a m ham Ω hΩ hBounded Kᵣ hKᵣ evR hEvR hEvRSections (θR y)
  let L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hSplit : ((1 / 2 : ℝ) * L) ^ e = B * L ^ e := Real.mul_rpow (by norm_num) hL.le
  rw [show b - m = 1 / 2 * L by dsimp only [m, L]; ring, hSplit] at hForward
  rw [show m - a = 1 / 2 * L by dsimp only [m, L]; ring, hSplit] at hBackward
  have hExp : e * (2 : ℝ) = -(1 / (2 * s) * (d : ℝ)) := by
    dsimp only [e]
    field_simp [hs.ne']; ring
  have hPow : (L ^ e) ^ 2 = ((L ^ (1 / (2 * s))) ^ d)⁻¹ := by
    rw [← Real.rpow_natCast (L ^ e) 2, ← Real.rpow_mul hL.le, ← Real.rpow_natCast _ d,
      ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
    push_cast
    rw [hExp]
  rw [hDensity]
  calc
    _ ≤ |p (x, y)| := le_abs_self _
    _ ≤ ‖F x‖ * ‖G y‖ := hPairBound x y
    _ ≤ (D * (B * L ^ e)) * (D * (B * L ^ e)) :=
      mul_le_mul hForward hBackward (norm_nonneg _) ((norm_nonneg _).trans hForward)
    _ = (D * B) ^ 2 / ((L ^ (1 / (2 * s))) ^ d) := by
      rw [div_eq_mul_inv, ← hPow]
      ring

/-- The structural positive constant is fixed before the boundary and kernel
Hölder exponents; the original domain-specific conclusion is uniform in them. -/
theorem dirichlet_endpoint_diagonal_bound_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s)
        (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ {a c b : ℝ}, 0 ≤ a → ∀ (hac : a < c), c < b → b ≤ 1 →
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a c hac.le
      let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
        hK hlower hupper a c hac.le
      ∀ (k : ContinuousEndpointKernel Ω P Q) (x y : Ω),
        k.density (x, y) ≤ C / ((c - a) ^ (1 / (2 * s))) ^ d := by
  obtain ⟨C, hC, hDiag⟩ := dirichlet_endpoint_diagonal_bound_bounded_open_exists
    hd hs hs₁ hds hlower hupper
  refine ⟨C, hC, ?_⟩
  intro α σ hα hαs hσ hσs a c b ha hac hcb hb Ω Ω' hΩ hBounded hΩ' hSub K hK hKH P Q k x y
  exact hDiag hac Ω hΩ.1 hBounded K hK k x y

/-- The sharp diagonal bound applies to every continuous representative of
the same canonical transition operator. -/
theorem dirichlet_endpoint_diagonal_bound_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a c b : ℝ}, 0 ≤ a → ∀ (hac : a < c), c < b → b ≤ 1 →
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a c hac.le
      let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
        hK hlower hupper a c hac.le
      ∀ (k : ContinuousEndpointKernel Ω P Q) (x y : Ω),
        k.density (x, y) ≤ C / ((c - a) ^ (1 / (2 * s))) ^ d := by
  obtain ⟨C, hC, hUniform⟩ :=
    dirichlet_endpoint_diagonal_bound_uniform_exists hd hs hs₁ hds hlower hupper
  exact ⟨C, hC, hUniform α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
