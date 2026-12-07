/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ForcedDuhamelPairing
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAdjointComposition
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpacetimeSourceNorm
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! Signed endpoint Duhamel pairings for the original bounded-open Dirichlet problem. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal InnerProductSpace ContDiff

variable {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
  (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
  {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
  (hlower : 0 < lower) (hupper : lower ≤ upper)

private theorem reverse_kernel_form {a b : ℝ} (t : ℝ) (v w : HsZero d s Ω) :
    (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded (IsEllipticKernel.reverse hK a b)
      hlower hupper).form (a + b - t) v w =
    (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper).form t w v := by
  have hA := kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded hK hlower hupper t w v
  have hB := kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded
    (IsEllipticKernel.reverse hK a b) hlower hupper (a + b - t) v w
  have hTime : reverseKernel a b K (a + b - t) = K t := by
    unfold reverseKernel
    rw [show a + b - (a + b - t) = t by ring]
  calc
    _ = energyForm (reverseKernel a b K) (a + b - t)
      (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := hB
    _ = energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
      unfold energyForm
      rw [hTime]
    _ = energyForm K t (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (v : Hs d s)) :=
      energyForm_symm K t _ _
    _ = _ := hA.symm

/-- On the clock reflected across the whole slab, the restriction from `a`
to `a + b - r` is the true adjoint on the physical interval `(r,b)`. -/
theorem dirichlet_reflected_evolution_eq_adjoint {a r b : ℝ} (hrb : r < b)
    (g : Lp ℝ 2 (volume.restrict Ω)) :
    evolution (energyTriple hd s hs hs₁ Ω hΩ)
        (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded (IsEllipticKernel.reverse hK a b)
          hlower hupper) a (a + b - r) (by linarith only [hrb]) g =
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        r b hrb.le g := by
  have h := dirichlet_adjoint_evolution_eq_elapsed hd hs hs₁ hrb Ω hΩ hBounded hK
    hlower hupper (b := a + b) g
  have transfer (J : Kernel d) (hJ : IsEllipticKernel s lower upper J)
      (heq : J = reverseKernel a b K) (v : ℝ) (hv : v = a) (hle : v ≤ a + b - r) :
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hJ hlower hupper v (a + b - r)
        hle g = evolution (energyTriple hd s hs hs₁ Ω hΩ)
          (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded (IsEllipticKernel.reverse hK a b)
            hlower hupper) a (a + b - r) (by linarith only [hrb]) g := by
    subst J
    subst v
    rfl
  exact (transfer _ (IsEllipticKernel.reverse hK 0 (a + b))
    (by funext t x y; simp [reverseKernel]) _ (add_sub_cancel_right a b) _).symm.trans h.symm

/-- Variation of constants on the Dirichlet Hilbert pivot with the backward
operator evaluated in physical time. -/
theorem dirichlet_pivot_forcing_pairing {a b : ℝ} (hab : a < b)
    (F : Lp (Lp ℝ 2 (volume.restrict Ω)) 2 (timeAverageMeasure a b))
    (u₀ g : Lp ℝ 2 (volume.restrict Ω)) :
    let T := energyTriple hd s hs hs₁ Ω hΩ
    let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
    let pairing : ℝ → ℝ := fun r =>
      if hr : r ∈ Ioo a b then
        ⟪F r, dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hK hlower hupper r b hr.2.le g⟫_ℝ
      else 0
    Integrable pairing (volume.restrict (Ioo a b)) ∧
      ⟪(parabolicSolve T A a b hab (T.pivotCLM.compLp F) u₀).2.2 b, g⟫_ℝ =
        ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hK hlower hupper a b hab.le u₀, g⟫_ℝ + ∫ r in Ioo a b, pairing r := by
  classical
  intro T A pairing
  let B := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded
    (IsEllipticKernel.reverse hK a b) hlower hupper
  have h := parabolicSolve_reflected_pivot_forcing_pairing T A B hab
    (reverse_kernel_form hd hs hs₁ Ω hΩ hBounded hK hlower hupper) F u₀ g
  dsimp only at h
  have hPairing :
      (fun r => if hr : r ∈ Ioo a b then
        ⟪F r, evolution T B a (a + b - r) (by linarith only [hr.2]) g⟫_ℝ
        else 0) = pairing := by
    funext r
    by_cases hr : r ∈ Ioo a b
    · simp only [pairing, dite_eq_left hr]
      exact congrArg (fun v : Lp ℝ 2 (volume.restrict Ω) => ⟪F r, v⟫_ℝ)
        (dirichlet_reflected_evolution_eq_adjoint hd hs hs₁ Ω hΩ hBounded
          hK hlower hupper hr.2 g)
    · simp only [pairing, dite_eq_right hr]
  let original : ℝ → ℝ := fun r => if hr : r ∈ Ioo a b then
    ⟪F r, evolution T B a (a + b - r) (by linarith only [hr.2]) g⟫_ℝ else 0
  have hi : Integrable original (timeAverageMeasure a b) := h.1
  have hi' : Integrable pairing (timeAverageMeasure a b) := hPairing ▸ hi
  refine ⟨(congrArg (fun m : Measure ℝ => Integrable pairing m) (timeAverageMeasure_eq_open a
    b)).mp hi', ?_⟩
  exact h.2.trans (congrArg (fun k : ℝ → ℝ =>
    ⟪evolution T A a b hab.le u₀, g⟫_ℝ + ∫ r in Ioo a b, k r) hPairing)

section EndpointKernel

variable {Ω} {P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}

private theorem kernel_row_action_ae (hΩ : IsOpen Ω)
    (k : ContinuousEndpointKernel Ω P Q) (v : Lp ℝ 2 (volume.restrict Ω)) :
    (fun x => ∫ y in Ω, k.ambientDensity x y * v y) =ᵐ[volume.restrict Ω] (P v) := by
  filter_upwards [k.forward_ae v, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  simp only [k.ambientDensity_row hxΩ]
  exact ((k.row_data ⟨x, hxΩ⟩).2.2 v).2.symm.trans (hx hxΩ)

private theorem kernel_column_action_ae (hΩ : IsOpen Ω)
    (k : ContinuousEndpointKernel Ω P Q) (g : Lp ℝ 2 (volume.restrict Ω)) :
    (fun y => ∫ x in Ω, k.ambientDensity x y * g x) =ᵐ[volume.restrict Ω] (Q g) := by
  filter_upwards [k.backward_ae g, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
  simp only [fun x => k.ambientDensity_column x hyΩ]
  exact ((k.column_data ⟨y, hyΩ⟩).2.2 g).2.symm.trans (hy hyΩ)

private theorem kernel_row_integrable (k : ContinuousEndpointKernel Ω P Q)
    (v : Lp ℝ 2 (volume.restrict Ω)) (x : Space d) :
    Integrable (fun y => k.ambientDensity x y * v y) (volume.restrict Ω) := by
  by_cases hx : x ∈ Ω
  · rw [show (fun y => k.ambientDensity x y * v y) = fun y => k.row ⟨x, hx⟩ y * v y from
    funext fun y => congrArg (fun u : ℝ => u * v y) (k.ambientDensity_row hx y)]
    exact ((k.row_data ⟨x, hx⟩).2.2 v).1
  · simp only [fun y => k.ambientDensity_eq_zero (y := y) (Or.inl hx), zero_mul]
    exact integrable_zero _ _ _

private theorem kernel_row_pairing (hΩ : IsOpen Ω) (k : ContinuousEndpointKernel Ω P Q)
    (v g : Lp ℝ 2 (volume.restrict Ω)) (w : Space d → ℝ)
    (hw : (v : Space d → ℝ) =ᵐ[volume.restrict Ω] w) :
    Integrable (fun x => (∫ y in Ω, k.ambientDensity x y * w y) * g x)
      (volume.restrict Ω) ∧
    ⟪P v, g⟫_ℝ = ∫ x in Ω, (∫ y in Ω, k.ambientDensity x y * w y) * g x := by
  have hAE : (fun x => inner ℝ ((P v) x) (g x)) =ᵐ[volume.restrict Ω]
      (fun x => (∫ y in Ω, k.ambientDensity x y * w y) * g x) := by
    filter_upwards [kernel_row_action_ae hΩ k v] with x hx
    have hi : (∫ y in Ω, k.ambientDensity x y * v y) =
        ∫ y in Ω, k.ambientDensity x y * w y :=
      integral_congr_ae (hw.mono fun y hy => congrArg (fun z => k.ambientDensity x y * z) hy)
    rw [← hi, hx, Real.inner_apply]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) (P v) g).congr hAE,
    (L2.inner_def (𝕜 := ℝ) (P v) g).trans (integral_congr_ae hAE)⟩

private theorem kernel_column_pairing (hΩ : IsOpen Ω) (k : ContinuousEndpointKernel Ω P Q)
    (v g : Lp ℝ 2 (volume.restrict Ω)) (w : Space d → ℝ)
    (hw : (v : Space d → ℝ) =ᵐ[volume.restrict Ω] w) :
    Integrable (fun y => w y * (∫ x in Ω, k.ambientDensity x y * g x))
      (volume.restrict Ω) ∧
    ⟪v, Q g⟫_ℝ = ∫ y in Ω, w y * (∫ x in Ω, k.ambientDensity x y * g x) := by
  have hAE : (fun y => inner ℝ (v y) ((Q g) y)) =ᵐ[volume.restrict Ω]
      (fun y => w y * (∫ x in Ω, k.ambientDensity x y * g x)) := by
    filter_upwards [hw, kernel_column_action_ae hΩ k g] with y hy hz
    rw [hz, ← hy, Real.inner_apply]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) v (Q g)).congr hAE,
    (L2.inner_def (𝕜 := ℝ) v (Q g)).trans (integral_congr_ae hAE)⟩

end EndpointKernel

private theorem dirichlet_forced_representative
    {a b : ℝ} (hab : a < b) {μ : Measure ℝ} (hμ : μ = volume.restrict (Ioo a b))
    (f : SpaceTime d → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ Ω)))
    (F : Lp (Lp ℝ 2 (volume.restrict Ω)) 2 μ)
    (hF : ∀ᵐ r ∂μ, (F r : Space d → ℝ) =ᵐ[volume.restrict Ω] (fun y => f (r, y))) :
    let T := energyTriple hd s hs hs₁ Ω hΩ
    let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
    ∀ (w : Lp (HsZero d s Ω) 2 μ) (q : Lp (HsZero d s Ω →L[ℝ] ℝ) 2 μ)
      (h : ℝ → Lp ℝ 2 (volume.restrict Ω)),
      (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
        ∀ v : HsZero d s Ω, -(∫ r, deriv η r * T.pivot (T.inclusion (w r)) v ∂μ) =
          ∫ r, η r * q r v ∂μ) →
      (∀ᵐ r ∂μ, ∀ v : HsZero d s Ω,
        q r v + A.form r (w r) v = (T.pivotCLM.compLp F) r v) →
      ContinuousOn h (Icc a b) →
      (h =ᵐ[μ] fun r => T.inclusion (w r)) →
      ∃ u : SpaceTime d → ℝ, IsWeakSolution s K (Ioo a b) Ω u f ∧
        (∀ r x, x ∉ Ω → u (r, x) = 0) ∧
        (∀ r ∈ Icc a b, ∃ hm : MemLp (fun x => u (r, x)) 2 (volume.restrict Ω),
          hm.toLp (fun x => u (r, x)) = h r) := by
  subst μ
  intro T A w q h hDerivative hEquation hCont hRep
  let p : energyTimeSubmodule T a b := ⟨(w, q), hDerivative⟩
  let G := T.pivotCLM.compLp F
  have hSource : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ v : HsZero d s Ω,
      G r v = ∫ x in Ω, f (r, x) * (T.inclusion v) x := by
    filter_upwards [T.pivotCLM.coeFn_compLp F, hF] with r hr hfSection v
    have hp := congrArg (fun L : HsZero d s Ω →L[ℝ] ℝ => L v) hr
    change G r v = inner ℝ (F r) (T.inclusion v) at hp
    refine hp.trans ((l2_inner_eq_integral_mul (F r) (T.inclusion v)).trans ?_)
    exact integral_congr_ae (hfSection.mono fun x hx =>
      congrArg (fun z : ℝ => z * (T.inclusion v) x) hx)
  have hEquation' : ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ v : HsZero d s Ω,
      p.val.2 r v + energyForm K r (Hs.toL2 s (p.val.1 r : Hs d s))
        (Hs.toL2 s (v : Hs d s)) = G r v := by
    filter_upwards [hEquation] with r hr v
    change q r v + energyForm K r (Hs.toL2 s (w r : Hs d s))
      (Hs.toL2 s (v : Hs d s)) = G r v
    have hForm := kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded hK hlower hupper
      r (w r) v
    exact (congrArg (fun z : ℝ => q r v + z) hForm.symm).trans (hr v)
  have hPower : 0 ≤ (d : ℝ) + 2 * s :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hs.le)
  exact energySolution_isWeakSolution (Λ := upper) hPower hab Ω hΩ hBounded
    T rfl K (hlower.le.trans hupper) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
    p G f hf hSource hEquation' h hCont hRep

/-- The original forced Dirichlet weak solution has the signed Duhamel
formula at its terminal L² trace. The time integrand admits both spatial
orders, via the true Dirichlet adjoint on each source subinterval. -/
theorem dirichlet_spacetime_forcing_duhamel_pairing
    {a b : ℝ} (hab : a < b)
    (f : SpaceTime d → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ Ω)))
    (u₀ : Lp ℝ 2 (volume.restrict Ω))
    (k : ∀ (r : ℝ) (hr : r < b), ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper r b hr.le)
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        r b hr.le)) :
    let H := Lp ℝ 2 (volume.restrict Ω)
    let rowPair (g : H) (r : ℝ) :=
      if hr : r ∈ Ioo a b then
        ∫ x in Ω, (∫ y in Ω, (k r hr.2).ambientDensity x y * f (r, y)) * g x
      else 0
    let columnPair (g : H) (r : ℝ) :=
      if hr : r ∈ Ioo a b then
        ∫ y in Ω, f (r, y) * (∫ x in Ω, (k r hr.2).ambientDensity x y * g x)
      else 0
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → H),
      IsWeakSolution s K (Ioo a b) Ω u f ∧
      (∀ r x, x ∉ Ω → u (r, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧ h a = u₀ ∧
      (∀ r ∈ Icc a b, ∃ hm : MemLp (fun x => u (r, x)) 2 (volume.restrict Ω),
        hm.toLp (fun x => u (r, x)) = h r) ∧
      (∀ᵐ r ∂volume.restrict (Ioo a b), ∃ hr : r ∈ Ioo a b, ∀ x,
        Integrable (fun y => (k r hr.2).ambientDensity x y * f (r, y))
          (volume.restrict Ω)) ∧
      ∀ g : H,
        Integrable (fun x => (∫ y in Ω, (k a hab).ambientDensity x y * u₀ y) * g x)
          (volume.restrict Ω) ∧
        Integrable (rowPair g) (volume.restrict (Ioo a b)) ∧
        Integrable (columnPair g) (volume.restrict (Ioo a b)) ∧
        rowPair g =ᵐ[volume.restrict (Ioo a b)] columnPair g ∧
        ⟪h b, g⟫_ℝ =
          (∫ x in Ω, (∫ y in Ω, (k a hab).ambientDensity x y * u₀ y) * g x) +
          ∫ r in Ioo a b, rowPair g r := by
  classical
  intro H rowPair columnPair
  let T := energyTriple hd s hs hs₁ Ω hΩ
  let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  have hSections : ∃ F : Lp H 2 (timeAverageMeasure a b),
      (∀ᵐ r ∂timeAverageMeasure a b, (F r : Space d → ℝ) =ᵐ[volume.restrict Ω]
        (fun y => f (r, y))) ∧
      ‖F‖ = (eLpNorm f 2 (volume.restrict (Ioo a b ×ˢ Ω))).toReal := by
    rw [timeAverageMeasure_eq_open a b]
    exact spacetimeL2_domainSections_norm hΩ.measurableSet hf
  obtain ⟨F, hF, _⟩ := hSections
  let p := parabolicSolve T A a b hab (T.pivotCLM.compLp F) u₀
  have hp := parabolicSolve_spec T A a b hab (T.pivotCLM.compLp F) u₀
  obtain ⟨u, hu, hZero, hTrace⟩ :=
    dirichlet_forced_representative hd hs hs₁ Ω hΩ hBounded hK hlower hupper hab
      (timeAverageMeasure_eq_open a b) f hf F hF p.1 p.2.1 p.2.2
      hp.1 hp.equation_ae hp.2.2.1 hp.2.2.2.1
  have hFOpen : ∀ᵐ r ∂volume.restrict (Ioo a b),
      (F r : Space d → ℝ) =ᵐ[volume.restrict Ω] (fun y => f (r, y)) := by
    rw [← timeAverageMeasure_eq_open a b]
    exact hF
  refine ⟨u, p.2.2, hu, hZero, hp.2.2.1, hp.2.2.2.2, hTrace, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hFOpen] with r hr hSection
    refine ⟨hr, fun x => (kernel_row_integrable (k r hr.2) (F r) x).congr ?_⟩
    exact hSection.mono (fun y hy => congrArg (fun z => (k r hr.2).ambientDensity x y * z) hy)
  · intro g
    let pairing : ℝ → ℝ := fun r =>
      if hr : r ∈ Ioo a b then
        ⟪F r, dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hK hlower hupper r b hr.2.le g⟫_ℝ
      else 0
    have hDuhamel := dirichlet_pivot_forcing_pairing hd hs hs₁ Ω hΩ hBounded
      hK hlower hupper hab F u₀ g
    change Integrable pairing (volume.restrict (Ioo a b)) ∧
      ⟪p.2.2 b, g⟫_ℝ =
        ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a b hab.le u₀, g⟫_ℝ + ∫ r in Ioo a b, pairing r at hDuhamel
    have hRow : pairing =ᵐ[volume.restrict (Ioo a b)] rowPair g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hFOpen] with r hr hSection
      simp only [pairing, rowPair, dite_eq_left hr]
      exact (dirichlet_evolution_operator_adjoint hd hs hs₁ hr.2 Ω hΩ hBounded
        hK hlower hupper (F r) g).symm.trans
          (kernel_row_pairing hΩ (k r hr.2) (F r) g _ hSection).2
    have hColumn : pairing =ᵐ[volume.restrict (Ioo a b)] columnPair g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hFOpen] with r hr hSection
      simp only [pairing, columnPair, dite_eq_left hr]
      exact (kernel_column_pairing hΩ (k r hr.2) (F r) g _ hSection).2
    have hInit := kernel_row_pairing hΩ (k a hab) u₀ g (fun y => u₀ y) Filter.EventuallyEq.rfl
    refine ⟨hInit.1, hDuhamel.1.congr hRow, hDuhamel.1.congr hColumn,
      hRow.symm.trans hColumn, ?_⟩
    exact hDuhamel.2.trans (congrArg₂ (· + ·) hInit.2 (integral_congr_ae hRow))

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
