/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.LaxMilgram
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior

/-! Zero-exterior elliptic solvability for bounded open domains. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MathLeanDirichletHeatKernelBounds.Internal

/-- The solution of the zero-exterior elliptic variational problem depends continuously
and linearly on an arbitrary continuous-dual source. -/
def elliptic_solution_linear {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) :
    ((HsZero d s D) →L[ℝ] ℝ) →L[ℝ] HsZero d s D := by
  letI : NormedAddCommGroup (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs hs1 D hD
  letI : CompleteSpace (HsZero d s D) := T.completeV
  let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
  have hco : ∀ v : HsZero d s D, E.α * ‖v‖ ^ 2 ≤ E.form t v v := by
    intro v
    have hω : E.ω = 0 := rfl
    simpa only [hω, zero_mul, sub_zero] using E.garding t v
  exact coerciveForm_solve (E.form t) E.α E.α_pos hco

/-- The solved vector satisfies the concrete, half-normalized energy equation. -/
theorem elliptic_solution_spec {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (F : (HsZero d s D) →L[ℝ] ℝ)
    (w : HsZero d s D) :
    energyForm K t
      (Hs.toL2 s ((elliptic_solution_linear hd hs hs1 D hD hb hK hlambda hΛ t F) : Hs d s))
      (Hs.toL2 s (w : Hs d s)) = F w := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs hs1 D hD
  let : CompleteSpace (HsZero d s D) := T.completeV
  let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
  have hco : ∀ v : HsZero d s D, E.α * ‖v‖ ^ 2 ≤ E.form t v v := by
    intro v
    have hω : E.ω = 0 := rfl
    simpa only [hω, zero_mul, sub_zero] using E.garding t v
  rw [← kernelEnergyForm_apply hd hs hs1 D hD hb hK hlambda hΛ t
    (elliptic_solution_linear hd hs hs1 D hD hb hK hlambda hΛ t F) w]
  exact coerciveForm_solve_spec (E.form t) E.α E.α_pos hco F w

/-- Every dual source has exactly one zero-exterior elliptic solution. -/
theorem elliptic_dirichlet_exists_unique {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (F : (HsZero d s D) →L[ℝ] ℝ) :
    ∃! u : HsZero d s D, ∀ w : HsZero d s D,
      energyForm K t (Hs.toL2 s (u : Hs d s))
        (Hs.toL2 s (w : Hs d s)) = F w := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs hs1 D hD
  let : CompleteSpace (HsZero d s D) := T.completeV
  let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
  have hco : ∀ v : HsZero d s D, E.α * ‖v‖ ^ 2 ≤ E.form t v v := by
    intro v
    have hω : E.ω = 0 := rfl
    simpa only [hω, zero_mul, sub_zero] using E.garding t v
  refine ⟨elliptic_solution_linear hd hs hs1 D hD hb hK hlambda hΛ t F,
    elliptic_solution_spec hd hs hs1 D hD hb hK hlambda hΛ t F, ?_⟩
  intro v hv
  apply coerciveForm_solve_unique (E.form t) E.α E.α_pos hco F
  intro w
  exact (kernelEnergyForm_apply hd hs hs1 D hD hb hK hlambda hΛ t v w).trans (hv w)

/-- The solution has the inverse-coercivity energy bound. -/
theorem elliptic_energy_bound {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (F : (HsZero d s D) →L[ℝ] ℝ) :
    ‖elliptic_solution_linear hd hs hs1 D hD hb hK hlambda hΛ t F‖ ≤
      (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).α⁻¹ * ‖F‖ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs hs1 D hD
  let : CompleteSpace (HsZero d s D) := T.completeV
  let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
  have hco : ∀ v : HsZero d s D, E.α * ‖v‖ ^ 2 ≤ E.form t v v := by
    intro v
    have hω : E.ω = 0 := rfl
    simpa only [hω, zero_mul, sub_zero] using E.garding t v
  exact coerciveForm_solve_bound (E.form t) E.α E.α_pos hco F

/-- Stability for two arbitrary dual data on the same bounded open domain. -/
theorem elliptic_difference_bound {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F G : (HsZero d s D) →L[ℝ] ℝ) :
    ‖elliptic_solution_linear hd hs hs1 D hD hb hK hlambda hΛ t F -
      elliptic_solution_linear hd hs hs1 D hD hb hK hlambda hΛ t G‖ ≤
      (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).α⁻¹ * ‖F - G‖ := by
  rw [← map_sub]
  exact elliptic_energy_bound hd hs hs1 D hD hb hK hlambda hΛ t (F - G)

/-- Solve the zero-exterior correction for an admissible exterior lift. -/
def elliptic_exterior_correction {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D) :
    HsZero d s D := by
  letI : NormedAddCommGroup (HsZero d s D) := inferInstance
  exact elliptic_solution_linear hd hs hs1 D hD hb hK hlambda hΛ t
    (F - interactionLiftFunctional hd hK hlambda hΛ t g)

/-- The correction satisfies the shifted variational equation for every test. -/
theorem elliptic_exterior_correction_spec {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D)
    (v : HsZero d s D) :
    energyForm K t
      (Hs.toL2 s ((elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g) : Hs d s))
      (Hs.toL2 s (v : Hs d s)) +
      energyForm K t g (Hs.toL2 s (v : Hs d s)) = F v := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  have h := elliptic_solution_spec hd hs hs1 D hD hb hK hlambda hΛ t
    (F - interactionLiftFunctional hd hK hlambda hΛ t g) v
  change energyForm K t
      (Hs.toL2 s ((elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g) : Hs d s))
      (Hs.toL2 s (v : Hs d s)) =
        F v - interactionLiftFunctional hd hK hlambda hΛ t g v at h
  rw [interactionLiftFunctional_apply] at h
  linarith

/-- The shifted correction is unique among all zero-exterior vectors satisfying
the equation for the same exterior lift. -/
theorem elliptic_exterior_correction_unique {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D)
    (w : HsZero d s D)
    (hw : ∀ v : HsZero d s D,
      energyForm K t (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (v : Hs d s)) +
        energyForm K t g (Hs.toL2 s (v : Hs d s)) = F v) :
    w = elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  apply (elliptic_dirichlet_exists_unique hd hs hs1 D hD hb hK hlambda hΛ t
    (F - interactionLiftFunctional hd hK hlambda hΛ t g)).unique
  · intro v
    rw [_root_.sub_apply, interactionLiftFunctional_apply]
    have h := hw v
    linarith
  · intro v
    exact elliptic_solution_spec hd hs hs1 D hD hb hK hlambda hΛ t
      (F - interactionLiftFunctional hd hK hlambda hΛ t g) v

/-- Stability in the forcing with the exterior lift held fixed. -/
theorem elliptic_exterior_correction_stability {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F G : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D) :
    ‖elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g -
      elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t G g‖ ≤
      (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).α⁻¹ * ‖F - G‖ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  have h := elliptic_difference_bound hd hs hs1 D hD hb hK hlambda hΛ t
    (F - interactionLiftFunctional hd hK hlambda hΛ t g)
    (G - interactionLiftFunctional hd hK hlambda hΛ t g)
  simpa only [elliptic_exterior_correction, sub_sub_sub_cancel_right] using h

/-- Stability when both the forcing and the admissible exterior lift vary. -/
theorem elliptic_exterior_correction_two_data_bound
    {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F G : (HsZero d s D) →L[ℝ] ℝ) (g h : InteractionLift d s D) :
    ‖elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g -
      elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t G h‖ ≤
      (kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ).α⁻¹ *
        ‖(F - interactionLiftFunctional hd hK hlambda hΛ t g) -
          (G - interactionLiftFunctional hd hK hlambda hΛ t h)‖ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  exact elliptic_difference_bound hd hs hs1 D hD hb hK hlambda hΛ t
    (F - interactionLiftFunctional hd hK hlambda hΛ t g)
    (G - interactionLiftFunctional hd hK hlambda hΛ t h)

/-- The concrete affine solution, defined globally even when the lift is not in `Hs`. -/
def elliptic_exterior_solution {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D) :
    Space d → ℝ :=
  fun x => g x + Hs.toL2 s
    ((elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g) : Hs d s) x

/-- The affine solution agrees almost everywhere with the prescribed lift outside `D`. -/
theorem elliptic_exterior_solution_exterior_ae {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D) :
    elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g
      =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure (Space d)).restrict Dᶜ] g := by
  have hz := HsZero.exterior_ae_zero s D
    (elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g)
  filter_upwards [hz] with x hx
  simp only [elliptic_exterior_solution, Pi.zero_apply] at hx ⊢
  rw [hx, add_zero]

/-- The concrete affine solution satisfies the full half-normalized energy equation. -/
theorem elliptic_exterior_solution_equation {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D)
    (v : HsZero d s D) :
    energyForm K t (elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g)
      (Hs.toL2 s (v : Hs d s)) = F v := by
  change energyForm K t (fun x => g x + Hs.toL2 s
      ((elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g) : Hs d s) x)
      (Hs.toL2 s (v : Hs d s)) = F v
  rw [interactionLift_energyForm_add hd hK hlambda hΛ t g
      ((elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g) : Hs d s) v]
  have h := elliptic_exterior_correction_spec hd hs hs1 D hD hb hK hlambda hΛ t F g v
  linarith

/-- Uniqueness for the affine energy class associated with one admissible lift. -/
theorem elliptic_exterior_unique_fixed_lift {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D)
    (w : HsZero d s D)
    (hw : ∀ v : HsZero d s D,
      energyForm K t (fun x => g x + Hs.toL2 s (w : Hs d s) x)
        (Hs.toL2 s (v : Hs d s)) = F v) :
    w = elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g := by
  apply elliptic_exterior_correction_unique hd hs hs1 D hD hb hK hlambda hΛ t F g w
  intro v
  have h := hw v
  rw [interactionLift_energyForm_add hd hK hlambda hΛ t g (w : Hs d s) v] at h
  linarith

/-- The global affine solution is independent of the admissible lift used to
represent the same exterior data. -/
theorem elliptic_exterior_lift_independent {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g₁ g₂ : InteractionLift d s D)
    (hext : g₁ =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure (Space d)).restrict Dᶜ] g₂) :
    elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g₁
      =ᵐ[MeasureTheory.volume]
        elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g₂ := by
  let δ : HsZero d s D := interactionLift_sub_HsZero hD.measurableSet g₂ g₁ hext.symm
  let w₂ := elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g₂
  have hδ : (Hs.toL2 s (δ : Hs d s) : Space d → ℝ) =ᵐ[MeasureTheory.volume]
      (fun x => g₂ x - g₁ x) :=
    interactionLift_sub_HsZero_ae hD.measurableSet g₂ g₁ hext.symm
  have hadd : (Hs.toL2 s (((δ + w₂ : HsZero d s D) : Hs d s)) : Space d → ℝ)
      =ᵐ[MeasureTheory.volume]
        (fun x => Hs.toL2 s (δ : Hs d s) x + Hs.toL2 s (w₂ : Hs d s) x) := by
    change (⇑(Hs.toL2 s ((δ : Hs d s) + (w₂ : Hs d s))) : Space d → ℝ) =ᵐ[_] _
    rw [Hs.toL2_add]
    exact MeasureTheory.Lp.coeFn_add _ _
  have hrepr : (fun x => g₁ x + Hs.toL2 s (((δ + w₂ : HsZero d s D) : Hs d s)) x)
      =ᵐ[MeasureTheory.volume]
      (fun x => g₂ x + Hs.toL2 s (w₂ : Hs d s) x) := by
    filter_upwards [hδ, hadd] with x hδx hax
    rw [hax, hδx]
    ring
  have heq : ∀ v : HsZero d s D,
      energyForm K t
        (fun x => g₁ x + Hs.toL2 s (((δ + w₂ : HsZero d s D) : Hs d s)) x)
        (Hs.toL2 s (v : Hs d s)) = F v := by
    intro v
    rw [energyForm_congr_ae K t hrepr Filter.EventuallyEq.rfl]
    exact elliptic_exterior_solution_equation hd hs hs1 D hD hb hK hlambda hΛ t F g₂ v
  have hu := elliptic_exterior_unique_fixed_lift hd hs hs1 D hD hb hK hlambda hΛ t
    F g₁ (δ + w₂) heq
  rw [hu] at hrepr
  exact hrepr

/-- Existence and uniqueness of the exterior-value solution in the affine
finite-interaction energy class. Uniqueness is modulo almost-everywhere equality. -/
theorem elliptic_exterior_exists_unique {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D) :
    ∃ u : Space d → ℝ,
      u =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure (Space d)).restrict Dᶜ] g ∧
      (∀ v : HsZero d s D,
        energyForm K t u (Hs.toL2 s (v : Hs d s)) = F v) ∧
      (∀ (g' : InteractionLift d s D)
        (_hext : g =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure (Space d)).restrict Dᶜ] g')
        (w' : HsZero d s D),
        (∀ v : HsZero d s D,
          energyForm K t (fun x => g' x + Hs.toL2 s (w' : Hs d s) x)
            (Hs.toL2 s (v : Hs d s)) = F v) →
        u =ᵐ[MeasureTheory.volume]
          (fun x => g' x + Hs.toL2 s (w' : Hs d s) x)) := by
  refine ⟨elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g,
    elliptic_exterior_solution_exterior_ae hd hs hs1 D hD hb hK hlambda hΛ t F g,
    elliptic_exterior_solution_equation hd hs hs1 D hD hb hK hlambda hΛ t F g, ?_⟩
  intro g' hext w' hw'
  have hu := elliptic_exterior_unique_fixed_lift hd hs hs1 D hD hb hK hlambda hΛ t
    F g' w' hw'
  rw [hu]
  exact elliptic_exterior_lift_independent hd hs hs1 D hD hb hK hlambda hΛ t F g g' hext

end MathLeanDirichletHeatKernelBounds.Internal.Variational
