/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorIndicator

/-! Order applications for the actual elliptic exterior construction. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal

/-- The actual affine elliptic exterior solutions are ordered when their
continuous-dual sources and exterior lifts are ordered. -/
theorem elliptic_exterior_solution_monotone {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} {K : Kernel d} (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda) (t : ℝ)
    (F₁ F₂ : HsZero d s D →L[ℝ] ℝ) (g₁ g₂ : InteractionLift d s D)
    (hSourceOrder : ∀ w : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) → F₁ w ≤ F₂ w)
    (hExteriorOrder : (g₁ : Space d → ℝ) ≤ᵐ[volume.restrict Dᶜ]
      (g₂ : Space d → ℝ)) :
    elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
        hlambdaLambda t F₁ g₁ ≤ᵐ[volume]
      elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
        hlambdaLambda t F₂ g₂ := by
  let ψ₁ := elliptic_exterior_solution hd hs hs1 D hD hDbounded hK
    hlambda hlambdaLambda t F₁ g₁
  let ψ₂ := elliptic_exterior_solution hd hs hs1 D hD hDbounded hK
    hlambda hlambdaLambda t F₂ g₂
  have hψ₁Local : MemLocalEnergy s D univ ψ₁ := by
    change MemLocalEnergy s D univ
      (elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
        hlambdaLambda t F₁ g₁)
    rw [← elliptic_exterior_solution_lift_toFun hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda t F₁ g₁]
    exact (elliptic_exterior_solution_lift hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda t F₁ g₁).localEnergy
  have hψ₂Local : MemLocalEnergy s D univ ψ₂ := by
    change MemLocalEnergy s D univ
      (elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
        hlambdaLambda t F₂ g₂)
    rw [← elliptic_exterior_solution_lift_toFun hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda t F₂ g₂]
    exact (elliptic_exterior_solution_lift hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda t F₂ g₂).localEnergy
  have hψ₁Exterior : ψ₁ =ᵐ[volume.restrict Dᶜ] (g₁ : Space d → ℝ) := by
    simpa only [ψ₁] using
      (elliptic_exterior_solution_exterior_ae hd hs hs1 D hD hDbounded hK
        hlambda hlambdaLambda t F₁ g₁)
  have hψ₂Exterior : ψ₂ =ᵐ[volume.restrict Dᶜ] (g₂ : Space d → ℝ) := by
    simpa only [ψ₂] using
      (elliptic_exterior_solution_exterior_ae hd hs hs1 D hD hDbounded hK
        hlambda hlambdaLambda t F₂ g₂)
  have hExterior : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      ψ₁ x ≤ ψ₂ x := by
    filter_upwards [hψ₁Exterior, hExteriorOrder, hψ₂Exterior]
      with x h₁ h₁₂ h₂
    calc
      ψ₁ x = g₁ x := h₁
      _ ≤ g₂ x := h₁₂
      _ = ψ₂ x := h₂.symm
  have hψ₁Equation : ∀ w : HsZero d s D,
      energyForm K t ψ₁ (energyTestRep w) = F₁ w := by
    intro w
    calc
      energyForm K t ψ₁ (energyTestRep w) =
          energyForm K t ψ₁ (Hs.toL2 s (w : Hs d s)) :=
        energyForm_congr_ae K t Filter.EventuallyEq.rfl
          (energyTestRep_spec hD.measurableSet w).1
      _ = F₁ w := by
        dsimp [ψ₁]
        exact elliptic_exterior_solution_equation hd hs hs1 D hD hDbounded
          hK hlambda hlambdaLambda t F₁ g₁ w
  have hψ₂Equation : ∀ w : HsZero d s D,
      energyForm K t ψ₂ (energyTestRep w) = F₂ w := by
    intro w
    calc
      energyForm K t ψ₂ (energyTestRep w) =
          energyForm K t ψ₂ (Hs.toL2 s (w : Hs d s)) :=
        energyForm_congr_ae K t Filter.EventuallyEq.rfl
          (energyTestRep_spec hD.measurableSet w).1
      _ = F₂ w := by
        dsimp [ψ₂]
        exact elliptic_exterior_solution_equation hd hs hs1 D hD hDbounded
          hK hlambda hlambdaLambda t F₂ g₂ w
  have hOrdered := orderedElliptic_comparison hd hs D hD hDbounded hK
    hlambda hlambdaLambda t ψ₁ ψ₂ hψ₁Local hψ₂Local hExterior F₁ F₂
    hSourceOrder
    (by
      intro w hw
      exact le_of_eq (hψ₁Equation w))
    (by
      intro w hw
      exact ge_of_eq (hψ₂Equation w))
  simpa only [ψ₁, ψ₂] using hOrdered

/-- A zero-source elliptic exterior solution with exterior data in `[0,1]`
lies in `[0,1]` almost everywhere on the whole space. -/
theorem elliptic_exterior_solution_zero_one_bound {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} {K : Kernel d} (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda) (t : ℝ)
    (g : InteractionLift d s D)
    (hExteriorZero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      0 ≤ g x)
    (hExteriorOne : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      g x ≤ 1) :
    (0 : Space d → ℝ) ≤ᵐ[volume]
      elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
        hlambdaLambda t 0 g ∧
    elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
      hlambdaLambda t 0 g ≤ᵐ[volume] (1 : Space d → ℝ) := by
  let ψ := elliptic_exterior_solution hd hs hs1 D hD hDbounded hK
    hlambda hlambdaLambda t (0 : HsZero d s D →L[ℝ] ℝ) g
  have hψLocal : MemLocalEnergy s D univ ψ := by
    change MemLocalEnergy s D univ
      (elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
        hlambdaLambda t (0 : HsZero d s D →L[ℝ] ℝ) g)
    rw [← elliptic_exterior_solution_lift_toFun hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda t (0 : HsZero d s D →L[ℝ] ℝ) g]
    exact (elliptic_exterior_solution_lift hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda t (0 : HsZero d s D →L[ℝ] ℝ) g).localEnergy
  have hψExterior : ψ =ᵐ[volume.restrict Dᶜ] (g : Space d → ℝ) := by
    simpa only [ψ] using
      (elliptic_exterior_solution_exterior_ae hd hs hs1 D hD hDbounded hK
        hlambda hlambdaLambda t (0 : HsZero d s D →L[ℝ] ℝ) g)
  have hψExteriorZero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      0 ≤ ψ x := by
    filter_upwards [hExteriorZero, hψExterior] with x hg hψ
    rw [hψ]
    exact hg
  have hψExteriorOne : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      ψ x ≤ 1 := by
    filter_upwards [hExteriorOne, hψExterior] with x hg hψ
    rw [hψ]
    exact hg
  have hψEquation : ∀ w : HsZero d s D,
      energyForm K t ψ (energyTestRep w) = 0 := by
    intro w
    calc
      energyForm K t ψ (energyTestRep w) =
          energyForm K t ψ (Hs.toL2 s (w : Hs d s)) :=
        energyForm_congr_ae K t Filter.EventuallyEq.rfl
          (energyTestRep_spec hD.measurableSet w).1
      _ = 0 := by
        dsimp [ψ]
        simpa using (elliptic_exterior_solution_equation hd hs hs1 D hD
          hDbounded hK hlambda hlambdaLambda t
          (0 : HsZero d s D →L[ℝ] ℝ) g w)
  have hLower : (fun _ : Space d => (0 : ℝ)) ≤ᵐ[volume] ψ :=
    orderedElliptic_const_le hd hs D hD hDbounded hK hlambda
      hlambdaLambda t 0 ψ hψLocal hψExteriorZero 0
      (by
        intro w hw
        simp)
      (by
        intro w hw
        change (0 : ℝ) ≤ energyForm K t ψ (energyTestRep w)
        rw [hψEquation w])
  have hUpper : ψ ≤ᵐ[volume] (fun _ : Space d => (1 : ℝ)) :=
    orderedElliptic_le_const hd hs D hD hDbounded hK hlambda
      hlambdaLambda t 1 ψ hψLocal hψExteriorOne 0
      (by
        intro w hw
        simp)
      (by
        intro w hw
        change energyForm K t ψ (energyTestRep w) ≤ 0
        rw [hψEquation w])
  exact ⟨by simpa only [Filter.EventuallyLE, Pi.zero_apply, ψ] using hLower,
    by simpa only [Filter.EventuallyLE, Pi.one_apply, ψ] using hUpper⟩

/-- The actual elliptic solution with separated indicator exterior data is
bounded between zero and one on the whole space. -/
theorem elliptic_exterior_indicator_zero_one_bound {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} {K : Kernel d} (hs : 0 < s) (hs1 : s < 1)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hDbounded : Bornology.IsBounded D) (hBbounded : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda) (t : ℝ) :
    (0 : Space d → ℝ) ≤ᵐ[volume]
      elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
        hlambdaLambda t 0
        (separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
          hD.measurableSet hB hDbounded hBbounded δ hδ hsep) ∧
    elliptic_exterior_solution hd hs hs1 D hD hDbounded hK hlambda
      hlambdaLambda t 0
        (separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
          hD.measurableSet hB hDbounded hBbounded δ hδ hsep) ≤ᵐ[volume]
      (1 : Space d → ℝ) := by
  let g := separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
    hD.measurableSet hB hDbounded hBbounded δ hδ hsep
  have hgFun : (g : Space d → ℝ) = B.indicator (fun _ => (1 : ℝ)) := by
    simpa only [g] using
      (separatedIndicator_interactionLift_apply hd ⟨hs, hs1⟩ D B
        hD.measurableSet hB hDbounded hBbounded δ hδ hsep)
  have hgBounds : ∀ x : Space d, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x
    rw [hgFun]
    by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
  have hExteriorBounds : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      0 ≤ g x ∧ g x ≤ 1 :=
    Filter.Eventually.of_forall hgBounds
  have hExteriorZero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      0 ≤ g x := by
    filter_upwards [hExteriorBounds] with x hx
    exact hx.1
  have hExteriorOne : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      g x ≤ 1 := by
    filter_upwards [hExteriorBounds] with x hx
    exact hx.2
  have hBound := elliptic_exterior_solution_zero_one_bound hd hs hs1 D hD
    hDbounded hK hlambda hlambdaLambda t g hExteriorZero hExteriorOne
  simpa only [g] using hBound

end MathLeanDirichletHeatKernelBounds.Internal.Variational
