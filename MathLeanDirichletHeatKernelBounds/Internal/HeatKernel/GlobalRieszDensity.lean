/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousKernelComposition

/-! Whole-space midpoint densities from the two continuous L² evaluation fields.

The evaluation families are the fixed-time slices produced by
`wholeSpace_evolution_evaluations_exist` in
`GlobalEvolutionEvaluations`. The theorem below is stated
on ambient `Space d` and `Lp ℝ 2 volume`; it does not impose boundedness on
the spatial domain or use positivity of the data.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped InnerProductSpace

/-- The real whole-space `L²` Hilbert space in dimension `d`. -/
abbrev WholeSpaceL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (Space d))

/-- Restrict the space-time evaluation field to a
fixed time. Its continuity is inherited from the joint evaluation
field on `Ioc a b ×ˢ univ`.
-/
noncomputable def wholeSpaceEvaluationSlice
    {d : ℕ} {a b : ℝ}
    (ev : ↑(Ioc a b ×ˢ (univ : Set (Space d))) →
      WholeSpaceL2 d →L[ℝ] ℝ)
    (t : ℝ) (ht : t ∈ Ioc a b) : Space d → WholeSpaceL2 d →L[ℝ] ℝ :=
  fun x => ev ⟨(t, x), ⟨ht, mem_univ x⟩⟩

/-- A fixed-time slice of a jointly continuous whole-space evaluation field is
continuous in operator norm on all of `Space d`.
-/
theorem continuous_wholeSpaceEvaluationSlice
    {d : ℕ} {a b : ℝ}
    (ev : ↑(Ioc a b ×ˢ (univ : Set (Space d))) →
      WholeSpaceL2 d →L[ℝ] ℝ)
    (hev : Continuous ev) (t : ℝ) (ht : t ∈ Ioc a b) :
    Continuous (wholeSpaceEvaluationSlice ev t ht) := by
  have hSection : Continuous (fun x : Space d =>
      (⟨(t, x), ⟨ht, mem_univ x⟩⟩ :
        ↑(Ioc a b ×ˢ (univ : Set (Space d))))) :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  exact hev.comp hSection

/-- The continuous whole-space kernel for a two-step evolution is the pairing of the Riesz vectors
of its endpoint evaluation fields. The adjoint of the early evolution gives the L² rows, and the
later evolution gives the L² columns. -/
theorem wholeSpace_midpoint_riesz_density_exists
    {d : ℕ}
    (A B R : WholeSpaceL2 d →L[ℝ] WholeSpaceL2 d)
    (hAdj : ∀ g f, ⟪g, A f⟫_ℝ = ⟪B g, f⟫_ℝ)
    (F D : Space d → WholeSpaceL2 d →L[ℝ] ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hFRep : ∀ g : WholeSpaceL2 d, ∀ᵐ x ∂volume, F x g = (R g) x)
    (hDRep : ∀ g : WholeSpaceL2 d, ∀ᵐ y ∂volume, D y g = (B g) y) :
    ∃ p : Space d × Space d → ℝ, Continuous p ∧
      (∀ x y, p (x, y) = kernelEvaluationPairing (F x) (D y)) ∧
      (∀ x y, |p (x, y)| ≤ ‖F x‖ * ‖D y‖) ∧
      (∀ x, (fun y => p (x, y)) =ᵐ[volume]
        (fun y => (B ((InnerProductSpace.toDual ℝ (WholeSpaceL2 d)).symm (F x))) y)) ∧
      (∀ y, ∃ v : WholeSpaceL2 d,
        (∀ x, p (x, y) = F x v) ∧
        (∀ᵐ x ∂volume, p (x, y) = (R v) x)) ∧
      (∀ x, MemLp (fun y => p (x, y)) 2 volume ∧
        ∀ f : WholeSpaceL2 d,
          Integrable (fun y => p (x, y) * f y) volume ∧
          F x (A f) = ∫ y, p (x, y) * f y ∂volume) ∧
      (∀ f : WholeSpaceL2 d, ∀ᵐ x ∂volume,
        (R (A f)) x = ∫ y, p (x, y) * f y ∂volume) := by
  let H := WholeSpaceL2 d
  let r : Space d → H := fun x => (InnerProductSpace.toDual ℝ H).symm (F x)
  have hr : Continuous r := by
    dsimp [r]
    exact ((InnerProductSpace.toDual ℝ H).symm).continuous.comp hF
  let p : Space d × Space d → ℝ := fun z => D z.2 (r z.1)
  have hp : Continuous p := by
    change Continuous (fun z : Space d × Space d => D z.2 (r z.1))
    exact Continuous.clm_apply (hD.comp continuous_snd) (hr.comp continuous_fst)
  have hRowAE (x : Space d) :
      (fun y => p (x, y)) =ᵐ[volume] (fun y => (B (r x)) y) := by
    change (fun y => D y (r x)) =ᵐ[volume] (fun y => (B (r x)) y)
    exact hDRep (r x)
  have hColumns (y : Space d) :
      ∃ v : H, (∀ x, p (x, y) = F x v) ∧
        (∀ᵐ x ∂volume, p (x, y) = (R v) x) := by
    let v : H := (InnerProductSpace.toDual ℝ H).symm (D y)
    refine ⟨v, ?_, ?_⟩
    · intro x
      change D y (r x) = F x v
      calc
        D y (r x) = ⟪v, r x⟫_ℝ :=
          (InnerProductSpace.toDual_symm_apply (x := r x) (y := D y)).symm
        _ = ⟪r x, v⟫_ℝ := real_inner_comm _ _
        _ = F x v := InnerProductSpace.toDual_symm_apply (x := v) (y := F x)
    · filter_upwards [hFRep v] with x hx
      exact (show p (x, y) = F x v from by
        change D y (r x) = F x v
        calc
          D y (r x) = ⟪v, r x⟫_ℝ :=
            (InnerProductSpace.toDual_symm_apply (x := r x) (y := D y)).symm
          _ = ⟪r x, v⟫_ℝ := real_inner_comm _ _
          _ = F x v := InnerProductSpace.toDual_symm_apply (x := v) (y := F x)).trans hx
  have hBound (x y : Space d) : |p (x, y)| ≤ ‖F x‖ * ‖D y‖ := by
    rw [mul_comm]
    calc
      |p (x, y)| = ‖D y (r x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D y‖ * ‖r x‖ := (D y).le_opNorm (r x)
      _ = ‖D y‖ * ‖F x‖ := by rw [LinearIsometryEquiv.norm_map]
  have hRows (x : Space d) :
      MemLp (fun y => p (x, y)) 2 volume ∧
        ∀ f : H, Integrable (fun y => p (x, y) * f y) volume ∧
          F x (A f) = ∫ y, p (x, y) * f y ∂volume := by
    refine ⟨MemLp.ae_eq (hRowAE x).symm (Lp.memLp (B (r x))), ?_⟩
    intro f
    have hPairAE :
        (fun y => ⟪(B (r x)) y, f y⟫_ℝ) =ᵐ[volume]
          (fun y => p (x, y) * f y) := by
      filter_upwards [hRowAE x] with y hy
      rw [Real.inner_apply, ← hy, mul_comm]
    refine ⟨(L2.integrable_inner (B (r x)) f).congr hPairAE, ?_⟩
    calc
      F x (A f) = ⟪r x, A f⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply (x := A f) (y := F x)).symm
      _ = ⟪B (r x), f⟫_ℝ := hAdj (r x) f
      _ = ∫ y, p (x, y) * f y ∂volume := by
        rw [L2.inner_def]
        exact integral_congr_ae hPairAE
  have hComposition (f : H) : ∀ᵐ x ∂volume,
      (R (A f)) x = ∫ y, p (x, y) * f y ∂volume := by
    filter_upwards [hFRep (A f)] with x hx
    exact hx.symm.trans ((hRows x).2 f).2
  refine ⟨p, hp, ?_, hBound, hRowAE, hColumns, hRows, hComposition⟩
  intro x y
  rfl

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
