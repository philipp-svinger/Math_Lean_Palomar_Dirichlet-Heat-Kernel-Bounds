/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletKernelRepresentation
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletSharpPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletContinuousKernelPieces
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousKernelGluing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionPositivity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The jointly continuous representative of the original Dirichlet kernel. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open Variational
open scoped Topology

/-- The continuous transition density on any time interval for measurable elliptic coefficients. -/
theorem dirichlet_continuous_transition_density_on_interval_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let I := Ioo a b
    let Q := I ×ˢ Ω
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∃ (U : H → SpaceTime d → ℝ) (k : Q → Space d → ℝ),
      (∀ g, IsWeakSolution s K I Ω (U g) 0 ∧ (∀ z, z ∉ Q → U g z = 0) ∧
        (∀ E : Set (Space d), E ⊆ Ω →
          Tendsto (fun t => eLpNorm (fun x => U g (t, x) - g x) 2 (volume.restrict E))
            (𝓝[>] a) (𝓝 0)) ∧ ContinuousOn (U g) Q ∧
        ∀ (t : ℝ) (ht : t ∈ I), (fun x => U g (t, x)) =ᵐ[μ]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
            a t ht.1.le g : Space d → ℝ)) ∧
      Continuous (fun z : Q × Ω => k z.1 z.2) ∧ Measurable (Function.uncurry k) ∧
      (∀ z y, 0 ≤ k z y) ∧ (∀ z y, y ∉ Ω → k z y = 0) ∧
      (∀ z, MemLp (k z) 2 μ ∧
        ∀ g : H, Integrable (fun y => k z y * g y) μ ∧ U g z = ∫ y, k z y * g y ∂μ) ∧
      (∀ (z : Q) (y : Ω), k z y ≤
        (dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper) ^ 2 *
          ((1 / 2 : ℝ) ^ (-(d : ℝ) / (4 * s))) ^ 2 *
          (z.val.1 - a) ^ (-(d : ℝ) / (2 * s))) ∧
      ∀ (τ : ℝ), τ ∈ I → ∀ y ∈ Ω, ∃ v : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo τ b) Ω v 0 ∧
        (∀ z, z ∉ Ioo τ b ×ˢ Ω → v z = 0) ∧
        ∀ z : Q, τ < z.val.1 → v z.val = k z y := by
  intro I Q μ H
  obtain ⟨U, hFamily, _⟩ := dirichlet_bounded_open_evolution_family_exists hd hab hs hs₁ hds
    hlower hupper Ω hΩ hBounded K hK
  have hPieces (τ : I) := dirichlet_continuous_transition_piece_on_interval_exists
    hd τ.property hs hs₁ hds hlower hupper Ω hΩ hBounded K hK
    U (fun g => (hFamily g).2.2.2.1) (fun t ht g => (hFamily g).2.2.2.2 t ht)
  choose p hp hColumns hBound hRows using hPieces
  obtain ⟨k, hkCont, hkZero, hkOverlap, hkRep⟩ :=
    continuous_kernel_pieces_glue_with_overlap Ω hΩ U p hp hRows
  have hkMeas : Measurable (Function.uncurry k) := by
    classical
    let S : Set (Q × Space d) := {z | z.2 ∈ Ω}
    have hS : MeasurableSet S := hΩ.measurableSet.preimage measurable_snd
    let F (z : S) : Q × Ω := (z.val.1, ⟨z.val.2, z.property⟩)
    have hF : Measurable F :=
      (measurable_fst.comp measurable_subtypeVal).prodMk
        ((measurable_snd.comp measurable_subtypeVal).subtype_mk (h := fun z : S => z.property))
    have hDite := Measurable.dite (hkCont.measurable.comp hF) (measurable_const (a := (0 : ℝ))) hS
    have hEq : (fun z : Q × Space d =>
        if hz : z ∈ S then (fun q : Q × Ω => k q.1 q.2) (F ⟨z, hz⟩) else 0) =
        Function.uncurry k := by
      funext z
      by_cases hz : z ∈ S
      · exact dite_eq_left hz
      · have hy : z.2 ∉ Ω := hz
        exact (dite_eq_right hz).trans (hkZero z.1 z.2 hy).symm
    exact hEq ▸ hDite
  have hPos (z : Q) (g : H) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) : 0 ≤ U g z.val := by
    let t := z.val.1
    have ht : t ∈ I := z.property.1
    have hg' : 0 ≤ᵐ[μ] (g : Space d → ℝ) := hg
    have hEvo := dirichlet_evolution_nonnegative hd hs hs₁ hab Ω hΩ
      hBounded hK hlower hupper g hg' t ⟨ht.1.le, ht.2.le⟩
    have hUAE : ∀ᵐ x ∂μ, 0 ≤ U g (t, x) := by
      filter_upwards [hEvo, (hFamily g).2.2.2.2 t ht] with x hx hU
      exact hx.trans_eq hU.symm
    have hU : ContinuousOn (fun x => U g (t, x)) Ω :=
      (hFamily g).2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht, hx⟩)
    exact leOn_of_ae_le_continuousOn volume hΩ continuousOn_const hU hUAE z.val.2 z.property.2
  have hkPos (z : Q) (y : Space d) : 0 ≤ k z y := by
    by_cases hy : y ∈ Ω
    · have hC : ContinuousOn (k z) Ω :=
        continuousOn_iff_continuous_domRestrict.mpr
          (hkCont.comp (continuous_const.prodMk continuous_id))
      exact continuous_kernel_row_nonnegative Ω hΩ (k z) (hkRep z).1 hC
        (fun g hg => (hPos z g hg).trans_eq ((hkRep z).2 g).2) y hy
    · rw [hkZero z y hy]
  refine ⟨U, k, hFamily, hkCont, hkMeas, hkPos, hkZero, hkRep, ?_, ?_⟩
  · intro z y
    let t := z.val.1
    let e : ℝ := -(d : ℝ) / (4 * s)
    let C := dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper
    have hta : a < t := z.property.1.1
    have htb : t < b := z.property.1.2
    let τ : I := ⟨(a + t) / 2, ⟨by linarith only [hta], by linarith only [hta, htb]⟩⟩
    have hτt : τ.val < t := by dsimp [τ]; linarith only [hta]
    let w : ↑(Ioc τ.val b ×ˢ Ω) := ⟨z.val, ⟨⟨hτt, htb.le⟩, z.property.2⟩⟩
    have hA : t - τ.val = (1 / 2 : ℝ) * (t - a) := by dsimp [τ]; ring
    have hB : τ.val - a = (1 / 2 : ℝ) * (t - a) := by dsimp [τ]; ring
    have hGap := sub_pos.mpr hta
    have hExp : e + e = -(d : ℝ) / (2 * s) := by
      dsimp [e]
      field_simp
      ring
    calc
      k z y = p τ (w, y) := hkOverlap τ z hτt y
      _ ≤ |p τ (w, y)| := le_abs_self _
      _ ≤ C ^ 2 * ((t - τ.val) ^ e * (τ.val - a) ^ e) := hBound τ w y
      _ = _ := by
        rw [hA, hB, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hGap.le, ← hExp,
          Real.rpow_add hGap]
        ring
  · intro τ hτ y hy
    let η : I := ⟨τ, hτ⟩
    obtain ⟨v, hv, hvZero, hvEq⟩ := hColumns η ⟨y, hy⟩
    refine ⟨v, hv, hvZero, fun z hz => ?_⟩
    let w : ↑(Ioc τ b ×ˢ Ω) := ⟨z.val, ⟨⟨hz, z.property.1.2.le⟩, z.property.2⟩⟩
    exact (hvEq w z.property.1.2).trans (hkOverlap η z hz ⟨y, hy⟩).symm

/-- Continuous densities for the original evolution starting at (a).
Every column is an actual homogeneous solution after any chosen positive
split, obtained by evolving the Riesz vector of the reversed evaluation. -/
theorem dirichlet_continuous_transition_density_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper a b : ℝ}
    (_ha : 0 ≤ a) (_hb : b ≤ 1) (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (_hΩ' : IsOpen Ω') (_hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (_hKH : IsHolderKernelOn s σ upper (Ioo 0 1 ×ˢ Ω') K) :
    let I := Ioo a b
    let Q := I ×ˢ Ω
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∃ (U : H → SpaceTime d → ℝ) (k : Q → Space d → ℝ),
      (∀ g, IsWeakSolution s K I Ω (U g) 0 ∧ (∀ z, z ∉ Q → U g z = 0) ∧
        (∀ E : Set (Space d), E ⊆ Ω →
          Tendsto (fun t => eLpNorm (fun x => U g (t, x) - g x) 2 (volume.restrict E))
            (𝓝[>] a) (𝓝 0)) ∧ ContinuousOn (U g) Q ∧
        ∀ (t : ℝ) (ht : t ∈ I), (fun x => U g (t, x)) =ᵐ[μ]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
            a t ht.1.le g : Space d → ℝ)) ∧
      Continuous (fun z : Q × Ω => k z.1 z.2) ∧ Measurable (Function.uncurry k) ∧
      (∀ z y, 0 ≤ k z y) ∧ (∀ z y, y ∉ Ω → k z y = 0) ∧
      (∀ z, MemLp (k z) 2 μ ∧
        ∀ g : H, Integrable (fun y => k z y * g y) μ ∧ U g z = ∫ y, k z y * g y ∂μ) ∧
      (∀ (z : Q) (y : Ω), k z y ≤
        (dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper) ^ 2 *
          ((1 / 2 : ℝ) ^ (-(d : ℝ) / (4 * s))) ^ 2 *
          (z.val.1 - a) ^ (-(d : ℝ) / (2 * s))) ∧
      ∀ (τ : ℝ), τ ∈ I → ∀ y ∈ Ω, ∃ v : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo τ b) Ω v 0 ∧
        (∀ z, z ∉ Ioo τ b ×ˢ Ω → v z = 0) ∧
        ∀ z : Q, τ < z.val.1 → v z.val = k z y := by
  exact dirichlet_continuous_transition_density_on_interval_exists hd hab hs hs₁ hds hlower hupper
    Ω hΩ.1 hBounded K hK

/-- A single jointly continuous public Dirichlet kernel has the homogeneous
weak equation on every positive-time strip and the scale-sharp on-diagonal
upper bound with a constant uniform over the original kernels. -/
theorem dirichlet_continuous_heat_kernel_columns_and_bound_exist
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω') :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (Ioo 0 1 ×ˢ Ω') K →
    ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
      ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
        (Ioo 0 1 ×ˢ (Ω ×ˢ Ω)) ∧
      (∀ τ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ω,
        IsWeakSolution s K (Ioo τ 1) Ω (fun z => p z.1 z.2 y) 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω, p t x y ≤ C * t ^ (-(d : ℝ) / (2 * s)) := by
  have hd : 0 < d := by exact_mod_cast (show 0 < 2 * s by positivity).trans hds
  let D := dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper
  have hD := dirichletPointEvaluationConstant_pos hd hs hs₁ hds hlower hupper
  refine ⟨D ^ 2 * ((1 / 2 : ℝ) ^ (-(d : ℝ) / (4 * s))) ^ 2,
    mul_pos (pow_pos hD 2) (by positivity), ?_⟩
  intro K hK hKH
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  let I := Ioo (0 : ℝ) 1
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  let Q := I ×ˢ Ω
  obtain ⟨U, k, hFamily, hkCont, hkMeas, hkPos, _, hkRep, hBound, hColumns⟩ :=
    dirichlet_continuous_transition_density_exists hd le_rfl le_rfl h01
      hs hs₁ hds hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  have hInit (g : H) : HasInitialTrace Ω (U g) g :=
    fun D _ hD => (hFamily g).2.2.1 D hD
  obtain ⟨p, hp, hpEq⟩ := dirichlet_kernel_representation_and_density_eq_exists
    hd hs hs₁ Ω hΩ.1 hK hlower hupper U k (fun g => (hFamily g).1)
    (fun g => (hFamily g).2.1) hInit hkMeas hkPos (fun z => (hkRep z).2)
  refine ⟨p, hp, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_, ?_⟩
  · let D := I ×ˢ (Ω ×ˢ Ω)
    let F (z : D) : Q × Ω :=
      (⟨(z.val.1, z.val.2.1), ⟨z.property.1, z.property.2.1⟩⟩, ⟨z.val.2.2, z.property.2.2⟩)
    have hF : Continuous F := by
      have hv : Continuous (Subtype.val : D → ℝ × Space d × Space d) := continuous_subtypeVal
      exact ((hv.fst.prodMk hv.snd.fst).subtype_mk _).prodMk (hv.snd.snd.subtype_mk _)
    exact (hkCont.comp hF).congr (fun z => (hpEq (F z).1 (F z).2.val (F z).2.property).symm)
  · intro τ hτ y hy
    obtain ⟨v, hv, hvZero, hvEq⟩ := hColumns τ hτ y hy
    refine IsWeakSolution.congr_ae s K _ Ω v _ 0 0 hv ?_ EventuallyEq.rfl
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
      MeasurableSet (Ioo τ (1 : ℝ) ×ˢ (univ : Set (Space d))))] with z hz
    have ht : z.1 ∈ I := ⟨hτ.1.trans hz.1.1, hz.1.2⟩
    by_cases hx : z.2 ∈ Ω
    · let w : Q := ⟨z, ⟨ht, hx⟩⟩
      exact (hvEq w hz.1.1).trans (hpEq w y hy).symm
    · exact (hvZero z (fun h => hx h.2)).trans (hp.2.2.1 z.1 ht z.2 y (Or.inl hx)).symm
  · intro t ht x hx y hy
    let z : Q := ⟨(t, x), ⟨ht, hx⟩⟩
    calc
      p t x y = k z y := hpEq z y hy
      _ ≤ _ := by simpa only [z, sub_zero] using hBound z ⟨y, hy⟩

/-- The same continuous public kernel solves the equation in each column
on every strip starting at positive time. -/
theorem dirichlet_continuous_heat_kernel_columns_exist
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo 0 1 ×ˢ Ω') K) :
    ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
      ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
        (Ioo 0 1 ×ˢ (Ω ×ˢ Ω)) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ω,
        IsWeakSolution s K (Ioo τ 1) Ω (fun z => p z.1 z.2 y) 0 := by
  obtain ⟨_, _, hKernel⟩ := dirichlet_continuous_heat_kernel_columns_and_bound_exist
    hs hs₁ hds hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub
  obtain ⟨p, hp, hc, hColumns, _⟩ := hKernel K hK hKH
  exact ⟨p, hp, hc, hColumns⟩

/-- The original Dirichlet evolution starting at zero has a kernel satisfying
the full public representation predicate and jointly continuous on its
interior time and space variables. -/
theorem dirichlet_continuous_heat_kernel_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo 0 1 ×ˢ Ω') K) :
    ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
      ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
        (Ioo 0 1 ×ˢ (Ω ×ˢ Ω)) := by
  obtain ⟨p, hp, hc, _⟩ := dirichlet_continuous_heat_kernel_columns_exist
    hs hs₁ hds hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact ⟨p, hp, hc⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
