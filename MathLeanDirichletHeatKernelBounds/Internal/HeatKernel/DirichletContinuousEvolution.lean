/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEvolutionSections
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletContinuousRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The actual continuous homogeneous evolution at arbitrary ordered times. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- Continuous representatives of the canonical Dirichlet evolution
on an arbitrary open evolution cylinder, with exact energy sections and
point-evaluation bounds chosen before the L² datum. -/
theorem dirichlet_continuous_evolution_family_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper a b : ℝ} (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩBounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hΩSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo a b ×ˢ Ω') K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Q := Ioo a b ×ˢ Ω
    ∃ U : H → SpaceTime d → ℝ,
      (∀ g, IsWeakSolution s K (Ioo a b) Ω (U g) 0 ∧ (∀ z, z ∉ Q → U g z = 0) ∧
        (∀ D : Set (Space d), D ⊆ Ω →
          Tendsto (fun t => eLpNorm (fun x => U g (t, x) - g x) 2 (volume.restrict D))
            (𝓝[>] a) (𝓝 0)) ∧
        ContinuousOn (U g) Q ∧
        ∀ (t : ℝ) (ht : t ∈ Ioo a b), (fun x => U g (t, x)) =ᵐ[μ]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hΩBounded hK hlower hupper
            a t ht.1.le g : Space d → ℝ)) ∧
      ∀ z ∈ Q, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : H, ‖U g z‖ ≤ C * ‖g‖ := by
  classical
  intro μ H Q
  let I := Ioo a b
  have hLocal (R : ℝ) (hR : 0 < R) :=
    dirichletEvolution_local_bound hd hs hs₁ hds lower upper hlower hupper Ω hΩ.1 hΩBounded R hR
  choose C hC hSmooth using hLocal
  have hFit (z : Q) := dirichlet_small_backward_chart_exists hs hΩ' hΩSub z.val.1 z.val.2
    z.property.1 z.property.2
  choose t₀ R hCenter hR hR₁ hWindow hBall hIn using hFit
  let B (z : Q) := C (R z) (hR z)
  have hRep (g : H) : ∃ U : SpaceTime d → ℝ,
      IsWeakSolution s K I Ω U 0 ∧ (∀ z, z ∉ Q → U z = 0) ∧ (∀ D : Set (Space d), D ⊆ Ω →
        Tendsto (fun t => eLpNorm (fun x => U (t, x) - g x) 2 (volume.restrict D))
          (𝓝[>] a) (𝓝 0)) ∧
      ContinuousOn U Q ∧
      (∀ (t : ℝ) (ht : t ∈ I), (fun x => U (t, x)) =ᵐ[μ] (dirichlet_evolution_operator hd hs hs₁ Ω
        hΩ.1 hΩBounded hK hlower hupper
        a t ht.1.le g : Space d → ℝ)) ∧
      (∀ z : Q, ‖U z‖ ≤ B z * ‖g‖) := by
    have hg : MemLp (g : Space d → ℝ) 2 μ := Lp.memLp g
    obtain ⟨u, h, hu, hZero, hCont, _, hSections, hEvolution, hNorm, hInit⟩ :=
      dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ.1 hΩBounded hK hlower hupper g hg
    have hG : hg.toLp g = g := Lp.toLp_coeFn g hg
    rw [hG] at hEvolution hNorm
    have hAt (t : ℝ) (ht : t ∈ I) :
        (h t : Space d → ℝ) =ᵐ[μ] (fun x => u (t, x)) := by
      obtain ⟨hm, heq⟩ := hSections t ⟨ht.1.le, ht.2.le⟩
      exact heq ▸ hm.coeFn_toLp
    have hMass (t : ℝ) (ht : t ∈ I) :
        MemLp (fun x => u (t, x)) 2 μ ∧ (eLpNorm (fun x => u (t, x)) 2 μ).toReal ≤ ‖g‖ := by
      obtain ⟨hm, heq⟩ := hSections t ⟨ht.1.le, ht.2.le⟩
      refine ⟨hm, ?_⟩
      rw [← Lp.norm_toLp _ hm, heq]
      exact hNorm t ⟨ht.1.le, ht.2.le⟩
    have hT (t : ℝ) (x : Space d) (r : ℝ) (_hx : x ∈ Ω) (hr : 0 < r) (_hr₁ : r ≤ 1)
        (hWin : backwardInterval s t r ⊆ I) (_hBall : ball x r ⊆ Ω') :
        tailTimeNorm ∞ (backwardInterval s t r) s (r * (1 / 2)) x u < ∞ := by
      have h := (hSmooth r hr a b t x K hK hWin u ‖g‖ (norm_nonneg _) hu
        (fun z hz => hZero z.1 z.2 hz) hMass).1
      simpa only [show r * (1 / 2) = r / 2 by ring] using h
    obtain ⟨U, hU, hUzero⟩ := homogeneous_dirichlet_continuous_representative_exists
      hab hs hs₁ hds hα hαs hσ hσs hlower hupper Ω Ω' hΩ hΩ' hΩSub K hK hKH
      u hu (fun t _ x hx => hZero t x hx) hT
    have hSectionsU := continuousEvolution_sections_eq hab Ω hΩ.1 h
      (hCont.mono Ioo_subset_Icc_self) u U hU.1 hU.2.symm hAt
    have hUeq : u =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] U := by
      have hSplit : I ×ˢ (univ : Set (Space d)) = Q ∪ (I ×ˢ Ωᶜ) := by
        ext z
        simp only [Q, Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_compl_iff]
        tauto
      rw [hSplit]
      refine (ae_restrict_union_iff Q (I ×ˢ Ωᶜ) (fun z => u z = U z)).mpr ⟨hU.2, ?_⟩
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.1.measurableSet.compl)] with z hz
      rw [hZero z.1 z.2 hz.2, hUzero z (fun h => hz.2 h.2)]
    refine ⟨U, IsWeakSolution.congr_ae s K I Ω u U 0 0 hu hUeq EventuallyEq.rfl,
      hUzero, ?_, hU.1, ?_, ?_⟩
    · intro D hD
      refine (hInit D hD).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hD (hSectionsU t ht).1] with x hx
      rw [hx]
    · intro t ht
      have hEq := (hSectionsU t ht).1.trans (hAt t ht).symm
      rw [hEvolution t ⟨ht.1.le, ht.2.le⟩] at hEq
      exact hEq
    · intro z
      let P := centeredCylinder s (univ : Set (Space d)) (t₀ z) z.val.2 (R z * (1 / 2))
      have hzP : z.val ∈ P := hIn z
      have hP : IsOpen P := isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball)
      have hAbs : ∀ᵐ w ∂volume.restrict P, |u w| ≤ B z * ‖g‖ := by
        have h := (hSmooth (R z) (hR z) a b (t₀ z) z.val.2 K hK (hWindow z)
          u ‖g‖ (norm_nonneg _) hu (fun w hw => hZero w.1 w.2 hw) hMass).2
        simpa only [P, B, show R z * (1 / 2) = R z / 2 by ring] using h
      have hAE : ∀ᵐ w ∂volume.restrict (P ∩ Q), |U w| ≤ B z * ‖g‖ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hAbs,
          ae_restrict_of_ae_restrict_of_subset inter_subset_right hU.2] with w hw hEq
        exact hEq ▸ hw
      rw [Real.norm_eq_abs]
      exact leOn_of_ae_le_continuousOn volume (hP.inter (isOpen_Ioo.prod hΩ.1))
        (continuous_abs.comp_continuousOn (hU.1.mono inter_subset_right)) continuousOn_const hAE
        z ⟨hzP, z.property⟩
  choose U hWeak hZero hInit hCont hSections hB using hRep
  refine ⟨U, fun g => ⟨hWeak g, hZero g, hInit g, hCont g, hSections g⟩, ?_⟩
  intro z hz
  exact ⟨B ⟨z, hz⟩, (hC (R ⟨z, hz⟩) (hR ⟨z, hz⟩)).le, fun g => hB g ⟨z, hz⟩⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
