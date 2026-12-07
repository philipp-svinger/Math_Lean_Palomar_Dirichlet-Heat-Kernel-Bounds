/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughOpenEvaluationGluing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughEvolutionInteriorChart
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughForwardKernelColumns

/-! Evaluation maps for the Dirichlet evolution on bounded open domains. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set Variational

/-- On a bounded open domain, the canonical homogeneous Dirichlet evolution
has continuous bounded-linear evaluations on every terminal-half-open slab.
The slab is `Ioc a b`: it includes the terminal time and excludes the initial
time. -/
theorem bounded_open_dirichlet_evaluations_exist
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω) :
    has_dirichlet_evolution_evaluations hd hs hs₁ hlower hupper Ω hΩ hBounded := by
  classical
  obtain ⟨β, hβ, hβCap, hDomainCharts⟩ :=
    dirichlet_rough_evolution_interior_chart_exists hd hs hs₁ hds hlower hupper
  obtain ⟨C₀, hC₀, hCharts⟩ := hDomainCharts Ω hΩ hBounded
  intro a b hab K hK
  let J := Ioc a b
  let S := J ×ˢ Ω
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  let E (t : ℝ) (ht : t ∈ J) : H →L[ℝ] H :=
    dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a t ht.1.le
  obtain ⟨r, t₀, W, hr, hStart, hTop, hFit, hW, hCover, hWD⟩ :=
    rough_open_backward_chart_cover_exists hs hab Ω hΩ
  have hChartData (g : H) := hCharts a b hab K hK g
  choose u hu hZero hSection hChart using hChartData
  have hEnergyPath (g : H) :
      ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
        ∀ t, ∀ ht : t ∈ Icc a b,
          h t = evolution (energyTriple hd s hs hs₁ Ω hΩ)
            (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper) a t ht.1 g := by
    let hg : MemLp (g : Space d → ℝ) 2 μ := Lp.memLp g
    obtain ⟨u₀, h, hWeak, hExterior, hCont, hInitial, hSections, hEvo, hNorm, hLimit⟩ :=
      dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper
        (g : Space d → ℝ) hg
    rw [Lp.toLp_coeFn g hg] at hEvo
    exact ⟨h, hCont, hEvo⟩
  choose h hPathContIcc hPathEvo using hEnergyPath
  have hPathCont (g : H) : ContinuousOn (h g) J :=
    (hPathContIcc g).mono (fun _ ht => ⟨ht.1.le, ht.2⟩)
  have hPathEq (g : H) (t : ℝ) (ht : t ∈ J) : h g t = E t ht g := by
    have htIcc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    calc
      h g t = evolution (energyTriple hd s hs hs₁ Ω hΩ)
          (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper) a t htIcc.1 g :=
        hPathEvo g t htIcc
      _ = E t ht g := by
        symm
        exact dirichlet_evolution_operator_apply hd hs hs₁ Ω hΩ hBounded hK
          hlower hupper a t ht.1.le g
  have hTrace (g : H) (t : ℝ) (ht : t ∈ J) :
      (h g t : Space d → ℝ) =ᵐ[μ] (fun x => u g (t, x)) := by
    have htIcc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hSectionOp : (fun x => u g (t, x)) =ᵐ[μ] (E t ht g : Space d → ℝ) := by
      simpa [E] using hSection g t htIcc
    rw [hPathEq g t ht]
    exact hSectionOp.symm
  let ρ (i : S) : Ioi (0 : ℝ) := ⟨r i, hr i⟩
  let D (i : S) : Set (SpaceTime d) :=
    Ioc (t₀ i - (1 / 4 : ℝ) * r i ^ (2 * s)) (t₀ i) ×ˢ
      ball i.val.2 (r i / 4)
  let C (i : S) : ℝ := C₀ (ρ i)
  have hChartFor (i : S) (g : H) :
      ∃ v : SpaceTime d → ℝ,
        ContinuousOn v (D i) ∧
        u g =ᵐ[volume.restrict (D i)] v ∧
        (∀ z ∈ D i, |v z| ≤ C i * ‖g‖) ∧
        (∀ z ∈ D i, ∀ w ∈ D i,
          |v z - v w| ≤ C i * ‖g‖ *
            (‖z.2 - w.2‖ ^ β + |z.1 - w.1| ^ (β / (2 * s)))) := by
    obtain ⟨v, hv, hRep, hHeight, hHolder, hSlice⟩ :=
      hChart g (ρ i) (t₀ i) i.val.2 (hStart i) (hTop i) (hFit i)
    refine ⟨v, ?_, hRep, ?_, ?_⟩
    · simpa only [D] using hv
    · simpa only [C, ρ] using hHeight
    · simpa only [C, ρ] using hHolder
  choose v hv hRep hHeight hHolder using hChartFor
  have hC (i : S) : 0 ≤ C i := (hC₀ (ρ i)).le
  have hRepChart (i : S) (g : H) :
      IsContinuousRepresentativeOn (D i) (u g) (v i g) :=
    ⟨hv i g, hRep i g⟩
  have hBoundChart (i : S) (g : H) (z : SpaceTime d) (hz : z ∈ D i) :
      |v i g z| ≤ C i * ‖g‖ := hHeight i g z hz
  have hHolderChart (i : S) (g : H) (z : SpaceTime d) (hz : z ∈ D i)
      (w : SpaceTime d) (hw : w ∈ D i) :
      |v i g z - v i g w| ≤ C i * ‖g‖ *
        (‖z.2 - w.2‖ ^ β + |z.1 - w.1| ^ (β / (2 * s))) :=
    hHolder i g z hz w hw
  obtain ⟨ev, hev, hevSection⟩ :=
    rough_open_closed_top_evaluation_glue hs hβ hab Ω hΩ
      E u h W D C v hPathCont (fun t ht g => hPathEq g t ht)
      (fun t ht g => hTrace g t ht) hW
      (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hCover ⟨z,hz⟩⟩) hWD hC
      hRepChart hBoundChart hHolderChart
  refine ⟨ev, hev, ?_⟩
  intro t ht g
  simpa [E] using hevSection t ht g

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
