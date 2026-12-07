/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenKernelProperties
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDensity
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TerminalClockEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TerminalClockEquation

/-! The physical backward point-source problem used in the proof of Proposition 9.2. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- At each interior pole, the row of the kernel in Proposition 9.2 solves
the physical adjoint problem on every strip before the terminal time.
It has the terminal Dirac trace against every continuous spatial test. -/
theorem bounded_open_dirichlet_terminal_point_source
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C_upper : ℝ, 0 < C_upper ∧
    ∃ c_lower : {depth : ℝ // 0 < depth} → ℝ,
      (∀ depth, 0 < c_lower depth) ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
        (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
        hK hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      ∃ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
        (∀ (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1), ∀ x : Ω, ∃ v : SpaceTime d → ℝ,
          (∀ t, ∀ ht : t ∈ Ico (0 : ℝ) b, ∀ y : Space d,
            v (t,y) = (k ⟨(t,b),⟨ht.1,ht.2,hb.2.le⟩⟩).ambientDensity x.val y) ∧
          (∀ z, z ∉ Ico (0 : ℝ) b ×ˢ Ω → v z = 0) ∧
          (∀ ψ : Space d → ℝ, Continuous ψ →
            Tendsto (fun t => ∫ y, v (t,y) * ψ y) (𝓝[<] b) (𝓝 (ψ x.val))) ∧
          ∀ l ∈ Ioo (0 : ℝ) b, ∀ a ∈ Ico (0 : ℝ) l, ContinuousOn v (Ico a l ×ˢ Ω) ∧
            (AEStronglyMeasurable v
           ((volume : Measure (SpaceTime d)).restrict (Ioo a l ×ˢ univ)) ∧
         mixedLpNorm ∞ 2 (Ioo a l) Ω v < ∞ ∧
         mixedLpNorm 2 2 (Ioo a l) Ω v < ∞ ∧
         (∃ U : Set (Space d), IsOpen U ∧ closure Ω ⊆ U ∧
           (∫⁻ t in Ioo a l,
             fractionalEnergy s Ω U (fun x => v (t, x))) < ∞) ∧
         (∫⁻ t in Ioo a l,
           weightedTailNorm s (fun x => v (t, x))) < ∞) ∧
        ∀ φ φt : SpaceTime d → ℝ, IsWeakTestFunction s (Ioo a l) Ω φ φt →
          Integrable (fun z : SpaceTime d => v z * φt z)
            ((volume : Measure (SpaceTime d)).restrict (Ioo a l ×ˢ Ω)) ∧
          Integrable (fun z : ℝ × (Space d × Space d) =>
            (v (z.1,z.2.1) - v (z.1,z.2.2)) *
              (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
            ((volume : Measure (ℝ × (Space d × Space d))).restrict (Ioo a l ×ˢ univ)) ∧
          Integrable (fun t => energyForm K t (fun x => v (t,x))
            (fun x => φ (t, x))) ((volume : Measure ℝ).restrict (Ioo a l)) ∧
          (∫ z, v z * φt z
            ∂(volume : Measure (SpaceTime d)).restrict (Ioo a l ×ˢ Ω)) +
            ∫ t in Ioo a l, energyForm K t (fun x => v (t,x))
              (fun x => φ (t, x)) = 0) ∧
        (∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (x y : Ω),
          (k ⟨(a, b), ⟨ha, hab, hb.le⟩⟩).density (x, y) ≤
            C_upper * wholeSpaceHeatKernelProfile s (b - a) x.val y.val) ∧
        ∀ (depth : {depth : ℝ // 0 < depth})
          (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (x y : Ω),
          depth.val * (b - a) ^ (1 / (2 * s)) ≤
            min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) →
          c_lower depth * wholeSpaceHeatKernelProfile s (b - a) x.val y.val ≤
            (k ⟨(a, b), ⟨ha, hab, hb.le⟩⟩).density (x, y) := by
  obtain ⟨C,hC,c,hc,H⟩ := bounded_open_dirichlet_heat_kernel_properties
    hd hs hs₁ hds hlower hupper
  refine ⟨C,hC,c,hc,?_⟩
  intro Ω hΩ hBounded K hK S P Q
  obtain ⟨k, _, _, hBack, hUpper, hLower⟩ := H Ω hΩ hBounded K hK
  refine ⟨k,?_,hUpper,hLower⟩
  intro b hb x
  obtain ⟨w, hDensity, hZero, hWeak, hDirac⟩ := hBack b hb x
  let v := terminalClockPhysicalProfile b w
  have hElapsed {t : ℝ} (ht : t ∈ Ico 0 b) : b-t ∈ Ioc 0 b :=
    ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
  have hPhysical : ∀ z, z ∉ Ico (0 : ℝ) b ×ˢ Ω → v z = 0 := by
    intro z hz
    apply hZero (b-z.1,z.2)
    rintro ⟨⟨h₁,h₂⟩,hx⟩
    exact hz ⟨⟨by linarith,by linarith⟩,hx⟩
  refine ⟨v,?_,hPhysical,?_,?_⟩
  · intro t ht y
    by_cases hy : y ∈ Ω
    · have h := hDensity (b-t) (hElapsed ht) ⟨y,hy⟩
      change w (b-t,y) = _
      rw [ContinuousEndpointKernel.ambientDensity_of_mem _ x.property hy]
      exact h.trans (congrArg (fun ab : S => (k ab).density (x,⟨y,hy⟩))
        (Subtype.ext (Prod.ext (sub_sub_cancel b t) rfl)))
    · exact (hPhysical (t,y) (fun h => hy h.2)).trans
        (ContinuousEndpointKernel.ambientDensity_eq_zero _ (Or.inr hy)).symm
  · intro ψ hψ
    have hClock : Tendsto (fun t : ℝ => b-t) (𝓝[<] b) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hId : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [sub_self] using (tendsto_const_nhds (x := b)).sub hId
      · filter_upwards [self_mem_nhdsWithin (a := b) (s := Iio b)] with t ht
        exact sub_pos.mpr ht
    exact (hDirac ψ hψ).comp hClock
  · intro l hl a ha
    have he : b-l ∈ Ioo 0 b := ⟨sub_pos.mpr hl.2,sub_lt_self _ hl.1⟩
    obtain ⟨hw,hcont⟩ := hWeak (b-l) he
    have hw' := IsWeakSolution.restrict s (reverseKernel 0 b K) (Ioo (b-l) b)
      (Ioo (b-l) (b-a)) Ω Ω w 0 hw isOpen_Ioo
      (Ioo_subset_Ioo le_rfl (sub_le_self _ ha.1)) hΩ (Subset.rfl)
    have hC' : ContinuousOn v (Ico a l ×ˢ Ω) := by
      apply hcont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      rintro z ⟨ht,hx⟩
      exact ⟨⟨sub_lt_sub_left ht.2 b,sub_le_self _ (ha.1.trans ht.1)⟩,hx⟩
    exact ⟨hC',energyClass_reflected_interval s a l b K Ω w hw',
      fun _ _ hφ => adjoint_equation_on_reflected_strip (a := a) (b := l) (c := b) Ω K w hw' hφ⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
