/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughForwardKernelColumns
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryProfileFactors
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryDonorProfile
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletUnitMassEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.InitialConstantPointwise
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.InitialConstantWeakExtension
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletInitialDiracTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Initial section masses and pointwise Dirac traces on bounded open domains. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped Topology

/-- Both actual endpoint section masses approach one at each interior pole.
The time threshold and power estimate are uniform over transition intervals.
The canonical evolutions with unit initial load supply the weak solutions
and the initial traces, for both orientations of the kernel. -/
theorem dirichlet_rough_transition_section_masses_close_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hEvaluations :
      has_dirichlet_evolution_evaluations hd hs hs₁ hlower hupper Ω hΩ hΩb) :
    ∀ x : Ω, ∃ δ C β : ℝ, 0 < δ ∧ 0 < C ∧ 0 < β ∧
      ∀ {a b : ℝ}, 0 ≤ a → ∀ (hab : a < b), b ≤ 1 → b - a < δ →
        let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hΩb hK hlower hupper a b hab.le
        let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hΩb
          hK hlower hupper a b hab.le
        ∀ k : ContinuousEndpointKernel Ω P Q,
          |(∫ z in Ω, k.row x z) - 1| ≤ C * (b - a) ^ β ∧
            |(∫ z in Ω, k.column x z) - 1| ≤ C * (b - a) ^ β := by
  intro x
  obtain ⟨δ, B, γ, hδ, hB, hγ, _, hPoint⟩ :=
    homogeneous_initial_constant_pointwise_exists hd hs hs₁ lower upper hlower hupper
      Ω hΩ hΩb x.val x.property
  let β := γ / (2 * s)
  let C := B / (4 * δ) ^ β
  have hβ : 0 < β := div_pos hγ (mul_pos zero_lt_two hs)
  have hδ₄ : 0 < 4 * δ := mul_pos (by norm_num) hδ
  have hC : 0 < C := div_pos hB (Real.rpow_pos_of_pos hδ₄ β)
  refine ⟨δ, C, β, hδ, hC, hβ, ?_⟩
  intro a b ha hab hb hSmall P Q k
  let μ := (volume : Measure (Space d)).restrict Ω
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let H := Lp ℝ 2 μ
  let hOne : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ := memLp_const 1
  let g := hOne.toLp (fun _ : Space d => (1 : ℝ))
  let S := Ioc a b ×ˢ Ω
  have hTop : b ∈ Ioc a b := ⟨hab, le_rfl⟩
  let Kᵣ := reverseKernel a b K
  have hKᵣ : IsEllipticKernel s lower upper Kᵣ := IsEllipticKernel.reverse hK a b
  have hBound
      (L : Kernel d) (hL : IsEllipticKernel s lower upper L)
      (E : S → H →L[ℝ] ℝ) (hE : Continuous E)
      (hEE : ∀ (t : ℝ) (ht : t ∈ Ioc a b) (f : H), ∀ᵐ y ∂μ,
        ∀ hy : y ∈ Ω, E ⟨(t, y), ⟨ht, hy⟩⟩ f =
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hΩb hL hlower hupper
            a t ht.1.le f) y)
      (V : Ω → H →L[ℝ] ℝ) (hV : Continuous V)
      (hVE : ∀ f : H, ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, V ⟨y, hy⟩ f =
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hΩb hL hlower hupper
          a b hab.le f) y) :
      |V x g - 1| ≤ C * (b - a) ^ β := by
    obtain ⟨u, h, hWeak, hCont, hHeight, hTrace, hInit, hSec, hEval⟩ :=
      dirichlet_unit_mass_path_of_closed_evaluations hd hs hs₁ hab Ω hΩ hΩb
        L hL hlower hupper hOne E hE hEE
    let w (z : SpaceTime d) := if z.1 ≤ a then 1 else u z
    let A := a - 4 * δ
    have hA : A < a := sub_lt_self _ (mul_pos (by norm_num) hδ)
    have hTraceSections (t : ℝ) (ht : t ∈ Ioo a b) :
        (h t : Space d → ℝ) =ᵐ[μ] fun y => u (t, y) := by
      obtain ⟨hm, heq⟩ := hSec t (Ioo_subset_Ioc_self ht)
      exact heq ▸ hm.coeFn_toLp
    have hWeakW : IsWeakSolution s L (Ioo A b) Ω w 0 :=
      isWeakSolution_extend_constant_initial hd hs hs₁ hlower hupper hA hab Ω L hL u
        hWeak (Eventually.of_forall hHeight) hOne h hTrace hInit hTraceSections
    have hHeightW : ∀ᵐ z ∂volume.restrict (Ioo A b ×ˢ (univ : Set (Space d))), |w z| ≤ 1 := by
      apply Eventually.of_forall
      intro z
      by_cases hz : z.1 ≤ a
      · simp [w, hz]
      · simp only [w, ite_eq_right hz, abs_of_nonneg (hHeight z).1]
        exact (hHeight z).2
    have hTopPoint : (b, x.val) ∈ S := ⟨hTop, x.property⟩
    let W := Iic b ×ˢ Ω
    have hOpenTime : IsOpen {z : SpaceTime d | a < z.1} :=
      isOpen_lt continuous_const continuous_fst
    have hInTime : (b, x.val) ∈ {z : SpaceTime d | a < z.1} := hab
    have hNear : ∀ᶠ z : SpaceTime d in 𝓝[W] (b, x.val), a < z.1 :=
      (show ∀ᶠ z : SpaceTime d in 𝓝 (b, x.val), a < z.1 from
        hOpenTime.mem_nhds hInTime).filter_mono nhdsWithin_le_nhds
    have hEvent : S ∈ 𝓝[W] (b, x.val) := by
      filter_upwards [hNear, (eventually_mem_nhdsWithin :
        ∀ᶠ z in 𝓝[W] (b, x.val), z ∈ W)] with z hz hW
      exact ⟨⟨hz, hW.1⟩, hW.2⟩
    have hContW : ContinuousWithinAt w W (b, x.val) := by
      have hContU := (hCont (b, x.val) hTopPoint).mono_of_mem_nhdsWithin hEvent
      refine hContU.congr_of_eventuallyEq ?_ (ite_eq_right hab.not_ge)
      filter_upwards [hNear] with z hz
      exact ite_eq_right hz.not_ge
    have hOnePast (t : ℝ) (y : Space d) (ht : t ≤ a) : w (t, y) = 1 := ite_eq_left ht
    have hLocal := hPoint a b hab hSmall L hL w hWeakW hHeightW hOnePast hContW
    have hTopEq : u (b, x.val) = V x g := by
      let F (y : Ω) : ℝ := u (b, y.val)
      let J (y : Ω) : S := ⟨(b, y.val), ⟨hTop, y.property⟩⟩
      have hJ : Continuous J := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
      have hF : Continuous F :=
        ((continuousOn_iff_continuous_domRestrict.mp hCont).comp hJ)
      apply continuous_spatial_values_eq_of_ae hΩ hF
        (hV.clm_apply continuous_const) _ x
      filter_upwards [hEE b hTop g, hVE g] with y hy hy' hyΩ
      exact (hEval b hTop ⟨y, hyΩ⟩).trans ((hy hyΩ).trans (hy' hyΩ).symm)
    have hScale : B * ((b - a) / (4 * δ)) ^ β = C * (b - a) ^ β := by
      rw [Real.div_rpow (sub_nonneg.mpr hab.le) hδ₄.le]
      simp only [C, div_eq_mul_inv]
      ring
    have hLocal' : |w (b, x.val) - 1| ≤ B * ((b - a) / (4 * δ)) ^ β := hLocal
    rw [hScale] at hLocal'
    simpa only [w, ite_eq_right hab.not_ge, hTopEq] using hLocal'
  obtain ⟨F, hF, hFE⟩ := hEvaluations a b hab K hK
  obtain ⟨R, hR, hRE⟩ := hEvaluations a b hab (reverseKernel a b K) (IsEllipticKernel.reverse hK a
    b)
  obtain ⟨hRow, hCol⟩ := k.unit_evaluations_eq_section_masses hOne x x
  constructor
  · rw [← hRow]
    exact hBound K hK F hF hFE k.forward k.continuous_forward k.forward_ae
  · rw [← hCol]
    have hBackward (f : H) : ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, k.backward ⟨y, hy⟩ f =
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hΩb hKᵣ hlower hupper a b hab.le f) y :=
      k.backward_ae f
    exact hBound Kᵣ hKᵣ R hR hRE k.backward k.continuous_backward hBackward

/-- The start-zero column and the reflected row of the actual endpoint
family have their pointwise Dirac traces against continuous tests on the
ambient space. The structural upper estimate supplies spatial tightness. -/
theorem dirichlet_rough_transition_pointwise_initial_dirac
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hGlobalUpper :
      ∃ C : ℝ, 0 < C ∧
        ∀ {a b : ℝ}, 0 ≤ a → ∀ (hab : a < b), b < 1 →
          ∀ (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
            (L : Kernel d) (hL : IsEllipticKernel s lower upper L),
          let P := dirichlet_evolution_operator hd hs hs₁ D hD hDb hL hlower hupper a b hab.le
          let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ D hD hDb hL hlower hupper
            a b hab.le
          ∀ (k : ContinuousEndpointKernel D P Q) (x y : D),
            k.density (x, y) ≤ C * wholeSpaceHeatKernelProfile s (b - a) x.val y.val)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hEvaluations :
      has_dirichlet_evolution_evaluations hd hs hs₁ hlower hupper Ω hΩ hΩb) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hΩb hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hΩb hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    ∀ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
      (∀ (y : Ω) (ψ : Space d → ℝ), Continuous ψ →
        let u (t : ℝ) : Space d → ℝ :=
          if ht : t ∈ Ioo (0 : ℝ) 1 then (k ⟨(0, t), ⟨le_rfl, ht.1, ht.2.le⟩⟩).column y
          else 0
        Tendsto (fun t => ∫ x, u t x * ψ x) (𝓝[>] (0 : ℝ)) (𝓝 (ψ y.val))) ∧
      (∀ (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) (x : Ω) (ψ : Space d → ℝ), Continuous ψ →
        let u (t : ℝ) : Space d → ℝ :=
          if ht : t ∈ Ioo (0 : ℝ) b then
            (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩).row x
          else 0
        Tendsto (fun t => ∫ y, u t y * ψ y) (𝓝[>] (0 : ℝ)) (𝓝 (ψ x.val))) := by
  classical
  intro S P Q k
  obtain ⟨C, hC, hRough⟩ := hGlobalUpper
  have hMassClose := dirichlet_rough_transition_section_masses_close_exists
    hd hs hs₁ hlower hupper Ω hΩ hΩb K hK hEvaluations
  have hDirac (T : ℝ) (hT : 0 < T) (y : Space d) (u : ℝ → Space d → ℝ)
      (hMeas : ∀ t ∈ Ioo 0 T, AEStronglyMeasurable (u t) (volume.restrict Ω))
      (hUpper : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        0 ≤ u t x ∧ u t x ≤ C * wholeSpaceHeatKernelProfile s t x y)
      (hMass : ∀ t ∈ Ioo 0 T, (∫ x in Ω, u t x) ≤ 1)
      (hZero : ∀ t ∈ Ioo 0 T, ∀ x ∉ Ω, u t x = 0)
      (hClose : ∃ δ A β : ℝ, 0 < δ ∧ 0 < A ∧ 0 < β ∧
        ∀ t ∈ Ioo 0 T, t < δ → |(∫ x in Ω, u t x) - 1| ≤ A * t ^ β)
      (ψ : Space d → ℝ) (hψ : Continuous ψ) :
      Tendsto (fun t => ∫ x, u t x * ψ x) (𝓝[>] (0 : ℝ)) (𝓝 (ψ y)) := by
    obtain ⟨δ, A, β, hδ, _, hβ, hClose⟩ := hClose
    have hVanish : Tendsto (fun t : ℝ => A * t ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hA : Tendsto (fun _ : ℝ => A) (𝓝[>] (0 : ℝ)) (𝓝 A) := tendsto_const_nhds
      simpa only [mul_zero] using hA.mul (hId.rpow_const_nhds_zero hβ)
    have hLimit : Tendsto (fun t => ∫ x in Ω, u t x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Ioo_mem_nhdsGT hT, Ioo_mem_nhdsGT hδ,
        hVanish.eventually (eventually_lt_nhds hε)] with t ht htδ htSmall
      rw [Real.dist_eq]
      exact (hClose t ht htδ.2).trans_lt htSmall
    refine (tendsto_dirichlet_test_integral_of_mass_tendsto_one hd hs hT hC.le
      Ω hΩ.measurableSet hΩb y u hMeas hUpper hMass hLimit ψ hψ).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hZero t ht x hx, zero_mul]
  constructor
  · intro y ψ hψ u
    refine hDirac (1 / 2) (by norm_num) y.val u ?_ ?_ ?_ ?_ ?_ ψ hψ
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [show u t = _ from dite_eq_left ht']
      exact ((k ⟨(0, t), ⟨le_rfl, ht'.1, ht'.2.le⟩⟩).column_data y).1.aestronglyMeasurable
    · intro t ht x hx
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      let k₀ := k ⟨(0, t), ⟨le_rfl, ht'.1, ht'.2.le⟩⟩
      rw [show u t x = k₀.density (⟨x, hx⟩, y) from
        (congrFun (dite_eq_left ht') x).trans (kernelSectionZero_of_mem _ hx)]
      exact ⟨k₀.nonnegative _, by
        simpa only [sub_zero] using hRough le_rfl ht'.1 ht'.2 Ω hΩ hΩb K hK k₀ ⟨x, hx⟩ y⟩
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [show u t = _ from dite_eq_left ht']
      exact ((k ⟨(0, t), ⟨le_rfl, ht'.1, ht'.2.le⟩⟩).column_data y).2.1
    · intro t ht x hx
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [show u t = _ from dite_eq_left ht']
      exact dite_eq_right hx
    · obtain ⟨δ, A, β, hδ, hA, hβ, hEstimate⟩ := hMassClose y
      refine ⟨δ, A, β, hδ, hA, hβ, ?_⟩
      intro t ht htδ
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [show u t = _ from dite_eq_left ht']
      simpa only [sub_zero] using
        (hEstimate le_rfl ht'.1 ht'.2.le (by simpa only [sub_zero] using htδ) (k ⟨(0, t),
          ⟨le_rfl, ht'.1, ht'.2.le⟩⟩)).2
  · intro b hb x ψ hψ u
    refine hDirac b hb.1 x.val u ?_ ?_ ?_ ?_ ?_ ψ hψ
    · intro t ht
      rw [show u t = _ from dite_eq_left ht]
      let k₀ := k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩
      exact (k₀.row_data x).1.aestronglyMeasurable
    · intro t ht y hy
      let k₀ := k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩
      rw [show u t y = k₀.density (x, ⟨y, hy⟩) from
        (congrFun (dite_eq_left ht) y).trans (kernelSectionZero_of_mem _ hy)]
      refine ⟨k₀.nonnegative _, ?_⟩
      rw [wholeSpaceHeatKernelProfile_symm hs ht.1]
      simpa only [sub_sub_cancel] using hRough (sub_nonneg.mpr ht.2.le)
        (sub_lt_self b ht.1) hb.2 Ω hΩ hΩb K hK k₀ x ⟨y, hy⟩
    · intro t ht
      rw [show u t = _ from dite_eq_left ht]
      exact ((k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩).row_data x).2.1
    · intro t ht y hy
      rw [show u t = _ from dite_eq_left ht]
      exact dite_eq_right hy
    · obtain ⟨δ, A, β, hδ, hA, hβ, hEstimate⟩ := hMassClose x
      refine ⟨δ, A, β, hδ, hA, hβ, ?_⟩
      intro t ht htδ
      rw [show u t = _ from dite_eq_left ht]
      simpa only [sub_sub_cancel] using
        (hEstimate (sub_nonneg.mpr ht.2.le) (sub_lt_self b ht.1) hb.2.le
          (by simpa only [sub_sub_cancel] using htδ) (k ⟨(b - t, b),
            ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩)).1

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
