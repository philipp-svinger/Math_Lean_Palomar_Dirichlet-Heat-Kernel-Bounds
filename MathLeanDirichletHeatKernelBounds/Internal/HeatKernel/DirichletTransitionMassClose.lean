/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAdjointComposition
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletClosedEvolutionFamily
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletFittedKernelCharts
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletUnitMassEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.InitialConstantPointwise
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.InitialConstantWeakExtension

/-! Short-time convergence of both actual endpoint kernel masses. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped Topology

/-- Both actual endpoint sections approach unit mass at a fixed interior
pole. The radius and modulus are uniform over sufficiently short
transition intervals. -/
theorem dirichlet_transition_section_masses_close_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    ∀ x : Ω, ∃ δ C β : ℝ, 0 < δ ∧ 0 < C ∧ 0 < β ∧
      ∀ {a b : ℝ}, 0 ≤ a → ∀ (hab : a < b), b ≤ 1 → b - a < δ →
        let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hΩb hK hlower hupper a b hab.le
        let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hΩb
          hK hlower hupper a b hab.le
        ∀ k : ContinuousEndpointKernel Ω P Q,
          |(∫ z in Ω, k.row x z) - 1| ≤ C * (b - a) ^ β ∧
            |(∫ z in Ω, k.column x z) - 1| ≤ C * (b - a) ^ β := by
  intro x
  obtain ⟨δ, B, γ, hδ, hB, hγ, _, hPoint⟩ :=
    homogeneous_initial_constant_pointwise_exists hd hs hs₁ lower upper hlower hupper
      Ω hΩ.1 hΩb x.val x.property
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
  have hFit := dirichlet_fitted_kernel_charts_exists hs hσ (hlower.le.trans hupper)
    ha hb Ω Ω' hΩ' hSub K hKH
  have hForward := dirichlet_closed_evolution_evaluations_exist hd hab hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω hΩ hΩb K hK (fun z hz => by
      obtain ⟨t, R, hR, W, hR₁, hTime, hH, _, hW, hZ, hChart⟩ := hFit z hz
      exact ⟨t, R, hR, W, hR₁, hTime, hH, hW, hZ, hChart⟩)
  let Kᵣ := reverseKernel a b K
  have hKᵣ : IsEllipticKernel s lower upper Kᵣ := IsEllipticKernel.reverse hK a b
  have hReverse := dirichlet_closed_evolution_evaluations_exist hd hab hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω hΩ hΩb Kᵣ hKᵣ (fun z hz => by
      obtain ⟨t, R, hR, W, hR₁, hTime, _, hH, hW, hZ, hChart⟩ := hFit z hz
      exact ⟨t, R, hR, W, hR₁, hTime, hH, hW, hZ, hChart⟩)
  have hBound
      (L : Kernel d) (hL : IsEllipticKernel s lower upper L)
      (E : S → H →L[ℝ] ℝ) (hE : Continuous E)
      (hEE : ∀ (t : ℝ) (ht : t ∈ Ioc a b) (f : H), ∀ᵐ y ∂μ,
        ∀ hy : y ∈ Ω, E ⟨(t, y), ⟨ht, hy⟩⟩ f =
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hΩb hL hlower hupper
            a t ht.1.le f) y)
      (V : Ω → H →L[ℝ] ℝ) (hV : Continuous V)
      (hVE : ∀ f : H, ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, V ⟨y, hy⟩ f =
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hΩb hL hlower hupper
          a b hab.le f) y) :
      |V x g - 1| ≤ C * (b - a) ^ β := by
    obtain ⟨u, h, hWeak, hCont, hHeight, hTrace, hInit, hSec, hEval⟩ :=
      dirichlet_unit_mass_path_of_closed_evaluations hd hs hs₁ hab Ω hΩ.1 hΩb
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
      apply continuous_spatial_values_eq_of_ae hΩ.1 hF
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
  obtain ⟨F, hF, hFE⟩ := hForward
  obtain ⟨R, hR, hRE⟩ := hReverse
  obtain ⟨hRow, hCol⟩ := k.unit_evaluations_eq_section_masses hOne x x
  constructor
  · rw [← hRow]
    exact hBound K hK F hF hFE k.forward k.continuous_forward k.forward_ae
  · rw [← hCol]
    exact hBound Kᵣ hKᵣ R hR hRE k.backward k.continuous_backward k.backward_ae

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
