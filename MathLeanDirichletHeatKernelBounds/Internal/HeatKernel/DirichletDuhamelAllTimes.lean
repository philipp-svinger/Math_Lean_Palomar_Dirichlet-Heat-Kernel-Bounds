/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletDuhamelFubini
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMixedUniqueness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! The inhomogeneous representation on one time interval with all end times. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational

/-- The continuous pivot traces of two spacetime-a.e. equal representatives
agree at every time on the closed interval, including its endpoints. -/
private theorem trace_eq_of_spacetime_eq {d : ℕ} {Ω : Set (Space d)} {a b : ℝ} (hab : a < b)
    {u v : SpaceTime d → ℝ} {h k : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    (hc : ContinuousOn h (Icc a b)) (kc : ContinuousOn k (Icc a b))
    (hu : ∀ t ∈ Icc a b, ∃ m : MemLp (fun x => u (t, x)) 2 (volume.restrict Ω),
      m.toLp (fun x => u (t, x)) = h t)
    (hv : ∀ t ∈ Icc a b, ∃ m : MemLp (fun x => v (t, x)) 2 (volume.restrict Ω),
      m.toLp (fun x => v (t, x)) = k t)
    (he : u =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] v) : EqOn h k (Icc a b) := by
  have hprod : u =ᵐ[(volume.restrict (Ioo a b)).prod (volume.restrict Ω)] v := by
    rw [← spacetime_restrict_eq_prod]
    exact he.filter_mono (ae_mono (Measure.restrict_mono_set _
      (prod_mono Subset.rfl (subset_univ Ω))))
  apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne _ hc kc
  apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t,x)) =ᵐ[volume.restrict Ω] fun x => v (t,x) :=
    Measure.ae_ae_of_ae_prod hprod
  filter_upwards [hslices, ae_restrict_mem measurableSet_Ioo] with t ht hI
  obtain ⟨m, hm⟩ := hu t (Ioo_subset_Icc_self hI)
  obtain ⟨n, hn⟩ := hv t (Ioo_subset_Icc_self hI)
  rw [← hm, ← hn]
  exact Lp.ext (m.coeFn_toLp.trans (ht.trans n.coeFn_toLp.symm))

/-- For the same weak solution on the unit slab, the Duhamel representation
holds at every positive time up to one, almost everywhere in space. -/
theorem dirichlet_spacetime_forcing_duhamel_all_times
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (f : SpaceTime d → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ω)))
    (u₀ : Lp ℝ 2 (volume.restrict Ω))
    (k : (ab : {ab : ℝ × ℝ // ab.1 < ab.2}) → ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.le)
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.le)) :
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict Ω)),
      IsWeakSolution s K (Ioo 0 1) Ω u f ∧ (∀ r x, x ∉ Ω → u (r,x) = 0) ∧
      ContinuousOn h (Icc 0 1) ∧ h 0 = u₀ ∧
      (∀ r ∈ Icc 0 1, ∃ m : MemLp (fun x => u (r,x)) 2 (volume.restrict Ω),
        m.toLp (fun x => u (r,x)) = h r) ∧
      ∀ t (ht : t ∈ Ioc (0:ℝ) 1), ∀ᵐ x ∂volume.restrict Ω, u (t,x) =
        (∫ y in Ω, (k ⟨(0,t),ht.1⟩).ambientDensity x y * u₀ y) +
        ∫ r in Ioo 0 t, ∫ y in Ω,
          (if hr : r < t then (k ⟨(r,t),hr⟩).ambientDensity x y else 0) * f (r,y) := by
  obtain ⟨_, _, _, u, h, hu, hz, hc, hi, hsec, _⟩ := dirichlet_spacetime_forcing_duhamel_ae
    hd hs hs₁ hds hlower hupper Ω hΩ hBounded hK zero_lt_one f hf u₀ k
  refine ⟨u, h, hu, hz, hc, hi, hsec, ?_⟩
  intro t ht
  have hsub : Ioo (0:ℝ) t ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ht.2
  have hclosed : Icc (0:ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hWeak := IsWeakSolution.restrict_time s K (Ioo 0 1) (Ioo 0 t) Ω u f hu isOpen_Ioo hsub
  have hf' := hf.mono_measure (Measure.restrict_mono_set _ (prod_mono hsub (Subset.rfl : Ω ⊆ Ω)))
  obtain ⟨_, _, _, v, g, hv, hvz, hgc, hgi, hgsec, hformula⟩ :=
    dirichlet_spacetime_forcing_duhamel_ae hd hs hs₁ hds hlower hupper Ω hΩ hBounded hK
      ht.1 f hf' u₀ k
  have hIni := energyRepresentative_hasInitialTrace Ω zero_lt_one u h hc hsec u₀ (Lp.memLp u₀)
    ((Lp.toLp_coeFn u₀ (Lp.memLp u₀)).trans hi.symm)
  have gIni := energyRepresentative_hasInitialTrace Ω ht.1 v g hgc hgsec u₀ (Lp.memLp u₀)
    ((Lp.toLp_coeFn u₀ (Lp.memLp u₀)).trans hgi.symm)
  have hExterior (v : SpaceTime d → ℝ) (hzero : ∀ r x, x ∉ Ω → v (r,x) = 0) :
      v =ᵐ[volume.restrict (Ioo 0 t ×ˢ Ωᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet.compl)] with z hz
    exact hzero z.1 z.2 hz.2
  have he := public_commonSource_dirichlet_unique hd hs hs₁ ht.1 hK hlower hupper
    (Lp.memLp u₀) hWeak (hExterior u hz) hIni hv (hExterior v hvz) gIni
  have htI : t ∈ Icc (0:ℝ) t := ⟨ht.1.le, le_rfl⟩
  have hpaths := trace_eq_of_spacetime_eq ht.1 (hc.mono hclosed) hgc
    (fun r hr => hsec r (hclosed hr)) hgsec he.symm htI
  obtain ⟨m, hm⟩ := hsec t (hclosed htI)
  obtain ⟨n, hn⟩ := hgsec t htI
  have hslices : (fun x => u (t,x)) =ᵐ[volume.restrict Ω] (fun x => v (t,x)) := by
    have hE := hm.trans (hpaths.trans hn.symm)
    have hCoe : (m.toLp _ : Space d → ℝ) = (n.toLp _ : Space d → ℝ) :=
      congrArg (fun z : Lp ℝ 2 (volume.restrict Ω) => (z : Space d → ℝ)) hE
    exact m.coeFn_toLp.symm.trans (hCoe ▸ n.coeFn_toLp)
  filter_upwards [hslices, hformula] with x hx hformula_x
  exact hx.trans (by simpa only [dite_eq_left ht.1] using hformula_x)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
