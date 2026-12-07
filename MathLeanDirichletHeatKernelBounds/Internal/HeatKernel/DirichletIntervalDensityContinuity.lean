/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDensity
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAdjointComposition
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletContinuousKernel

/-! Joint continuity of the canonical Dirichlet density on a fixed-start interval. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

open Classical in
/-- At any fixed initial time, the canonical endpoint densities are jointly continuous in the
terminal time and both interior spatial variables on every subsequent open interval. -/
theorem dirichlet_interval_density_continuous
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let S : Set (ℝ × ℝ) := {ab | ab.1 < ab.2}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
      ab.val.1 ab.val.2 ab.property.le
    let Q (ab : S) :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.le
    ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)) (a b : ℝ) (_hab : a < b),
      let p (t : ℝ) (x y : Space d) :=
        if ht : a < t then (k ⟨(a, t), ht⟩).ambientDensity x y else 0
      ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
        (Ioo a b ×ˢ (Ω ×ˢ Ω)) := by
  intro S P Q k a b hab p
  let I := Ioo a b
  let A := I ×ˢ Ω
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  obtain ⟨U, r, hU, hContinuous, _, _, _, hRows, _, _⟩ :=
    dirichlet_continuous_transition_density_on_interval_exists hd hab
      hs hs₁ hds hlower hupper Ω hΩ hBounded K hK
  have hDensity (t : ℝ) (ht : t ∈ I) (x y : Ω) :
      (k ⟨(a, t), ht.1⟩).density (x, y) = r ⟨(t, x.val), ⟨ht, x.property⟩⟩ y.val := by
    let ab : S := ⟨(a, t), ht.1⟩
    let ι (w : Ω) : A := ⟨(t, w.val), ⟨ht, w.property⟩⟩
    let r_t (w : Ω) := r (ι w)
    let U_t (g : H) (w : Ω) := U g (t, w)
    have hUCont (g : H) : Continuous (U_t g) := by
      have hf : ContinuousOn (fun w => U g (t, w)) Ω :=
        (hU g).2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hw => ⟨ht, hw⟩)
      exact continuousOn_iff_continuous_domRestrict.mp hf
    have hUSec (g : H) : ∀ᵐ w ∂μ, ∀ hw : w ∈ Ω, U_t g ⟨w, hw⟩ = (P ab g) w := by
      filter_upwards [(hU g).2.2.2.2 t ht] with w hw _
      exact hw
    have hr (w : Ω) : ContinuousOn (r_t w) Ω ∧ MemLp (r_t w) 2 μ ∧
        ∀ g : H, U_t g w = ∫ y, r_t w y * g y ∂μ :=
      ⟨continuousOn_iff_continuous_domRestrict.mpr
          (hContinuous.comp (continuous_const.prodMk continuous_id)),
        (hRows (ι w)).1, fun g => ((hRows (ι w)).2 g).2⟩
    exact (k ab).density_eq_of_representative hΩ r_t U_t hUCont hUSec hr x y
  apply continuousOn_iff_continuous_domRestrict.mpr
  let D := I ×ˢ (Ω ×ˢ Ω)
  let F (z : D) : A × Ω :=
    (⟨(z.val.1, z.val.2.1), ⟨z.property.1, z.property.2.1⟩⟩, ⟨z.val.2.2, z.property.2.2⟩)
  have hF : Continuous F := by
    have hv : Continuous (Subtype.val : D → ℝ × Space d × Space d) := continuous_subtypeVal
    exact ((hv.fst.prodMk hv.snd.fst).subtype_mk _).prodMk (hv.snd.snd.subtype_mk _)
  refine (hContinuous.comp hF).congr ?_
  intro z
  have ht : z.val.1 ∈ I := z.property.1
  have hx : z.val.2.1 ∈ Ω := z.property.2.1
  have hy : z.val.2.2 ∈ Ω := z.property.2.2
  change r (F z).1 (F z).2.val = p z.val.1 z.val.2.1 z.val.2.2
  calc
    r (F z).1 (F z).2.val = (k ⟨(a, z.val.1), ht.1⟩).density (⟨_, hx⟩, ⟨_, hy⟩) :=
      (hDensity z.val.1 ht ⟨_, hx⟩ ⟨_, hy⟩).symm
    _ = (k ⟨(a, z.val.1), ht.1⟩).ambientDensity z.val.2.1 z.val.2.2 :=
      ((k ⟨(a, z.val.1), ht.1⟩).ambientDensity_of_mem hx hy).symm
    _ = p z.val.1 z.val.2.1 z.val.2.2 := by simp only [p, dite_eq_left ht.1]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
