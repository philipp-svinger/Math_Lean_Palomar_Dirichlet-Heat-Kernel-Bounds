/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReflectedBoundaryLower
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletInteriorLower
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEndpointPublicKernel

/-! The lower heat-kernel estimate with both boundary distance factors. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set

/-- The canonical transition family satisfies the full lower heat-kernel
profile. The donor in the forward comparison uses the one-boundary lower
estimate for the same kernel in its reflected orientation. -/
theorem dirichlet_transition_boundary_lower_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hBounded : Bornology.IsBounded Ω) (hΩ' : IsOpen Ω') (hCompact : closure Ω ⊆ Ω') :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (x y : Ω),
          c * heatKernelProfile s Ω (b - a) x.val y.val ≤
            (k ⟨(a, b), ⟨ha, hab, hb.le⟩⟩).density (x, y) := by
  obtain ⟨η, C, hη, hη₁, hηtime, hC, hCompare⟩ := uniform_boundary_donor_comparison_exists
    hd hs hs₁ hds hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hCompact
  obtain ⟨cI, hcI, hInterior⟩ := dirichlet_transition_interior_lower_exists
    hd hs hs₁ hds hα hαs hσ hσs hlower hupper (div_pos hη (by norm_num : (0 : ℝ) < 4))
  let γ : ℝ := 1 / (2 * (7 : ℝ) ^ ((d : ℝ) + 2 * s))
  have hγ : 0 < γ := by
    dsimp only [γ]
    positivity
  let cOne := min cI (C * (cI * γ))
  have hcOne : 0 < cOne := lt_min hcI (mul_pos hC (mul_pos hcI hγ))
  let c := min cOne (C * (cOne * γ))
  have hc : 0 < c := lt_min hcOne (mul_pos hC (mul_pos hcOne hγ))
  refine ⟨c, hc, ?_⟩
  intro K hK hKH S P Q k hComp
  have hSub : Ω ⊆ Ω' := subset_closure.trans hCompact
  have hInterior' := hInterior Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp
  obtain ⟨hForward, hReversed⟩ := dirichlet_boundary_column_windows_exist
    hd hs hs₁ hds hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k hComp
  have hRight (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω)
      (hx : (η / 4) * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω x.val) :
      cOne * heatKernelBoundaryFactor s Ω (b - a) y.val *
        wholeSpaceHeatKernelProfile s (b - a) x.val y.val ≤
          (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
    have hb0 : 0 < b := ha.trans_lt hab
    obtain ⟨u, hValue, hu⟩ := hReversed b hb0 hb x
    have hInside (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) b) (z : Ω)
        (hz : (η / 4) * t ^ (1 / (2 * s)) ≤
          min (boundaryDistance Ω z.val) (boundaryDistance Ω x.val)) :
        cI * wholeSpaceHeatKernelProfile s t z.val x.val ≤ u (t, z.val) := by
      have hTime : b - (b - t) = t := by ring
      have hDepth : (η / 4) * (b - (b - t)) ^ (1 / (2 * s)) ≤
          min (boundaryDistance Ω x.val) (boundaryDistance Ω z.val) := by
        rw [hTime, min_comm]
        exact hz
      have hIn := hInterior' (b - t) b (sub_nonneg.mpr ht.2)
        (sub_lt_self b ht.1) hb x z hDepth
      change cI * wholeSpaceHeatKernelProfile s (b - (b - t)) x.val z.val ≤ _ at hIn
      rw [hTime, wholeSpaceHeatKernelProfile_symm hs ht.1 x.val z.val] at hIn
      exact hIn.trans_eq (hValue t ht z).symm
    let t := b - a
    have ht : t ∈ Ioc (0 : ℝ) b := ⟨sub_pos.mpr hab, sub_le_self _ ha⟩
    have hBound := reflected_kernel_boundary_lower_of_interior hs hη hη₁ hηtime hC hcI hb0 hb
      hCompare hK hKH x u hu hInside t ht y hx
    change cOne * heatKernelBoundaryFactor s Ω t y.val *
      wholeSpaceHeatKernelProfile s t y.val x.val ≤ _ at hBound
    rw [wholeSpaceHeatKernelProfile_symm hs ht.1 y.val x.val] at hBound
    let ab : S := ⟨(a, b), ⟨ha, hab, hb⟩⟩
    let revAb : S := ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2, sub_lt_self b ht.1, hb⟩⟩
    have hEq : revAb = ab := by
      apply Subtype.ext
      apply Prod.ext
      · dsimp only [revAb, ab, t]
        ring
      · rfl
    have hValue' : u (t, y.val) = (k revAb).density (x, y) := hValue t ht y
    rw [hEq] at hValue'
    exact hBound.trans_eq hValue'
  intro a b ha hab hb x y
  let ℓ := b - a
  let L := ℓ ^ (1 / (2 * s))
  let r := η * L
  let a' := b - r ^ (2 * s)
  let Fx := heatKernelBoundaryFactor s Ω ℓ x.val
  let Fy := heatKernelBoundaryFactor s Ω ℓ y.val
  let Ψ := wholeSpaceHeatKernelProfile s ℓ x.val y.val
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hℓ₁ : ℓ ≤ 1 := (sub_le_self _ ha).trans hb.le
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hPsi : 0 < Ψ := wholeSpaceHeatKernelProfile_pos hs hℓ _ _
  have hFx : 0 ≤ Fx := heatKernelBoundaryFactor_nonneg s Ω ℓ hℓ _
  have hFy : 0 < Fy := heatKernelBoundaryFactor_pos hℓ
    (boundaryDistance_pos hΩ.1 (boundedDomain_compl_nonempty hd hBounded) y.property)
  rw [heatKernelProfile_eq_factors]
  change c * (Fx * Fy * Ψ) ≤ _
  by_cases hx : (η / 4) * L ≤ boundaryDistance Ω x.val
  · refine le_trans ?_ (hRight a b ha hab hb.le x y hx)
    have hFx₁ : Fx ≤ 1 := heatKernelBoundaryFactor_le_one hs hℓ Ω x.val
    have hCoeff : c * Fx ≤ cOne :=
      (mul_le_mul_of_nonneg_left hFx₁ hc.le).trans_eq (mul_one c) |>.trans (min_le_left _ _)
    calc
      _ = c * Fx * Fy * Ψ := by ring
      _ ≤ cOne * Fy * Ψ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hFy.le) hPsi.le
  · have hxNear : boundaryDistance Ω x.val ≤ r / 4 := by
      calc
        boundaryDistance Ω x.val ≤ (η / 4) * L := (lt_of_not_ge hx).le
        _ = r / 4 := by dsimp only [r]; ring
    have hTime := boundary_donor_duration_le_half hs hη hηtime hℓ
    have haa' : a < a' := by
      change r ^ (2 * s) ≤ (b - a) / 2 at hTime
      dsimp only [a']
      linarith only [hTime, hab]
    have ha'b : a' < b := sub_lt_self _ (Real.rpow_pos_of_pos (mul_pos hη hL) _)
    obtain ⟨u, hValue, hu⟩ := hForward a b ha hab hb.le y
    obtain ⟨hWeak, hUcont, hUnonneg, H, hH, hRep⟩ := hu a' ⟨haa', ha'b⟩
    have hWindow : Icc a' b ⊆ Ioo (0 : ℝ) 1 :=
      fun _ ht => ⟨(ha.trans_lt haa').trans_le ht.1, ht.2.trans_lt hb⟩
    have hHolder : IsHolderKernelOn s σ upper (Icc a' b ×ˢ Ω') K := by
      intro t v w hv hw hvw
      exact hKH t v w ⟨hWindow hv.1, hv.2⟩ ⟨hWindow hw.1, hw.2⟩ hvw
    let A := (cOne * γ) * Fy * Ψ
    have hA : 0 < A := mul_pos (mul_pos (mul_pos hcOne hγ) hFy) hPsi
    have hDonor (t : ℝ) (ht : t ∈ Ioo a' b) (w : Space d) (hw : w ∈ Ω)
        (hDepth : 3 * r / 2 ≤ boundaryDistance Ω w) (hDist : dist w x.val ≤ 6 * r) :
        A ≤ u (t, w) := by
      have htShift : t - a ∈ Ioo (ℓ - r ^ (2 * s)) ℓ := by
        have htLeft : b - r ^ (2 * s) < t := ht.1
        exact ⟨by dsimp only [ℓ]; linarith only [htLeft], sub_lt_sub_right ht.2 _⟩
      have htComp := boundary_donor_elapsed_mem_Icc hs hη hηtime hℓ htShift
      have hat : a < t := haa'.trans ht.1
      have hDepth' := boundary_donor_depth_ge_at_elapsed hs hη (sub_pos.mpr hat) htComp.2 hDepth
      have hRight' := hRight a t ha hat (ht.2.trans hb).le ⟨w, hw⟩ y hDepth'
      have hShorter : Fy ≤ heatKernelBoundaryFactor s Ω (t - a) y.val :=
        heatKernelBoundaryFactor_elapsed_antitone hs (sub_pos.mpr hat) htComp.2 Ω y.val
      have hDist' : dist x.val w ≤ 6 * L := by
        rw [dist_comm]
        exact hDist.trans (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hL.le hη₁) (by norm_num))
      have hProfile := wholeSpace_heat_kernel_profile_boundary_donor_lower hs
        (show (0 : ℝ) ≤ 6 by norm_num) hℓ htComp.1 htComp.2 (y := y.val) hDist'
      have hProfile' : γ * Ψ ≤ wholeSpaceHeatKernelProfile s (t - a) w y.val := by
        simpa only [γ, Ψ, show (6 : ℝ) + 1 = 7 by norm_num] using hProfile
      refine le_trans ?_ (hRight'.trans_eq (hValue t ⟨hat, ht.2.le⟩ ⟨w, hw⟩).symm)
      calc
        A = cOne * (Fy * (γ * Ψ)) := by dsimp only [A]; ring
        _ ≤ cOne * (heatKernelBoundaryFactor s Ω (t - a) y.val *
            wholeSpaceHeatKernelProfile s (t - a) w y.val) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hShorter hProfile' (mul_nonneg hγ.le hPsi.le)
              (heatKernelBoundaryFactor_nonneg s Ω (t - a) (sub_pos.mpr hat) y.val)) hcOne.le
        _ = _ := by ring
    have hHopf := hCompare ℓ b hℓ hℓ₁ K x u A hA (Or.inl ⟨hK, hHolder⟩)
      hxNear hWeak hUcont hUnonneg hDonor H hH hRep
    have hBound := hHopf.trans_eq (hValue b ⟨hab, le_rfl⟩ x)
    refine le_trans ?_ hBound
    have hFxDepth := heatKernelBoundaryFactor_le_depth_ratio hs hℓ Ω x.val
    have hCoeff : c * Fx ≤ (C * (cOne * γ)) * (boundaryDistance Ω x.val / L) ^ s :=
      mul_le_mul (min_le_right _ _) hFxDepth hFx (mul_nonneg hC.le (mul_nonneg hcOne.le hγ.le))
    calc
      _ = c * Fx * Fy * Ψ := by ring
      _ ≤ (C * (cOne * γ)) * (boundaryDistance Ω x.val / L) ^ s * Fy * Ψ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hFy.le) hPsi.le
      _ = C * A * (boundaryDistance Ω x.val / L) ^ s := by dsimp only [A]; ring

/-- The full lower bound for the literal profile holds for the jointly
continuous kernel representing the original Dirichlet evolution. -/
theorem dirichlet_public_kernel_boundary_lower_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hBounded : Bornology.IsBounded Ω) (hΩ' : IsOpen Ω') (hCompact : closure Ω ⊆ Ω') :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Kernel d) (_hK : IsEllipticKernel s lower upper K),
        IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
        ∃ p : ℝ → Space d → Space d → ℝ,
          IsDirichletHeatKernel s K Ω p ∧
          ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
            (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)) ∧
          ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
            c * heatKernelProfile s Ω t x y ≤ p t x y := by
  obtain ⟨c, hc, hLower⟩ := dirichlet_transition_boundary_lower_exists
    hd hs hs₁ hds hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hCompact
  refine ⟨c, hc, ?_⟩
  intro K hK hKH
  have hSub : Ω ⊆ Ω' := subset_closure.trans hCompact
  obtain ⟨k, hCK⟩ := dirichlet_transition_kernels_exist hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  obtain ⟨p, hp, hCont, hEq, _, _⟩ := dirichlet_endpoint_family_has_public_kernel hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k
  refine ⟨p, hp, hCont, ?_⟩
  intro t ht x hx y hy
  have h := hLower K hK hKH k
    (fun a m b ha ham hmb hb x' y' => (hCK a m b ha ham hmb hb x' y').2)
    0 t le_rfl ht.1 ht.2 ⟨x, hx⟩ ⟨y, hy⟩
  have h' := h.trans_eq (hEq t ht ⟨x, hx⟩ ⟨y, hy⟩).symm
  simpa only [sub_zero] using h'

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
