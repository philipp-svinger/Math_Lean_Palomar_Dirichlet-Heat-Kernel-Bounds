/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorSharpBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicMovingPatchClosedExpansion
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CompactPatchStationaryBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! Uniform physical expansions using a single fixed auxiliary barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- One canonical exterior problem supplies the barrier for every
boundary-centered cylinder on the compact patch. The expansion on the
actual physical cylinder uses the exact source power and extends to its
original terminal face locally. -/
theorem parabolic_compact_patch_fixed_barrier_expansion_exists
    {d : ℕ} {s α lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (hε : 0 < ε) (hεs : ε < s)
    (Ω D E : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hE : IsCompact E)
    (hEF : E ⊆ frontier Ω) (hEB : E ⊆ ball (0 : Space d) (1 / 4))
    (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (a₀ δ b C : ℝ), 0 < a₀ ∧ a₀ ≤ 1 / 4 ∧
      0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < b ∧ 0 < C ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∃ ψ : Space d → ℝ, MemHs s ψ ∧ Continuous ψ ∧
        (∀ x ∉ D, ψ x = g x) ∧ (∀ x ∈ ball (0 : Space d) 3 \ D, ψ x = 0) ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 ψ (Hs.toL2 s (p : Hs d s)) = 0) ∧
        (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
          (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
          v =ᵐ[volume] ψ) ∧
        (∀ x y, |ψ x - ψ y| ≤ C * ‖x - y‖ ^ s) ∧
        (∀ x ∈ D, b * boundaryDistance D x ^ s ≤ ψ x ∧ ψ x ≤ C * boundaryDistance D x ^ s) ∧
        ∀ c ∈ E, ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (t₀ : ℝ) (u f : SpaceTime d → ℝ),
          let I := backwardInterval s t₀ a
          let B := ball c a
          let S := Ioc (t₀ - (a * δ) ^ (2 * s)) t₀ ×ˢ ball c (a * δ)
          IsWeakSolution s (fun _ => K) I (Ω ∩ B) u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          let μu : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
          let μf : Measure (SpaceTime d) := volume.restrict (I ×ˢ (Ω ∩ B))
          let N := (eLpNorm u ∞ μu).toReal + a ^ (2 * s) * (eLpNorm f ∞ μf).toReal
          eLpNorm u ∞ μu < ∞ → eLpNorm f ∞ μf < ∞ →
          ∃ (U : SpaceTime d → ℝ) (q : ℝ), u =ᵐ[μu] U ∧
            IsWeakSolution s (fun _ => K) I (Ω ∩ B) U f ∧ ContinuousOn U S ∧
            (∀ z ∈ S, z.2 ∉ Ω → U z = 0) ∧ |q| ≤ C * N / a ^ s ∧
            ∀ z ∈ centeredCylinder s univ t₀ c a ∪ S,
              |U z - q * ψ z.2| ≤ C * N *
                ((‖z.2 - c‖ / a) ^ (s + ε) +
                  (|z.1 - t₀| / a ^ (2 * s)) ^ ((s + ε) / (2 * s))) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hDsmall := hOut.trans inter_subset_right
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hDsmall
  obtain ⟨g, b, H, hb, hH, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, hBarrier⟩ :=
    separated_exterior_harmonic_sharp_bounds_exists
      hs hs₁ hds hlower hupper hα hαs D hD hDsmall
  obtain ⟨a₀, m, v, ha₀, ha₀₄, hm, hv, hProfile⟩ :=
    compact_patch_barrier_profile_exists hd hs hb hH hΩ hα h₀ hE hEF hEB hIn
      (hOut.trans inter_subset_left)
  obtain ⟨δ, C₀, hδ, hδ₂, hC₀, hUnit⟩ :=
    parabolic_scaled_patch_boundary_expansion_unit_exists
      hd hs hs₁ hds hlower hupper hα hε hεs hH hm hv (ha₀₄.trans (by norm_num)) hΩ hE hEF
  let C := H + C₀
  have hHC : H ≤ C := le_add_of_nonneg_right hC₀.le
  have hC₀C : C₀ ≤ C := le_add_of_nonneg_left hH.le
  refine ⟨g, a₀, δ, b, C, ha₀, ha₀₄, hδ, hδ₂, hb, add_pos hH hC₀,
    hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro K hK hTrans
  obtain ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHold, hDepth⟩ :=
    hBarrier K hK hTrans
  refine ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, hUnique, ?_, ?_, ?_⟩
  · exact fun x y => (hHold x y).trans
      (mul_le_mul_of_nonneg_right hHC (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx
    obtain ⟨hl, hu⟩ := hDepth x hx
    exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right hHC
      (Real.rpow_nonneg (boundaryDistance_nonneg D x) _))⟩
  intro c hc a ha haCap t₀ u f I B S hu huZero μu μf N huFin hfFin
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have huN : (eLpNorm u ∞ μu).toReal ≤ N := le_add_of_nonneg_right (by positivity)
  have haS : 0 < a ^ s := Real.rpow_pos_of_pos ha s
  by_cases hN₀ : N = 0
  · have hEq : u =ᵐ[μu] 0 := by
      filter_upwards [Interior.ae_abs_le_eLpNorm_top_toReal μu u huFin] with z hz
      exact abs_eq_zero.mp (le_antisymm (hz.trans (huN.trans_eq hN₀)) (abs_nonneg _))
    refine ⟨0, 0, hEq, IsWeakSolution.congr_ae s (fun _ => K) I (Ω ∩ B) u 0 f f hu hEq
      EventuallyEq.rfl, continuousOn_const, fun _ _ _ => rfl, ?_, ?_⟩
    · simp [hN₀]
    · intro z _
      simp [hN₀]
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := spatialAffine c a ha O
  let P := spacetimeAffine t₀ c a s ha O
  let J := Ioo (-1 : ℝ) 0
  let D₁ := {x : Space d | c + a • x ∈ Ω}
  let K₁ (x y : Space d) := ENNReal.ofReal (a ^ ((d : ℝ) + 2 * s)) * K (A x) (A y)
  let φ (x : Space d) := ψ (A x) / a ^ s
  let w (z : SpaceTime d) := u (P z)
  let F (z : SpaceTime d) := a ^ (2 * s) * f (P z)
  let v (z : SpaceTime d) := N⁻¹ * w z
  let h (z : SpaceTime d) := N⁻¹ * F z
  obtain ⟨hK₁, hTrans₁⟩ := stationary_affine_kernel_data K hK hTrans c a ha O
  obtain ⟨hWeak₁, hZero₁, hwFin, hFFin, hwBound, hFBound⟩ :=
    parabolic_boundary_expansion_affine_data hd hs Ω K t₀ c a ha O u f hu huZero huFin hfFin
  have hBoundV : ∀ᵐ z ∂volume.restrict (J ×ˢ (univ : Set (Space d))), |v z| ≤ 1 := by
    filter_upwards [Interior.ae_abs_le_eLpNorm_top_toReal _ w hwFin] with z hz
    change |N⁻¹ * w z| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN)]
    exact (mul_le_mul_of_nonneg_left (hz.trans (hwBound.trans huN))
      (inv_nonneg.mpr hN)).trans_eq (inv_mul_cancel₀ hN₀)
  have hBoundH : ∀ᵐ z ∂volume.restrict (J ×ˢ (D₁ ∩ ball 0 1)), |h z| ≤ 1 := by
    filter_upwards [Interior.ae_abs_le_eLpNorm_top_toReal _ F hFFin] with z hz
    change |N⁻¹ * F z| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN)]
    exact (mul_le_mul_of_nonneg_left (hz.trans
      (hFBound.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)))
      (inv_nonneg.mpr hN)).trans_eq (inv_mul_cancel₀ hN₀)
  have hvWeak : IsWeakSolution s (fun _ => K₁) J (D₁ ∩ ball 0 1) v h :=
    Variational.publicWeakSolution_const_mul_sources hWeak₁ N⁻¹
  have hvZero : v =ᵐ[volume.restrict (J ×ˢ (ball 0 1 \ D₁))] 0 := by
    filter_upwards [hZero₁] with z hz
    change N⁻¹ * w z = 0
    rw [show w z = 0 from hz, mul_zero]
  have hφC : Continuous φ := (hCont.comp A.continuous).div_const _
  have hφWeak : IsWeakSolution s (fun _ => K₁) J (D₁ ∩ ball 0 1) (fun z => φ z.2) 0 :=
    stationary_barrier_unit_cap_rescale hd hs hs₁ hlower hupper hΩ.1 hD.1 hDb hIn
      K hK ψ hHs hForm t₀ c (hEB hc) a ha (haCap.trans ha₀₄)
  obtain ⟨hφH, _, hφZero, hφLp, hGeom⟩ :=
    hProfile ψ hCont hZero hHold (fun x hx => (hDepth x hx).1) c hc a ha haCap
  obtain ⟨V, q, hVEq, _, hVCont, hVZero, hq, hRem⟩ :=
    hUnit c hc a ha haCap K₁ hK₁ hTrans₁ v h φ hvWeak hvZero hBoundV hBoundH
      hφC hφH hφLp hφWeak (fun x hx => hφZero x hx.1 hx.2) hGeom
  let U (z : SpaceTime d) := N * V (P.symm z)
  let S₁ := Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ
  have hFull : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = J ×ˢ univ := by
    change (timeAffine t₀ a s ha ⁻¹' I) ×ˢ (A ⁻¹' univ) = _
    rw [timeAffine_preimage_backwardInterval, preimage_univ]
  have hUEq : u =ᵐ[μu] U := by
    have hEq : v =ᵐ[volume.restrict (P ⁻¹' (I ×ˢ univ))] V := by rwa [hFull]
    filter_upwards [spacetimeAffine_ae_push t₀ c a s ha O (I ×ˢ univ) hEq] with z hz
    change N⁻¹ * u (P (P.symm z)) = V (P.symm z) at hz
    change u z = N * V (P.symm z)
    rw [← hz, P.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hN₀, one_mul]
  have hSS : P '' S₁ = S := spacetimeAffine_image_closed_top_cap t₀ c a ha O δ hδ.le
  have hFit : MapsTo P.symm S S₁ := by
    intro z hz
    rw [← hSS] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    simpa only [P.symm_apply_apply] using hz'
  have hSnd (z : SpaceTime d) : A (P.symm z).2 = z.2 :=
    congrArg Prod.snd (P.apply_symm_apply z)
  have hUCont : ContinuousOn U S :=
    continuousOn_const.mul (hVCont.comp P.symm.continuous.continuousOn hFit)
  have hUZero (z : SpaceTime d) (hz : z ∈ S) (hNot : z.2 ∉ Ω) : U z = 0 := by
    have hNot' : (P.symm z).2 ∉ D₁ := by
      change A (P.symm z).2 ∉ Ω
      rwa [hSnd]
    change N * V (P.symm z) = 0
    rw [hVZero _ (hFit hz) hNot', mul_zero]
  refine ⟨U, (N * q) / a ^ s, hUEq, IsWeakSolution.congr_ae s (fun _ => K) I (Ω ∩ B)
    u U f f hu hUEq EventuallyEq.rfl, hUCont, hUZero, ?_, ?_⟩
  · rw [abs_div, abs_of_pos haS, abs_mul, abs_of_nonneg hN, mul_comm C N]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hq.trans hC₀C) hN) haS.le
  intro z hz
  let z₁ := P.symm z
  have hz₁ : z₁ ∈ cylinder s univ 1 ∪ S₁ := by
    rcases hz with hz | hz
    · apply Or.inl
      rw [cylinder, Real.one_rpow, univ_inter, ← spacetimeAffine_preimage_cylinder t₀ c a s ha O]
      change P (P.symm z) ∈ centeredCylinder s univ t₀ c a
      rwa [P.apply_symm_apply]
    · exact Or.inr (hFit hz)
  have ht : |z₁.1| = |z.1 - t₀| / a ^ (2 * s) := by
    have he : z.1 = t₀ + a ^ (2 * s) * z₁.1 :=
      (congrArg Prod.fst (P.apply_symm_apply z)).symm
    have hsub : z.1 - t₀ = a ^ (2 * s) * z₁.1 := by rw [he, add_sub_cancel_left]
    rw [hsub, abs_mul, abs_of_nonneg (Real.rpow_nonneg ha.le _),
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ha _).ne']
  have hx : ‖z₁.2‖ = ‖z.2 - c‖ / a := by
    have hnorm := spatialAffine_dist c a ha O z₁.2 (0 : Space d)
    change dist (A z₁.2) (A 0) = a * dist z₁.2 0 at hnorm
    rw [show A z₁.2 = z.2 from hSnd z,
      show A 0 = c by simp only [A, spatialAffine_apply, map_zero, smul_zero, add_zero],
      dist_eq_norm, dist_zero_right] at hnorm
    rw [hnorm, mul_div_cancel_left₀ _ ha.ne']
  have he : U z - ((N * q) / a ^ s) * ψ z.2 = N * (V z₁ - q * φ z₁.2) := by
    change N * V z₁ - ((N * q) / a ^ s) * ψ z.2 =
      N * (V z₁ - q * (ψ (A z₁.2) / a ^ s))
    rw [hSnd z]
    ring
  rw [he, abs_mul, abs_of_nonneg hN, ← ht, ← hx]
  calc
    _ ≤ N * (C₀ * (‖z₁.2‖ ^ (s + ε) + |z₁.1| ^ ((s + ε) / (2 * s)))) :=
      mul_le_mul_of_nonneg_left (hRem z₁ hz₁) hN
    _ ≤ _ := by
      rw [mul_assoc C N, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₀C (by positivity)) hN

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
