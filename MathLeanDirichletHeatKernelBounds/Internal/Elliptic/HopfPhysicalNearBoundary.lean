/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfUniformDonorComparison
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfNormalizedNearBoundary
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfNormalizedOriginalComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfFiniteAuxiliaryCaps
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HopfPhysicalChartData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Transfer the normalized Hopf lower bound over the physical half patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set DomainClosing
open scoped ENNReal

/-- The fixed finite chart family determines a physical donor slab and a
coefficient independent of the kernel and solution. Any positive lower
bound on that slab gives the near-frontier Hopf bound with this coefficient. -/
theorem hopf_depth_lower_from_donor_slab_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hFront : (0 : Space d) ∈ frontier Ω) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    ∃ Rphys C : ℝ, 0 < Rphys ∧ 0 < C ∧
      Rphys ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s) ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (u f U : SpaceTime d → ℝ), IsWeakSolution s K J D u f →
        (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
        IsContinuousRepresentativeOn (cylinder s univ 1) u U →
      ∀ c : ℝ, 0 < c →
        (∀ᵐ z ∂volume.restrict
          (Ico (-((1 / 2 : ℝ) ^ (2 * s)) - Rphys ^ (2 * s)) 0 ×ˢ
            (closedBall (0 : Space d) (7 / 8) ∩ {x | Rphys ≤ boundaryDistance Ω x})),
          c ≤ u z) →
      ∀ z ∈ cylinder s Ω (1 / 2), boundaryDistance Ω z.2 ≤ Rphys / 4 →
        (C * c) * boundaryDistance Ω z.2 ^ s ≤ U z := by
  intro J B D
  classical
  have hd : 0 < d := by exact_mod_cast ((show 0 < 2 * s by positivity).trans hds)
  have hΩc : Ωᶜ.Nonempty := ⟨0, (hΩ.1.frontier_eq ▸ hFront).2⟩
  let E := frontier Ω ∩ closedBall (0 : Space d) (3 / 4)
  have hE : IsCompact E := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  obtain ⟨b₀, hb₀, hCap⟩ := hopf_finite_auxiliary_caps_exists hd hα (hαs.trans hs₁).le hΩ
    hE inter_subset_left
  obtain ⟨b, hb, hbb₀, hb₈, hbTime, hbEarlier⟩ := hopf_affine_scale_exists hs hb₀
  obtain ⟨F, hF, hFE, hCover, hCharts⟩ := hCap b hb hbb₀
  choose O hΩhat hOrigin hZhat Dhat hDhat hIn hOut using hCharts
  let Ωhat (i : F) := spatialAffine i.val b hb (O i.val i.property) ⁻¹' Ω
  have hAtChart (i : F) :=
    hopf_normalized_near_boundary_lower_exists hd hs hs₁ hds hα hαs hσ hσs hlower hupper
      (Ωhat i) (Dhat i.val i.property) (hΩhat i.val i.property) (hDhat i.val i.property)
      (hOrigin i.val i.property) (hIn i.val i.property) (hOut i.val i.property)
  choose C R₀ A Cchart hC hR₀ hR₀64 hR₀time hA hCchart hLower using hAtChart
  let : Fintype F := hF.fintype
  obtain ⟨Cstar, Rstar, hCstar, hRstar, hMin⟩ := finite_exists_common_positive_pair
    (univ : Set F) (Set.toFinite univ) (fun i c r => c = C i ∧ r = R₀ i)
    (fun i _ => ⟨C i, R₀ i, hC i, hR₀ i, rfl, rfl⟩)
  have hUniform (i : F) : Cstar ≤ C i ∧ Rstar ≤ R₀ i := by
    obtain ⟨_, _, hc, hr, rfl, rfl⟩ := hMin i (mem_univ _)
    exact ⟨hc, hr⟩
  let R := min (1 / 64 : ℝ) (min Rstar ((1 / 4 : ℝ) ^ (2 * s)⁻¹))
  have hR : 0 < R := lt_min (by norm_num) (lt_min hRstar (Real.rpow_pos_of_pos (by norm_num) _))
  have hR64 : R ≤ 1 / 64 := min_le_left _ _
  have hRR (i : F) : R ≤ R₀ i :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (hUniform i).2
  have hRTime : R ^ (2 * s) ≤ 1 / 4 :=
    (Real.rpow_le_rpow hR.le ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq
      (Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (by positivity : 0 < 2 * s).ne')
  let δ := b * R / 4
  let rPhys := b * R
  have hrPhys : 0 < rPhys := mul_pos hb hR
  have hPhysB : rPhys ≤ b := mul_le_of_le_one_right hb.le (hR64.trans (by norm_num))
  have hGapTime : rPhys ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s) :=
    (Real.rpow_le_rpow hrPhys.le hPhysB (by positivity)).trans_lt hbEarlier
  let Cphys := Cstar * R ^ (-s) * b ^ (-s)
  have hCphys : 0 < Cphys := by dsimp only [Cphys]; positivity
  refine ⟨rPhys, Cphys, hrPhys, hCphys, hGapTime, ?_⟩
  rintro K hK hHolder u f U hu hf₀ hu₀ hU c hc hDonor ⟨t₀, x⟩ hx hDepth
  have ht₀ : t₀ ∈ Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 := hx.1
  have hxΩ : x ∈ Ω := hx.2.1
  have hxHalf : dist x (0 : Space d) < 1 / 2 := hx.2.2
  have hDepth' : boundaryDistance Ω x ≤ δ := hDepth
  obtain ⟨z, hz, hNear⟩ := exists_nearest_frontier hxΩ hΩc
  have hδ₁ : δ ≤ 1 / 4 := by
    dsimp only [δ]
    have h := mul_le_mul hb₈ hR64 hR.le (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith only [h]
  have hzE : z ∈ E := by
    refine ⟨hz, mem_closedBall.mpr ((dist_triangle z x 0).trans ?_)⟩
    rw [dist_comm z x, ← hNear]
    linarith only [hxHalf, hDepth', hδ₁]
  obtain ⟨y, hy, hyNear⟩ := hCover z hzE
  let i : F := ⟨y, hy⟩
  let Oi := O y hy
  let S := spatialAffine y b hb Oi
  let z' := S.symm z
  let x' := S.symm x
  let T := hopfDefectTimeAnchor s t₀ b
  let P := spacetimeAffine T y b s hb Oi
  let V := P ⁻¹' cylinder s univ 1
  let u' (w : SpaceTime d) := u (P w)
  let U' (w : SpaceTime d) := U (P w)
  let K' := rescaleKernel K s T y b hb Oi
  have hyE := hFE hy
  have hz' : z' ∈ frontier (Ωhat i) ∩ ball (0 : Space d) (1 / 8) :=
    hZhat y hy z ⟨hz, hyNear⟩
  obtain ⟨hx', _, hDepthEq, hDist'⟩ := hopf_affine_nearest_frontier_data Ω y x z hb Oi hxΩ hz hNear
  let m := boundaryDistance (Ωhat i) x'
  have hm : 0 < m := by
    have h := boundaryDistance_pos hΩ.1 hΩc hxΩ
    rw [hDepthEq] at h
    exact pos_of_mul_pos_right h hb.le
  have hmR : m ≤ R / 4 := by
    have h := hDepthEq.symm.le.trans hDepth'
    dsimp only [δ] at h
    rw [mul_div_assoc] at h
    exact (mul_le_mul_iff_right₀ hb).1 h
  obtain ⟨τ, hτlo, hτhi, htMap, hFit⟩ :=
    hopfDefect_normalization_data s t₀ y b hs hb hb₈ hbTime ht₀ hyE.2 Oi
  have hτ : τ ∈ Ico (-(1 / 2 : ℝ)) 0 := ⟨hτlo, hτhi⟩
  have htEq : T + b ^ (2 * s) * τ = t₀ := congrArg Prod.fst htMap
  have hxMap : P (τ, x') = (t₀, x) := Prod.ext htEq (S.apply_symm_apply x)
  have hFit' : cylinder s (univ : Set (Space d)) 1 ⊆ V := by
    have hEq : P ⁻¹' centeredCylinder s univ T y b = cylinder s univ 1 := by
      simpa only [cylinder, Real.one_rpow, univ_inter] using
        spacetimeAffine_preimage_cylinder T y b s hb Oi
    exact hEq.symm.subset.trans (preimage_mono hFit)
  have hK' : IsEllipticKernel s lower upper K' := IsEllipticKernel.rescale hK T y b hb Oi
  have hHolder' : IsHolderKernelOn s σ upper (cylinder s univ 1) K' := by
    have h := IsHolderKernelOn.rescale hHolder hs hσ (hlower.le.trans hupper) T y b hb
      (hb₈.trans (by norm_num)) Oi
    intro t x₁ x₂ hx₁ hx₂ hne dt hdt dx hdx
    exact h t x₁ x₂ (hFit' hx₁) (hFit' hx₂) hne dt hdt dx hdx
  have hU' : IsContinuousRepresentativeOn V u' U' := by
    refine ⟨hU.1.comp P.continuous.continuousOn (fun _ hx => hx), ?_⟩
    exact spacetimeAffine_ae_pull T y b s hb Oi (cylinder s univ 1) hU.2
  obtain ⟨chart, _, hAtPoint⟩ := hLower i K' hK' hHolder' τ hτ z' hz'
  let y' := z' + (4 * R) • chart.normal
  obtain ⟨hy', _, hDepthDonor, hUse⟩ :=
    hAtPoint x' hx' hR (hRR i) hm hmR (show boundaryDistance (Ωhat i) x' = m from rfl)
      hDist'.symm
  have hGeom := hopf_normalized_cap_and_donor_fit hτ hR hR64 hRTime z' y' x' hz'.2 hy'
    (hDist'.symm.trans_le hmR)
  have hClosed : P '' (Icc (τ - R ^ (2 * s)) τ ×ˢ closedBall z' R) ⊆
      cylinder s univ 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hFit' (hGeom.1 hw)
  have hI : backwardInterval s τ R ×ˢ (Ωhat i ∩ ball z' R) ⊆ V :=
    (Set.prod_mono Ioo_subset_Icc_self (inter_subset_right.trans ball_subset_closedBall)).trans
      (hGeom.1.trans hFit')
  have hPoint : (τ, x') ∈ V := hFit' hGeom.2.2
  have hDonorSubset := hopf_normalized_donor_image_subset hb hb₈ hR hR64 y z' y' hyE.2 hz'.2 hy'
    Oi Ω (htEq.symm ▸ ht₀) (fun x hx => (by linarith only [hR] : R ≤ 3 * R / 2).trans
      (hDepthDonor x (ball_subset_closedBall hx)))
  have hDonorAE := ae_restrict_of_ae_restrict_of_subset hDonorSubset hDonor
  have hDonorFit : P '' (backwardInterval s τ R ×ˢ ball y' R) ⊆ J ×ˢ univ := by
    rintro _ ⟨w, hw, rfl⟩
    have h : P w ∈ cylinder s (univ : Set (Space d)) 1 :=
      hFit' (hGeom.2.1 hw)
    exact ⟨by simpa only [cylinder, Real.one_rpow] using h.1, mem_univ _⟩
  have hτ₁ : τ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [hτlo], hτhi⟩
  have hOrder (φ : SpaceTime d → ℝ)
      (Hφ : ℝ → Lp ℝ 2 (volume.restrict (Ωhat i ∩ ball z' R)))
      (hφ : IsWeakSolution s K' (Ioo (τ - R ^ (2 * s)) (τ + R ^ (2 * s)))
        (Ωhat i ∩ ball z' R) φ 0)
      (hExt : ∀ t x, x ∉ Ωhat i ∩ ball z' R →
        φ (t, x) = (ball y' R).indicator (fun _ => (1 : ℝ)) x)
      (_hInit : ∀ q, φ (τ - R ^ (2 * s), q) = (ball y' R).indicator (fun _ => (1 : ℝ)) q)
      (_hRange : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1)
      (hh : ContinuousOn Hφ (Icc (τ - R ^ (2 * s)) τ))
      (hh₀ : Hφ (τ - R ^ (2 * s)) = 0)
      (hRep : ∀ t ∈ Icc (τ - R ^ (2 * s)) τ,
        (Hφ t : Space d → ℝ) =ᵐ[volume.restrict (Ωhat i ∩ ball z' R)] fun x => φ (t, x)) :
      (fun w => c * φ w) ≤ᵐ[volume.restrict (backwardInterval s τ R ×ˢ univ)] u' := by
    have hTimeSubset : backwardInterval s τ R ⊆
        Ioo (τ - R ^ (2 * s)) (τ + R ^ (2 * s)) :=
      Ioo_subset_Ioo le_rfl (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _))
    have hφBack := IsWeakSolution.restrict s K' _ _ _ _ φ 0 hφ isOpen_Ioo hTimeSubset
      ((hΩhat y hy).1.inter isOpen_ball) Subset.rfl
    exact (hopf_normalized_original_comparison hd hs hs₁ hlower hupper J Ω hΩ.1 K hK
      T y b hb Oi z' y' R τ hR hτ₁ u f U φ hc.le Hφ hz'.1 hu hu₀ hf₀ hU hClosed
      hDonorFit hDonorAE hφBack hExt hh hh₀ hRep).2.2.2.1
  have hLower' := hUse u' U' V c hc hU' hPoint hI hOrder
  have hScale : (Cphys * c) * boundaryDistance Ω x ^ s =
      Cstar * c * R ^ (-s) * m ^ s := by
    rw [hDepthEq, Real.mul_rpow hb.le hm.le]
    dsimp only [Cphys]
    rw [Real.rpow_neg hb.le]
    calc
      _ = (Cstar * c * R ^ (-s)) * (b ^ s)⁻¹ * (b ^ s) * m ^ s := by ring
      _ = _ := by
        rw [mul_assoc (Cstar * c * R ^ (-s)), inv_mul_cancel₀ (Real.rpow_pos_of_pos hb s).ne',
          mul_one]
  change (Cphys * c) * boundaryDistance Ω x ^ s ≤ U (t₀, x)
  rw [hScale, ← hxMap]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hUniform i).1 hc.le)
      (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hm.le _)).trans hLower'

/-- One genuine compact-interior donor supplies the lower bound near the
frontier for the original Hopf hypotheses. -/
theorem hopf_positive_depth_near_boundary_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hFront : (0 : Space d) ∈ frontier Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hHolder : IsHolderKernelOn s σ upper (cylinder s univ 1) K)
    (u f U : SpaceTime d → ℝ) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    let a := -((3 / 4 : ℝ) ^ (2 * s))
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (B \ Ω))] 0 →
    mixedLpNorm q r J D f < ∞ → tailTimeNorm p J s (1 / 2) 0 u < ∞ →
    (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
    IsContinuousRepresentativeOn (cylinder s univ 1) u U →
    (∃ y ∈ Ω ∩ ball (0 : Space d) (1 / 2), 0 < U (a, y)) →
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ z ∈ cylinder s Ω (1 / 2),
      boundaryDistance Ω z.2 ≤ δ → c * boundaryDistance Ω z.2 ^ s ≤ U z := by
  intro J B D a hu huZero hfNorm huTail hf₀ hu₀ hU hEarlier
  obtain ⟨R, C, hR, hC, hGapTime, hNear⟩ := hopf_depth_lower_from_donor_slab_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper Ω hΩ hFront
  obtain ⟨c, hc, hDonor⟩ := hopf_uniform_donor_slab_lower_exists hs hs₁ hds hlower hupper
    hp hq hr hGap Ω hΩ.1 K hK u f U hR hGapTime hu huZero hfNorm huTail hf₀ hu₀ hU hEarlier
  exact ⟨C * c, R / 4, mul_pos hC hc, div_pos hR (by norm_num),
    hNear K hK hHolder u f U hu hf₀ hu₀ hU c hc hDonor⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
