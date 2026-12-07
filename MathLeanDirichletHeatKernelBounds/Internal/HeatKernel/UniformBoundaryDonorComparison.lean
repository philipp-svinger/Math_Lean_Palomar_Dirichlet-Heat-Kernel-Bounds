/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.AffineHopfStep
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryKernelFit
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.FixedHopfCharts

/-! Uniform boundary comparison at a radius proportional to the elapsed time scale. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set

/-- The boundary comparison for a fixed radius fraction and Hopf constant. -/
def UniformBoundaryDonorComparisonOn
    {d : ℕ} (s σ lower upper η C : ℝ) (Ω Ωbuf : Set (Space d)) : Prop :=
  ∀ (ℓ b : ℝ), 0 < ℓ → ℓ ≤ 1 →
  let L := ℓ ^ (1 / (2 * s))
  let r := η * L
  let a := b - r ^ (2 * s)
  ∀ (K : Kernel d) (x : Ω) (u : SpaceTime d → ℝ) (c : ℝ), 0 < c →
    ((IsEllipticKernel s lower upper K ∧
        IsHolderKernelOn s σ upper (Icc a b ×ˢ Ωbuf) K) ∨
      ∃ (A B : ℝ) (K₀ : Kernel d), K = reverseKernel A B K₀ ∧
        IsEllipticKernel s lower upper K₀ ∧
        IsHolderKernelOn s σ upper (Icc (A + B - b) (A + B - a) ×ˢ Ωbuf) K₀) →
    boundaryDistance Ω x.val ≤ r / 4 →
    IsWeakSolution s K (Ioo a b) Ω u 0 →
    ContinuousOn u (Ioc a b ×ˢ Ω) →
    (∀ t ∈ Ioo a b, ∀ y, 0 ≤ u (t, y)) →
    (∀ t ∈ Ioo a b, ∀ y ∈ Ω, 3 * r / 2 ≤ boundaryDistance Ω y →
      dist y x.val ≤ 6 * r → c ≤ u (t, y)) →
    ∀ H : ℝ → Lp ℝ 2 (volume.restrict Ω), ContinuousOn H (Icc a b) →
      (∀ᵐ t ∂volume.restrict (Ioo a b), (H t : Space d → ℝ) =ᵐ[volume.restrict Ω]
        fun y => u (t, y)) →
      C * c * (boundaryDistance Ω x.val / L) ^ s ≤ u (b, x.val)

/-- A single radius fraction and a single Hopf constant work at every boundary
point of the bounded domain. The active kernel can be forward or reflected.
Its Hölder hypothesis is imposed on the corresponding closed original window. -/
theorem uniform_boundary_donor_comparison_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ωbuf : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hΩbounded : Bornology.IsBounded Ω)
    (hΩbuf : IsOpen Ωbuf) (hΩΩbuf : closure Ω ⊆ Ωbuf) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 ∧ η ^ (2 * s) ≤ 1 / 2 ∧ 0 < C ∧
      UniformBoundaryDonorComparisonOn s σ lower upper η C Ω Ωbuf := by
  classical
  obtain ⟨R, hR, hR₁, F, hF, _, hCover, O, D, hBuf, _, hDom, hClose, hNear, _, _, hNearest⟩ :=
    hopf_fixed_normalized_charts_exists hd hα (hαs.trans hs₁).le Ω Ωbuf hΩ
      hΩbounded hΩbuf hΩΩbuf
  let S (i : F) := spatialAffine i.val R hR (O i)
  let Ωhat (i : F) := S i ⁻¹' Ω
  have hAtChart (i : F) :=
    affine_kernel_hopf_step_exists hd hs hs₁ hds hα hαs hσ hσs
      hlower hupper i.val R hR (O i) Ω (hDom i).1 (D i)
      (hClose i).1 (hDom i).2 (hClose i).2.1 (hClose i).2.2
  choose C₀ R₀ hC₀ hR₀ _hR₀small hAt using hAtChart
  let : Fintype F := hF.fintype
  obtain ⟨C, Rcommon, hC, hRcommon, hMin⟩ := finite_exists_common_positive_pair
    (univ : Set F) (Set.toFinite univ) (fun i c r => c = C₀ i ∧ r = R₀ i)
    (fun i _ => ⟨C₀ i, R₀ i, hC₀ i, hR₀ i, rfl, rfl⟩)
  have hUniform (i : F) : C ≤ C₀ i ∧ Rcommon ≤ R₀ i := by
    obtain ⟨_, _, hc, hr, rfl, rfl⟩ := hMin i (mem_univ _)
    exact ⟨hc, hr⟩
  let η := min 1 (min (R * Rcommon) ((1 / 2 : ℝ) ^ (1 / (2 * s))))
  have hη : 0 < η := lt_min one_pos
    (lt_min (mul_pos hR hRcommon) (Real.rpow_pos_of_pos (by norm_num) _))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηR : η ≤ R * Rcommon := (min_le_right _ _).trans (min_le_left _ _)
  have hηtime : η ^ (2 * s) ≤ 1 / 2 := by
    have hη₂ : η ≤ (1 / 2 : ℝ) ^ (1 / (2 * s)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine (Real.rpow_le_rpow hη.le hη₂ (by positivity)).trans_eq ?_
    simpa only [one_div] using
      Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by positivity : 0 < 2 * s).ne'
  refine ⟨η, C, hη, hη₁, hηtime, hC, ?_⟩
  intro ℓ b hℓ hℓ₁ L r a K x u c hc hKData hxNear hu hCont hPos hDonor H hH hRep
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hL₁ : L ≤ 1 := Real.rpow_le_one hℓ.le hℓ₁ (by positivity)
  have hr : 0 < r := mul_pos hη hL
  have hab : a < b := sub_lt_self _ (Real.rpow_pos_of_pos hr _)
  let rhat := r / R
  have hrhat : 0 < rhat := div_pos hr hR
  have hrEq : R * rhat = r := by
    dsimp only [rhat]
    field_simp [hR.ne']
  have hrhat_le : rhat ≤ Rcommon := by
    apply (div_le_iff₀ hR).mpr
    calc
      r ≤ η := mul_le_of_le_one_right hη.le hL₁
      _ ≤ Rcommon * R := by simpa only [mul_comm] using hηR
  have hCompl := boundedDomain_compl_nonempty hd hΩbounded
  obtain ⟨z, hz, hzx⟩ := exists_nearest_frontier x.property hCompl
  obtain ⟨i, hzi⟩ := hCover z hz
  let zhat := (S i).symm z
  let xhat := (S i).symm x.val
  obtain ⟨hxhat, _, hdist, hNearest'⟩ := hNearest i x.val z x.property hz hzx
  have hzhat : zhat ∈ frontier (Ωhat i) ∩ ball 0 (1 / 8) := hNear i z hz hzi
  let m := boundaryDistance (Ωhat i) xhat
  have hm : 0 < m := by
    have hDepth := boundaryDistance_pos hΩ.1 hCompl x.property
    change boundaryDistance Ω x.val = R * m at hdist
    rw [hdist] at hDepth
    exact pos_of_mul_pos_right hDepth hR.le
  have hmNear : m ≤ rhat / 4 := by
    apply le_of_mul_le_mul_left _ hR
    calc
      R * m = boundaryDistance Ω x.val := hdist.symm
      _ ≤ r / 4 := hxNear
      _ = R * (rhat / 4) := by rw [← hrEq]; ring
  let τ : ℝ := -(1 / 4)
  let t₀ := b - R ^ (2 * s) * τ
  have hFit : ∃ Kfit : Kernel d, (∀ t ∈ Ioo a b, K t = Kfit t) ∧
      IsEllipticKernel s lower upper (rescaleKernel Kfit s t₀ i.val R hR (O i)) ∧
      IsHolderKernelOn s σ upper (cylinder s univ 1)
        (rescaleKernel Kfit s t₀ i.val R hR (O i)) := by
    rcases hKData with ⟨hKE, hKH⟩ | ⟨A, B, K₀, rfl, hKE, hKH⟩
    · exact (fitted_forward_and_reversed_kernels_exists hab.le hs hσ
        (hlower.le.trans hupper) hKE hKH 0 0 t₀ i.val R hR hR₁ (O i) (hBuf i)).1
    · have hAB : A + B - b ≤ A + B - a := sub_le_sub_left hab.le _
      obtain ⟨Kfit, hEq, hE, hH⟩ :=
        (fitted_forward_and_reversed_kernels_exists hAB hs hσ
          (hlower.le.trans hupper) hKE hKH A B t₀ i.val R hR hR₁ (O i) (hBuf i)).2
      have ha : A + B - (A + B - a) = a := by ring
      have hb : A + B - (A + B - b) = b := by ring
      exact ⟨Kfit, by simpa only [ha, hb] using hEq, hE, hH⟩
  obtain ⟨Kfit, hEq, hEll, hHolder⟩ := hFit
  have hX : spatialAffine i.val R hR (O i) xhat = x.val := (S i).apply_symm_apply x.val
  have hActive : b - (R * rhat) ^ (2 * s) = a := by rw [hrEq]
  have hApply := hAt i hrhat (hrhat_le.trans (hUniform i).2) b
  dsimp only at hApply
  rw [hActive] at hApply
  have hBound := hApply K Kfit u hEq hu hPos hCont H hH hRep hEll hHolder
    zhat hzhat xhat hxhat m hm hmNear rfl hNearest'.symm c hc (by
      simpa only [hrEq, hX] using hDonor)
  rw [hX] at hBound
  have hRatio : boundaryDistance Ω x.val / L ≤ m / rhat := by
    apply (div_le_div_iff₀ hL hrhat).mpr
    calc
      boundaryDistance Ω x.val * rhat = m * (R * rhat) := by rw [hdist]; ring
      _ = m * (η * L) := by rw [hrEq]
      _ ≤ m * L := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hL.le hη₁) hm.le
  have hPow : (boundaryDistance Ω x.val / L) ^ s ≤ rhat ^ (-s) * m ^ s := by
    calc
      _ ≤ (m / rhat) ^ s :=
        Real.rpow_le_rpow (div_nonneg (boundaryDistance_nonneg Ω x.val) hL.le) hRatio hs.le
      _ = rhat ^ (-s) * m ^ s := by
        rw [Real.div_rpow hm.le hrhat.le, Real.rpow_neg hrhat.le]
        ring
  refine le_trans ?_ hBound
  calc
    C * c * (boundaryDistance Ω x.val / L) ^ s ≤
        C * c * (rhat ^ (-s) * m ^ s) :=
      mul_le_mul_of_nonneg_left hPow (mul_nonneg hC.le hc.le)
    _ ≤ C₀ i * c * (rhat ^ (-s) * m ^ s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hUniform i).1 hc.le) (by positivity)
    _ = C₀ i * c * rhat ^ (-s) * m ^ s := by ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
