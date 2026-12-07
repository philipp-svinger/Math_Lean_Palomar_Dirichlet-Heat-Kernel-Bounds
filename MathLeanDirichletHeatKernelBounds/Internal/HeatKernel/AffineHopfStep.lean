/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.NormalizedKernelHopfStep
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.AffineHopfTransport
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.AffineCapTrace

/-! A fixed affine chart transports the normalized donor-to-boundary
comparison to physical variables while retaining the actual canonical cap
trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Elliptic
open scoped ENNReal

/-- For a fixed physical boundary chart, the normalized Hopf constants are
chosen before the physical time, kernel, target, and donor data.  The
ellipticity and Holder assumptions below are imposed on the rescaled
replacement kernel; callers may obtain them by clamping the physical kernel
outside the active time interval. -/
theorem affine_kernel_hopf_step_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (Ω : Set (Space d))
    (hΩhat : IsC1AlphaDomain α
      ((spatialAffine x₀ R hR O) ⁻¹' Ω))
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier ((spatialAffine x₀ R hR O) ⁻¹' Ω))
    (hIn : (spatialAffine x₀ R hR O) ⁻¹' Ω ∩ ball (0 : Space d) 1 ⊆ D)
    (hOut : D ⊆ (spatialAffine x₀ R hR O) ⁻¹' Ω ∩ ball (0 : Space d) 2) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ r₀ ≤ 1 / 64 ∧
      ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
      ∀ b : ℝ,
        let τ : ℝ := -(1 / 4 : ℝ)
        let t₀ : ℝ := b - R ^ (2 * s) * τ
        let a : ℝ := b - (R * r) ^ (2 * s)
        ∀ (K L : Kernel d) (u : SpaceTime d → ℝ),
          (∀ t ∈ Ioo a b, K t = L t) →
          IsWeakSolution s K (Ioo a b) Ω u 0 →
          (∀ t ∈ Ioo a b, ∀ x : Space d, 0 ≤ u (t, x)) →
          ContinuousOn u (Ioc a b ×ˢ Ω) →
          (∀ H : ℝ → Lp ℝ 2 (volume.restrict Ω),
            ContinuousOn H (Icc a b) →
            (∀ᵐ t ∂volume.restrict (Ioo a b),
              (H t : Space d → ℝ) =ᵐ[volume.restrict Ω] fun x => u (t, x)) →
            IsEllipticKernel s lower upper
              (rescaleKernel L s t₀ x₀ R hR O) →
            IsHolderKernelOn s σ upper
              (cylinder s (univ : Set (Space d)) 1)
              (rescaleKernel L s t₀ x₀ R hR O) →
            ∀ z ∈ frontier ((spatialAffine x₀ R hR O) ⁻¹' Ω) ∩
                ball (0 : Space d) (1 / 8),
            ∀ x ∈ (spatialAffine x₀ R hR O) ⁻¹' Ω,
            ∀ m : ℝ, 0 < m → m ≤ r / 4 →
              boundaryDistance ((spatialAffine x₀ R hR O) ⁻¹' Ω) x = m →
              dist x z = m →
              ∀ c : ℝ, 0 < c →
                (∀ t ∈ Ioo a b, ∀ w ∈ Ω,
                  3 * (R * r) / 2 ≤ boundaryDistance Ω w →
                  dist w (spatialAffine x₀ R hR O x) ≤ 6 * (R * r) →
                  c ≤ u (t, w)) →
                C * c * r ^ (-s) * m ^ s ≤
                  u (b, spatialAffine x₀ R hR O x)) := by
  let S := spatialAffine x₀ R hR O
  let Ωhat := S ⁻¹' Ω
  obtain ⟨C, r₀, hC, hr₀, hr₀small, hstep⟩ :=
    normalized_kernel_hopf_step_exists hd hs hs₁ hds hα hαs hσ hσs
      hlower hupper Ωhat D hΩhat hD h₀ hIn hOut
  refine ⟨C, r₀, hC, hr₀, hr₀small, ?_⟩
  intro r hr hr₀r b
  dsimp only
  intro K L u hKL hWeak hNonneg hCont H hHcont hHrep hKhat hKHhat
    z hz x hx m hm hmr hmBoundary hmDist c hc hDonor
  let τ : ℝ := -(1 / 4 : ℝ)
  let t₀ : ℝ := b - R ^ (2 * s) * τ
  let a : ℝ := b - (R * r) ^ (2 * s)
  let P := spacetimeAffine t₀ x₀ R s hR O
  let T := timeAffine t₀ R s hR
  let Khat := rescaleKernel L s t₀ x₀ R hR O
  let U : SpaceTime d → ℝ := fun p => u (P p)
  let I := backwardInterval s τ r
  let E := Ωhat ∩ ball z r
  let Eph := Ω ∩ ball (S z) (R * r)
  have hRrpow : 0 < (R * r) ^ (2 * s) :=
    Real.rpow_pos_of_pos (mul_pos hR hr) _
  have hab : a < b := by
    dsimp [a]
    exact sub_lt_self _ hRrpow
  have hTτ : T τ = b := by
    dsimp [T, t₀]
    simp only [timeAffine_apply]
    dsimp [τ]
    ring
  have hTleft : T (τ - r ^ (2 * s)) = a := by
    calc
      T (τ - r ^ (2 * s)) = T τ - (R * r) ^ (2 * s) :=
        timeAffine_backward_start hR hr.le
      _ = b - (R * r) ^ (2 * s) := by rw [hTτ]
      _ = a := rfl
  have hTimeI : T ⁻¹' Ioo a b = I := by
    rw [timeAffine_preimage_Ioo t₀ R s hR a b]
    rw [show T.symm a = τ - r ^ (2 * s) by
      apply T.injective
      simpa using hTleft.symm]
    rw [show T.symm b = τ by
      apply T.injective
      simpa using hTτ.symm]
    rfl
  have hTimeIcc : T ⁻¹' Icc a b = Icc (τ - r ^ (2 * s)) τ := by
    rw [← hTleft, ← hTτ, timeAffine_preimage_Icc_image_endpoints hR]
  have hΩimage : S '' Ωhat = Ω := by
    dsimp [Ωhat, S]
    exact Set.image_preimage_eq Ω (spatialAffine x₀ R hR O).surjective
  have hCapPre : S ⁻¹' Eph = E := by
    dsimp [E, Eph, Ωhat]
    exact spatialAffine_preimage_cap (r := r) hR x₀ z O Ω
  have hEphOpen : IsOpen Eph := hWeak.2.1.inter isOpen_ball
  have hCapTrace :=
    affine_cap_l2_trace_exists Ω Eph (inter_subset_left : Eph ⊆ Ω) hEphOpen.measurableSet
      (Ioo a b) (Icc a b) measurableSet_Ioo t₀ x₀ R s hR O H hHcont u hHrep
  change ∃ Hhat : ℝ → Lp ℝ 2 (volume.restrict (S ⁻¹' Eph)),
      ContinuousOn Hhat (T ⁻¹' Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (T ⁻¹' Ioo a b),
        (Hhat t : Space d → ℝ) =ᵐ[volume.restrict (S ⁻¹' Eph)] fun y => U (t, y)
    at hCapTrace
  rw [hCapPre, hTimeIcc, hTimeI] at hCapTrace
  obtain ⟨Hhat, hHhatCont, hHhatRep⟩ := hCapTrace
  have hWeakFull : IsWeakSolution s Khat (T ⁻¹' Ioo a b) Ωhat U 0 :=
    normalize_affine_homogeneous_solution hd hs
      (Ioo a b) Ω u hWeak hKL t₀ x₀ R hR O
  have hWeakI : IsWeakSolution s Khat I Ωhat U 0 := by
    simpa only [hTimeI, Khat, U, P, spacetimeAffine] using hWeakFull
  have hWeakCap : IsWeakSolution s Khat I E U 0 :=
    IsWeakSolution.restrict_space s Khat I Ωhat E U 0 hWeakI
      (hΩhat.1.inter isOpen_ball) inter_subset_left
  let V := P ⁻¹' (Ioc a b ×ˢ Ω)
  have hUcont : ContinuousOn U V := by
    apply hCont.comp P.continuous.continuousOn
    intro p hp
    simpa [V] using hp
  have hUrep : IsContinuousRepresentativeOn V U U := by
    refine ⟨hUcont, ?_⟩
    exact Filter.Eventually.of_forall fun _ => rfl
  have hNonnegHat : ∀ᵐ p ∂volume.restrict (I ×ˢ (univ : Set (Space d))),
      0 ≤ U p := by
    have hI : MeasurableSet I := measurableSet_Ioo
    filter_upwards [ae_restrict_mem (hI.prod (MeasurableSet.univ (α := Space d)))] with p hp
    obtain ⟨t, y⟩ := p
    have ht := hp.1
    have htphys : T t ∈ Ioo a b := by
      have : t ∈ T ⁻¹' Ioo a b := by rw [hTimeI]; exact ht
      exact this
    exact hNonneg (T t) htphys (S y)
  have hDonorHat :
      ∀ y : Space d, dist y z = 4 * r →
        closedBall y (5 * r / 2) ⊆ Ωhat →
        (∀ w ∈ closedBall y r, 3 * r / 2 ≤ boundaryDistance Ωhat w) →
        ∀ᵐ p ∂volume.restrict (I ×ˢ ball y r), c ≤ U p := by
    intro y hyz hBig hDepth
    have hI : MeasurableSet I := measurableSet_Ioo
    filter_upwards [ae_restrict_mem (hI.prod measurableSet_ball)] with p hp
    obtain ⟨t, w⟩ := p
    obtain ⟨ht, hw⟩ := hp
    have htw : T t ∈ Ioo a b := by
      have : t ∈ T ⁻¹' Ioo a b := by rw [hTimeI]; exact ht
      exact this
    have hwball : dist w y < r := by simpa [Metric.mem_ball] using hw
    have hwclosed : w ∈ closedBall y (5 * r / 2) := by
      apply Metric.mem_closedBall.mpr
      nlinarith [hwball, hr]
    have hwΩhat : w ∈ Ωhat := hBig hwclosed
    have hwΩ : S w ∈ Ω := hwΩhat
    have hdepthPhysical : 3 * (R * r) / 2 ≤ boundaryDistance Ω (S w) := by
      have hscale := boundaryDistance_spatialAffine_image x₀ R hR O Ωhat w
      change boundaryDistance (S '' Ωhat) (S w) = _ at hscale
      rw [hΩimage] at hscale
      rw [hscale]
      have hdepth := hDepth w (Metric.mem_closedBall.mpr (le_of_lt hwball))
      nlinarith [mul_le_mul_of_nonneg_left hdepth hR.le]
    have hyx : dist y x ≤ 4 * r + m := by
      calc
        dist y x ≤ dist y z + dist z x := dist_triangle y z x
        _ = 4 * r + m := by rw [hyz, dist_comm z x, hmDist]
    have hwx : dist w x ≤ 6 * r := by
      calc
        dist w x ≤ dist w y + dist y x := dist_triangle w y x
        _ ≤ r + (4 * r + m) := add_le_add (le_of_lt hwball) hyx
        _ ≤ 6 * r := by nlinarith [hmr]
    have hdistPhysical : dist (S w) (S x) ≤ 6 * (R * r) := by
      change dist (spatialAffine x₀ R hR O w) (spatialAffine x₀ R hR O x) ≤ _
      rw [spatialAffine_dist x₀ R hR O w x]
      nlinarith [mul_le_mul_of_nonneg_left hwx hR.le]
    exact hDonor (T t) htw (S w) hwΩ hdepthPhysical hdistPhysical
  have hTarget : (τ, x) ∈ V := by
    change P (τ, x) ∈ Ioc a b ×ˢ Ω
    change (T τ, S x) ∈ Ioc a b ×ˢ Ω
    rw [hTτ]
    exact ⟨⟨hab, le_rfl⟩, hx⟩
  have hCylinder : I ×ˢ E ⊆ V := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    change P (t, y) ∈ Ioc a b ×ˢ Ω
    change (T t, S y) ∈ Ioc a b ×ˢ Ω
    have htphys : T t ∈ Ioo a b := by
      have : t ∈ T ⁻¹' Ioo a b := by rw [hTimeI]; exact ht
      exact this
    have hyΩ : S y ∈ Ω := hy.1
    exact ⟨⟨htphys.1, htphys.2.le⟩, hyΩ⟩
  have hNormHopf := hstep Khat hKhat hKHhat τ (by norm_num [τ]) z hz x hx
    (R := r) (m := m) hr hr₀r hm hmr hmBoundary hmDist U U V c hc hWeakCap hNonnegHat
    hUrep hTarget hCylinder hDonorHat Hhat hHhatCont hHhatRep
  have hUtop : U (τ, x) = u (b, S x) := by
    change u (T τ, S x) = u (b, S x)
    rw [hTτ]
  rw [hUtop] at hNormHopf
  exact hNormHopf

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
