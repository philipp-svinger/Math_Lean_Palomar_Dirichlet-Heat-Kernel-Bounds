/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCutoffMassPersistence
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionContinuation
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.InitialMassHarnack
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.UniformSectionTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Fitted initial mass Harnack for the actual Dirichlet energy evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

-- The exact solution and restricted spatial pairings all use the physical representatives.
/-- Quantitative cutoff data at the genuine initial time give a structural
lower bound in the interior at the genuine later endpoint. The initial
test is supported in the quarter ball of the Harnack radius. -/
theorem dirichlet_initial_cutoff_mass_to_pointwise_exists
    {d : ℕ} (hd : 0 < d) {s lower upper m M : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a R : ℝ) (hR : 0 < R),
      let p := R ^ (2 * s)
      let b := a + (3 / 2) * p
      let r := R / 8
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
      (x : Space d), ball x (16 * R / 7) ⊆ Ω →
      ∀ (hSmall : ball x (2 * r) ⊆ Ω) (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
      (w : SpaceTime d → ℝ) (f : Lp ℝ 2 (volume.restrict Ω)),
        IsWeakSolution s K (Ioo a b) Ω w 0 →
        ContinuousOn w (Ioc a b ×ˢ Ω) →
        (∀ z, z.2 ∉ Ω → w z = 0) →
        (∀ t, ∀ ht : t ∈ Ioo a b, (fun y => w (t, y)) =ᵐ[volume.restrict Ω]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
            a t ht.1.le f : Space d → ℝ)) →
        0 ≤ᵐ[volume.restrict Ω] (f : Space d → ℝ) →
        ‖f‖ ^ 2 ≤ M * r ^ d →
        m * r ^ d ≤ ⟪f, (energyTriple hd s hs hs₁ Ω hΩ).inclusion
          (dirichletBallCutoffTest hd s hs hs₁ Ω hΩ x r (by positivity) hSmall)⟫_ℝ →
        ∀ y ∈ ball x (3 * R / 8), c ≤ w (b, y) := by
  refine (dirichlet_cutoff_mass_persistence_exists hd hs hs₁ hlower hupper hm hM).elim
    fun δ₀ hPersistence => ?_
  have hδ₀ := hPersistence.1
  have hδ₀1 := hPersistence.2.1
  have hPersist := hPersistence.2.2
  let θ := (1 / 8 : ℝ) ^ (2 * s)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  let δ := δ₀ * θ
  have hδ0 : 0 < δ := mul_pos hδ₀ hθ
  have hδ1 : δ < 1 := (mul_le_of_le_one_right hδ₀.le hθ1).trans_lt hδ₀1
  refine (publicWeak_physical_small_time_mass_to_closed_pointwise_exists
    hd hs hs₁ hlower hupper hδ0 hδ1).elim fun C hHarnack => ?_
  have hC := hHarnack.1
  have hWH := hHarnack.2
  let m' := (m / 2) * (1 / 8 : ℝ) ^ d
  have hm' : 0 < m' := by dsimp only [m']; positivity
  refine ⟨C * m', mul_pos hC hm', ?_⟩
  intro a R hR p b r Ω hΩ hBounded x hFit hSmall K hK w f hw hCont hZero hSec hf hfNorm hfMoment
  let T := a + 2 * p
  let I := Ioo a T
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  have hr : 0 < r := by dsimp only [r]; positivity
  have hab : a < b := by dsimp only [b]; linarith only [hp]
  have hbT : b ≤ T := by dsimp only [b, T]; linarith only [hp]
  obtain ⟨v, hv, hvZero, hEq, hvSec, hNorm⟩ :=
    dirichlet_weak_evolution_continuation_exists hd hs hs₁ hab hbT Ω hΩ hBounded
      hK hlower hupper w f hw hZero hSec
  have hvLocal : IsWeakSolution s K I (ball x (16 * R / 7)) v 0 :=
    IsWeakSolution.restrict s K I I Ω (ball x (16 * R / 7)) v 0 hv
      isOpen_Ioo Subset.rfl isOpen_ball hFit
  have hPos := dirichlet_canonical_sections_nonnegative hd hs hs₁ (hab.trans_le hbT)
    Ω hΩ hBounded hK hlower hupper f hf v hv hvZero hvSec
  have hTail : tailTimeNorm ∞ I s (8 * R / 7) x v < ∞ :=
    tailTimeNorm_top_lt_top_of_uniform_sections hd hs I measurableSet_Ioo Ω hΩ.measurableSet
      (8 * R / 7) (by positivity) x v hv.2.2.2.1 hvZero ‖f‖ (norm_nonneg _) hNorm
  have hRadius : 2 * r = R / 4 := by dsimp only [r]; ring
  have hTimeScale : δ * p = δ₀ * r ^ (2 * s) := by
    dsimp only [δ, θ, p, r]
    rw [show R / 8 = (1 / 8 : ℝ) * R by ring, Real.mul_rpow (by norm_num) hR.le]
    ring
  have hMassScale : m' * R ^ d = (m / 2) * r ^ d := by
    dsimp only [m', r]
    rw [show R / 8 = (1 / 8 : ℝ) * R by ring, mul_pow]
    ring
  have hδp : δ * p < p := by simpa only [one_mul] using mul_lt_mul_of_pos_right hδ1 hp
  have hMass : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a (a + δ * p)),
      m' * R ^ d ≤ ∫ y in ball x (R / 4), v (t, y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htI : t ∈ I := ⟨ht.1, by dsimp only [T]; linarith only [ht.2, hδp, hp]⟩
    have hTime : t - a ≤ δ₀ * r ^ (2 * s) := by
      rw [← hTimeScale]
      linarith only [ht.2]
    have hRet := hPersist Ω hΩ hBounded K hK x r hr hSmall a t ht.1 hTime f hf hfNorm hfMoment
    have hSec' := ae_restrict_of_ae_restrict_of_subset hSmall (hvSec t htI)
    rw [hMassScale, ← hRadius]
    exact hRet.trans_eq (integral_congr_ae hSec').symm
  exact hWH a R hR Ω x hFit K hK v w hvLocal hPos hTail hCont hEq m' hm' hMass

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
