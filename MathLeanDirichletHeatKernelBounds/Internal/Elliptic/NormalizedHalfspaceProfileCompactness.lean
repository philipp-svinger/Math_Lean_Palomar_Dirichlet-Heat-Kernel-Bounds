/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalGrowingDomainProfileCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed-halfspace normalized profiles specialize actual growing-domain
compactness; the resulting natural weak limit is one normalized normal profile. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology InnerProductSpace ContDiff

private theorem nhpc_holder_growth
    {d : ℕ} {s C : ℝ} (hs0 : 0 < s) (hC : 0 ≤ C)
    (f : Space d → ℝ) (hfzero : f 0 = 0)
    (hh : ∀ x y, |f x - f y| ≤ C * (dist x y) ^ s) :
    ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ s := by
  intro x
  have hnorm : |f x| ≤ C * ‖x‖ ^ s := by
    simpa only [hfzero, sub_zero, dist_zero_right] using hh x 0
  have hpow : ‖x‖ ^ s ≤ (1 + ‖x‖) ^ s :=
    Real.rpow_le_rpow (norm_nonneg x) (by linarith) hs0.le
  exact hnorm.trans (mul_le_mul_of_nonneg_left hpow hC)

private theorem nhpc_swap_halfball_equation
    {d : ℕ} {s : ℝ} (K : Kernel d) (f : Space d → ℝ)
    (H : Set (Space d)) (R : ℝ)
    (he : ∀ p : HsZero d s (ball (0 : Space d) R ∩ H),
      energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ p : HsZero d s (H ∩ ball (0 : Space d) R),
      energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p
  have hsub : H ∩ ball (0 : Space d) R ⊆ ball (0 : Space d) R ∩ H :=
    fun _ hx => ⟨hx.2, hx.1⟩
  have hcoe : (HsZero.mono s hsub p : Hs d s) = (p : Hs d s) := by
    unfold HsZero.mono
    exact Submodule.coe_inclusion _ p
  have hh := he (HsZero.mono s hsub p)
  rw [hcoe] at hh
  exact hh

/-- A common global Holder bound and actual normalized natural halfspace
solutions yield a coupled profile/kernel subsequence. The same witnesses
carry density-weak convergence, smooth-operator convergence, the limit weak
equation, and identification with one normalized normal profile. -/
theorem exists_normalized_halfspace_profile_kernel_subsequence
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (un : ℕ → Space d → ℝ)
    (hcont : ∀ n, Continuous (un n))
    (hnonneg : ∀ n x, 0 ≤ un n x)
    (hzero : ∀ n x, inner ℝ x nu ≤ 0 → un n x = 0)
    (hlocal : ∀ n R, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) (un n))
    (heq : ∀ n R, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => Kn n) 0 (un n) (Hs.toL2 s (p : Hs d s)) = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hholder : ∀ n x y, |un n x - un n y| ≤ C * (dist x y) ^ s)
    (hnormalized : ∀ n, un n nu = 1) :
    let μ : Measure (Space d) := (volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞)
        (v : Space d → ℝ) (b : Space 1 → ℝ),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      (∀ (g : Space d → ℝ), MemLp g 2 μ →
        (∀ n, Integrable (fun h =>
          g h * ((Kn (σ n) 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) μ) ∧
        Integrable (fun h =>
          g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) μ ∧
        Tendsto (fun n => ∫ h,
          g h * ((Kn (σ n) 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂μ)
          atTop (𝓝 (∫ h,
            g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂μ))) ∧
      (∀ (φ : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        ∀ x : Space d,
          (∀ n, Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal) volume) ∧
          Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal) volume ∧
          Tendsto (fun n => ∫ h,
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal)
            atTop (𝓝 (∫ h,
              (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal))) ∧
      Continuous v ∧
      (∀ x, 0 ≤ v x) ∧
      (∀ x, inner ℝ x nu ≤ 0 → v x = 0) ∧
      v nu = 1 ∧
      (∀ x y, |v x - v y| ≤ C * (dist x y) ^ s) ∧
      weightedTailNorm s v < ⊤ ∧
      (∀ R, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v) ∧
      (∀ R, 0 < R →
        ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
          energyForm (fun _ : ℝ => Kinf) 0 v (Hs.toL2 s (p : Hs d s)) = 0) ∧
      (∀ x, v x = b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))) ∧
      TendstoLocallyUniformly (fun n => un (σ n)) v atTop ∧
      Tendsto (fun n => weightedTailNorm s (fun x => un (σ n) x - v x)) atTop (𝓝 0) := by
  dsimp only
  let H : Set (Space d) := {x | 0 < inner ℝ x nu}
  have hHopen : IsOpen H :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  let Omega : ℕ → Set (Space d) := fun _ => H
  let rn : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
  have hrn : Tendsto rn atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hpos (n : ℕ) : 0 < rn n := by dsimp only [rn]; positivity
  have hgrowth : ∀ n x, |un n x| ≤ C * (1 + ‖x‖) ^ s := by
    intro n
    exact nhpc_holder_growth hs0 hC (un n) (hzero n 0 (by simp)) (hholder n)
  have hinterior : ∀ Q : Set (Space d), IsCompact Q →
      Q ⊆ {x | 0 < inner ℝ x nu} → ∀ᶠ n : ℕ in atTop, Q ⊆ Omega n := by
    intro Q hQ hQH
    exact Filter.Eventually.of_forall (fun _ => hQH)
  have hexterior : ∀ x : Space d, inner ℝ x nu < 0 →
      ∀ᶠ n : ℕ in atTop, x ∉ Omega n := by
    intro x hx
    exact Filter.Eventually.of_forall (fun _ => not_lt_of_ge hx.le)
  have hzeroPhysical : ∀ n x, x ∈ ball (0 : Space d) (rn n) \ Omega n →
      un n x = 0 := by
    intro n x hx
    exact hzero n x (le_of_not_gt hx.2)
  have heqPhysical : ∀ n, ∀ p : HsZero d s (Omega n ∩ ball (0 : Space d) (rn n)),
      energyForm (fun _ : ℝ => Kn n) 0 (un n) (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro n
    exact nhpc_swap_halfball_equation (fun _ : ℝ => Kn n) (un n) H (rn n)
      (heq n (rn n) (hpos n))
  have hholderLocal : ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |un n x - un n y| ≤ A * ‖x - y‖ ^ s := by
    intro R hR
    refine ⟨C, hC, Filter.Eventually.of_forall ?_⟩
    intro n x hx y hy
    simpa only [dist_eq_norm] using hholder n x y
  have hsubcritical : s < 2 * s := by linarith only [hs0]
  obtain ⟨σ, Kinf, v, hσ, hKinf, htransInf, hweak, hOp, hvcont,
      hvzero, hvGrowth, hvtail, hvlocal, hveq, hlocalConv, hweighted⟩ :=
    exists_natural_growing_domain_profile_kernel_subsequence
      hd hs0 hs1 hlower hupper nu hnu Kn hK htrans Omega (fun _ => hHopen)
      rn hrn hinterior hexterior un hcont hlocal hzeroPhysical heqPhysical
      s hs0 hholderLocal s C hs0.le hsubcritical hC hgrowth
  have hpoint (x : Space d) : Tendsto (fun n => un (σ n) x) atTop (𝓝 (v x)) :=
    (hlocalConv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have hvnonneg : ∀ x, 0 ≤ v x := by
    intro x
    exact ge_of_tendsto (hpoint x)
      (Filter.Eventually.of_forall (fun n => hnonneg (σ n) x))
  have hvnormalized : v nu = 1 := by
    have hseq : (fun n => un (σ n) nu) = (fun _ : ℕ => (1 : ℝ)) :=
      funext (fun n => hnormalized (σ n))
    have hp := hpoint nu
    rw [hseq] at hp
    exact tendsto_nhds_unique hp tendsto_const_nhds
  have hvholder : ∀ x y, |v x - v y| ≤ C * (dist x y) ^ s := by
    intro x y
    exact le_of_tendsto ((hpoint x).sub (hpoint y)).abs
      (Filter.Eventually.of_forall (fun n => hholder (σ n) x y))
  have hveqSwap : ∀ R, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x nu} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => Kinf) 0 v (Hs.toL2 s (p : Hs d s)) = 0 :=
    fun R hR => nhpc_swap_halfball_equation (fun _ : ℝ => Kinf) v _ R (hveq R hR)
  obtain ⟨cbar, Cbar, hcbar, hCbar, hfactory⟩ :=
    exists_normalized_unique_natural_normal_barrier_uniform_dimension hs0 hs1 hlower hupper
  obtain ⟨b, hB⟩ := hfactory d hd Kinf hKinf htransInf nu hnu
  rcases hB with ⟨hBc, hBn, hBz, hBm, hBp, hBh, hBt, hBl, hBe, hBnu, hUnique⟩
  have hident : v = (fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))) :=
    hUnique v hvcont hvnonneg hvzero hvlocal hvtail hveqSwap hvnormalized
  exact ⟨σ, Kinf, v, b, hσ, hKinf, htransInf, hweak, hOp, hvcont,
    hvnonneg, hvzero, hvnormalized, hvholder, hvtail, hvlocal, hveq,
    (fun x => congrFun hident x), hlocalConv, hweighted⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
