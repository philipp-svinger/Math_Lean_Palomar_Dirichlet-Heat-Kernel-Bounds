/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalEventualHalfspaceKernelStability
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm

/-! Growing-domain cap equations recover the eventual smooth halfspace tests
needed by the actual kernel subsequence stability producer. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace ContDiff

variable {d : ℕ}

/-- Compact interior capture and expanding cap radii turn the actual
prelimit zero-exterior equations into the eventual smooth tests used by the
kernel stability producer. The full joint producer conclusion is retained. -/
theorem exists_natural_growing_domain_weak_kernel_limit
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (Omega : ℕ → Set (Space d)) (hOmega : ∀ n, IsOpen (Omega n))
    (rn : ℕ → ℝ) (hrn : Tendsto rn atTop atTop)
    (hcapture : ∀ Q : Set (Space d), IsCompact Q →
      Q ⊆ {x : Space d | 0 < inner ℝ x nu} →
      ∀ᶠ n in atTop, Q ⊆ Omega n)
    (un : ℕ → Space d → ℝ)
    (hcont : ∀ n, Continuous (un n))
    (hlocal : ∀ n R, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) (un n))
    (htail : ∀ n, weightedTailNorm s (un n) < ⊤)
    (hcapEquation : ∀ n,
      ∀ p : HsZero d s (Omega n ∩ ball (0 : Space d) (rn n)),
        energyForm (fun _ : ℝ => Kn n) 0 (un n)
          (Hs.toL2 s (p : Hs d s)) = 0)
    (u : Space d → ℝ) (hucont : Continuous u)
    (hulocal : ∀ R, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u)
    (hutail : weightedTailNorm s u < ⊤)
    (hstrong : Tendsto
      (fun n => weightedTailNorm s (fun x => un n x - u x)) atTop (𝓝 0)) :
    let ν : Measure (Space d) := (volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      (∀ (g : Space d → ℝ), MemLp g 2 ν →
        (∀ n, Integrable (fun h =>
          g h * ((Kn n 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) ν) ∧
        Integrable (fun h =>
          g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) ν ∧
        Tendsto (fun n => ∫ h,
          g h * ((Kn (σ n) 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂ν)
          atTop (𝓝 (∫ h,
            g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂ν))) ∧
      (∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ x : Space d,
          (∀ n, Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn n 0 h).toReal) volume) ∧
          Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal) volume ∧
          Tendsto (fun n => ∫ h,
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal)
            atTop (𝓝 (∫ h,
              (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal))) ∧
      ∀ R, 0 < R →
        ∀ p : HsZero d s (ball (0 : Space d) R ∩
          {x : Space d | 0 < inner ℝ x nu}),
          energyForm (fun _ : ℝ => Kinf) 0 u
            (Hs.toL2 s (p : Hs d s)) = 0 := by
  have heventualSmooth : ∀ φ : Space d → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ {x : Space d | 0 < inner ℝ x nu} →
      ∀ᶠ n in atTop,
        energyForm (fun _ : ℝ => Kn n) 0 (un n) φ = 0 := by
    intro φ hφ hcompact hpositive
    have htsupportCompact : IsCompact (tsupport φ) := hcompact
    obtain ⟨R0, hR0, htsupportBall0⟩ :=
      hcompact.isBounded.subset_ball_lt 1 (0 : Space d)
    let R : ℝ := R0 + 1
    have hR : 0 < R := by dsimp [R]; linarith
    have htsupportBall : tsupport φ ⊆ ball (0 : Space d) R := by
      exact htsupportBall0.trans (Metric.ball_subset_ball (by dsimp [R]; linarith))
    have hOmegaEventually := hcapture (tsupport φ) htsupportCompact hpositive
    have hradiusEventually : ∀ᶠ n in atTop, R ≤ rn n :=
      hrn.eventually (Filter.eventually_ge_atTop R)
    filter_upwards [hOmegaEventually.and hradiusEventually] with n hn
    rcases hn with ⟨hcaptured, hlargeRadius⟩
    have hcap : tsupport φ ⊆ Omega n ∩ ball (0 : Space d) (rn n) := by
      intro x hx
      refine ⟨hcaptured hx, ?_⟩
      exact (Metric.ball_subset_ball hlargeRadius) (htsupportBall hx)
    let D : Set (Space d) := Omega n ∩ ball (0 : Space d) (rn n)
    have hDmeas : MeasurableSet D := (hOmega n).measurableSet.inter measurableSet_ball
    have hmem : MemHs s φ := memHs_of_contDiff_compact hd hs0 hs1 φ hφ hcompact
    have hzero : φ =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
      filter_upwards [ae_restrict_mem hDmeas.compl] with x hx
      change φ x = 0
      by_contra hne
      have hts := subset_tsupport φ (Function.mem_support.mpr hne)
      exact hx (hcap hts)
    let p : HsZero d s D := HsZero.ofMemHs s D φ hmem hzero
    have hpRep :
        (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume] φ := by
      change Hs.toL2 s (Hs.ofMemHs s φ hmem) =ᵐ[volume] φ
      exact Hs.ofMemHs_ae s φ hmem
    have hcapEquation := hcapEquation n p
    have hformRep := energyForm_congr_ae (fun _ : ℝ => Kn n) 0
      (EventuallyEq.rfl : un n =ᵐ[volume] un n) hpRep.symm
    exact hformRep.trans hcapEquation
  exact exists_natural_halfspace_kernel_limit_of_eventual_smooth_equations
    hd hs0 hs1 hlower hupper nu hnu Kn hK htrans un hcont hlocal htail
    heventualSmooth u hucont hulocal hutail hstrong

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
