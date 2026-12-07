/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelOperatorConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelOperatorDecay
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalSmoothKernelIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedPairingConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.HalfspaceCompactHsSmoothDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Stability of the actual homogeneous halfspace weak equation under kernel
subsequence compactness and strong weighted-tail convergence of the profiles.
The natural regional-energy carrier of the limit is an explicit input. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology InnerProductSpace ContDiff

private theorem nhesk_ball_buffer
    {d : ℕ} {s : ℝ} (f : Space d → ℝ)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (R : ℝ) (hR : 0 < R) :
    MemLocalEnergy s (ball (0 : Space d) R) (ball 0 (R + 1)) f ∧
      closure (ball (0 : Space d) R) ⊆ ball 0 (R + 1) ∧
      ∀ x ∈ ball (0 : Space d) R, ∀ y ∈ (ball (0 : Space d) (R + 1))ᶜ,
        (1 : ℝ) ≤ ‖x - y‖ := by
  have hsub : ball (0 : Space d) R ⊆ ball 0 (R + 1) := ball_subset_ball (by linarith)
  have hbig := hl (R + 1) (by linarith only [hR])
  refine ⟨⟨hbig.1, hbig.2.1.mono_measure (Measure.restrict_mono_set volume hsub),
    (fractionalEnergy_mono s f hsub (Subset.rfl)).trans_lt hbig.2.2⟩, ?_, ?_⟩
  · intro x hx
    have hh := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    exact mem_ball.mpr (lt_of_le_of_lt hh (by linarith))
  · intro x hx y hy
    have hxnorm : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    have hynorm : R + 1 ≤ ‖y‖ := by
      apply le_of_not_gt
      intro hh
      exact hy (mem_ball.mpr (by simpa only [dist_zero_right] using hh))
    have ht := norm_add_le (y - x) x
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using ht
    linarith only [hxnorm, hynorm, htri]

private theorem nhesk_natural_smooth_identity
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (ht : weightedTailNorm s f < ⊤)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcompact : HasCompactSupport φ) :
    Integrable (fun x => f x * (∫ h : Space d,
      (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)) volume ∧
      2 * energyForm (fun _ : ℝ => K0) 0 f φ =
        ∫ x : Space d, f x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) := by
  obtain ⟨R, hR, hsupport⟩ := hcompact.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
  obtain ⟨hlocal, hclosure, hsep⟩ := nhesk_ball_buffer f hl R hR
  exact local_energy_smooth_kernel_identity hd hs0 hs1 hlower hupper
    (ball (0 : Space d) R) (ball 0 (R + 1)) isBounded_ball measurableSet_ball
    measurableSet_ball hclosure 1 zero_lt_one hsep K0 hK htrans f φ hlocal
    hc.measurable.aemeasurable.restrict ht hφ hcompact ((subset_tsupport φ).trans hsupport)

private theorem nhesk_signed_hs_extension
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f)
    (ht : weightedTailNorm s f < ⊤)
    (he : ∀ φ : Space d → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ {x : Space d | 0 < inner ℝ x nu} → energyForm (fun _ : ℝ => K0) 0 f φ = 0) :
    ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 f (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro R hR p
  let D : Set (Space d) := ball 0 (R + 4)
  let U : Set (Space d) := ball 0 (R + 5)
  obtain ⟨hlocal, hclosure, hsep⟩ := nhesk_ball_buffer f hl (R + 4) (by linarith only [hR])
  have hlocalDU : MemLocalEnergy s D U f := by
    simpa only [D, U, show R + 4 + 1 = R + 5 by ring] using hlocal
  have hclosureDU : closure D ⊆ U := by
    simpa only [D, U, show R + 4 + 1 = R + 5 by ring] using hclosure
  have hsepDU : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    simpa only [D, U, show R + 4 + 1 = R + 5 by ring] using hsep
  let v : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hv : MemHs s v := Hs.memHs_rep s (p : Hs d s)
  have hgraph : Hs.ofMemHs s v hv = (p : Hs d s) :=
    (Hs.ofMemHs_eq_iff s v hv (p : Hs d s)).2 EventuallyEq.rfl
  obtain ⟨phi, hMem, hProps, hConv⟩ :=
    exists_halfspace_compact_smooth_hs_approximation hd hs0 hs1 nu hnu R hR p
  have htestConv : Tendsto (fun n => Hs.ofMemHs s (phi n) (hMem n)) atTop
      (𝓝 (Hs.ofMemHs s v hv)) := by simpa only [hgraph] using hConv
  have hcapD : ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu} ⊆ D := by
    intro x hx
    exact (ball_subset_ball (by linarith : R ≤ R + 4)) hx.1
  have hvzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0 := by
    simpa only [v, Pi.zero_apply] using
      (ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hcapD)
        (HsZero.exterior_ae_zero s _ p))
  have hphiD (n : ℕ) : tsupport (phi n) ⊆ D := by
    intro x hx
    exact (ball_subset_ball (by linarith : R + 3 ≤ R + 4)) ((hProps n).2.2 hx).1
  have hphiZero (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, phi n x = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet D).compl] with x hx
    by_contra hne
    exact hx (hphiD n (subset_tsupport (phi n) (Function.mem_support.mpr hne)))
  have hphiEq (n : ℕ) : energyForm (fun _ : ℝ => K0) 0 f (phi n) = 0 :=
    he (phi n) (hProps n).1 (hProps n).2.1 (fun x hx => ((hProps n).2.2 hx).2)
  have hpairConv := localEnergy_testPair_tendsto hd hs0 hK hlower hupper
    0 D U isBounded_ball measurableSet_ball measurableSet_ball hclosureDU 1 zero_lt_one hsepDU
    f hlocalDU hc.measurable.aemeasurable.restrict ht atTop phi v hMem hv hphiZero hvzero htestConv
  have hseqZero : (fun n => energyForm (fun _ : ℝ => K0) 0 f (phi n)) = (fun _ : ℕ => 0) :=
    funext hphiEq
  have hzeroConv : Tendsto (fun n => energyForm (fun _ : ℝ => K0) 0 f (phi n)) atTop (𝓝 0) := by
    rw [hseqZero]
    exact tendsto_const_nhds
  exact (tendsto_nhds_unique hzeroConv hpairConv).symm

/-- Eventual equations for every smooth compact interior halfspace test
suffice to preserve the full signed HsZero half-ball equation along one
kernel subsequence. The SAME witnesses retain both kernel convergence
relations. Regional local energy of the limit remains an explicit carrier
input; growing-domain geometry supplies the eventual prelimit equations. -/
theorem exists_natural_halfspace_kernel_limit_of_eventual_smooth_equations
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (un : ℕ → Space d → ℝ)
    (hcont : ∀ n, Continuous (un n))
    (hlocal : ∀ n R, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) (un n))
    (htail : ∀ n, weightedTailNorm s (un n) < ⊤)
    (heq : ∀ φ : Space d → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → tsupport φ ⊆ {x : Space d | 0 < inner ℝ x nu} →
        ∀ᶠ n in atTop, energyForm (fun _ : ℝ => Kn n) 0 (un n) φ = 0)
    (u : Space d → ℝ) (hucont : Continuous u)
    (hulocal : ∀ R, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u)
    (hutail : weightedTailNorm s u < ⊤)
    (hstrong : Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x)) atTop (𝓝 0)) :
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
        ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
          energyForm (fun _ : ℝ => Kinf) 0 u (Hs.toL2 s (p : Hs d s)) = 0 := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hweak⟩ :=
    exists_ellipticKernel_weak_subsequence hd hs0 hs1 hlower hupper Kn hK htrans
  have hOp : ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ x : Space d,
          (∀ n, Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn n 0 h).toReal) volume) ∧
          Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal) volume ∧
          Tendsto (fun n => ∫ h,
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal)
            atTop (𝓝 (∫ h,
              (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal)) := by
    intro φ hφ hcompact x
    have hq := smooth_compact_symmetric_second_difference_quotient_memLp
      hd hs0 hs1 φ hφ hcompact x
    obtain ⟨_, _, hconv⟩ := hweak _ hq
    have hpair (n : ℕ) := actual_smooth_symmetric_kernel_pairing hd hs0 hs1
      (Kn n) (hK n) hlower hupper φ hφ hcompact x
    have hpairInf := actual_smooth_symmetric_kernel_pairing hd hs0 hs1
      Kinf hKinf hlower hupper φ hφ hcompact x
    refine ⟨fun n => (hpair n).1, hpairInf.1, ?_⟩
    have hconv' := hconv.congr' (Filter.Eventually.of_forall fun n =>
      (hpair (σ n)).2.2.symm)
    rw [← hpairInf.2.2] at hconv'
    exact hconv'
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, hweak, hOp, ?_⟩
  apply nhesk_signed_hs_extension hd hs0 hs1 hlower hupper nu hnu
    Kinf hKinf u hucont hulocal hutail
  intro φ hφ hcompact hpositive
  let Fn : ℕ → Space d → ℝ := fun n x => ∫ h : Space d,
    (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal
  let F : Space d → ℝ := fun x => ∫ h : Space d,
    (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal
  obtain ⟨C, hC, hDecay⟩ := smooth_compact_kernel_operator_decay hd hs0 hs1
    (hlower.trans_le hupper) φ hφ hcompact
  have hnDecay (n : ℕ) := hDecay lower hlower hupper (Kn (σ n)) (hK (σ n))
  have hInfDecay := hDecay lower hlower hupper Kinf hKinf
  have hsubStrong : Tendsto (fun n => weightedTailNorm s (fun x => un (σ n) x - u x))
      atTop (𝓝 0) := hstrong.comp hσ.tendsto_atTop
  have hPairs := integral_mul_tendsto_of_weightedTailNorm_tendsto_zero s
    (fun n => un (σ n)) u Fn F
    (fun n => (hcont (σ n)).measurable.aemeasurable) hucont.measurable.aemeasurable
    (fun n => htail (σ n)) hutail hsubStrong
    (fun n => (hnDecay n).1.aemeasurable) hInfDecay.1.aemeasurable C hC
    (fun n x => ((hnDecay n).2 x).2) (fun x => (hInfDecay.2 x).2)
    (fun x => (hOp φ hφ hcompact x).2.2)
  have hIntZero : ∀ᶠ n in atTop, (∫ x, un (σ n) x * Fn n x) = 0 := by
    have hselected := hσ.tendsto_atTop.eventually (heq φ hφ hcompact hpositive)
    filter_upwards [hselected] with n hEzero
    have hId := nhesk_natural_smooth_identity hd hs0 hs1 hlower hupper
      (Kn (σ n)) (hK (σ n)) (htrans (σ n)) (un (σ n)) (hcont (σ n))
      (hlocal (σ n)) (htail (σ n)) φ hφ hcompact
    have hh : 2 * energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) φ =
        ∫ x, un (σ n) x * Fn n x := hId.2
    rw [hEzero, mul_zero] at hh
    exact hh.symm
  have hzeroConv : Tendsto (fun n => ∫ x, un (σ n) x * Fn n x) atTop (𝓝 (0 : ℝ)) := by
    have hzeroEq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop]
        (fun n => ∫ x, un (σ n) x * Fn n x) := by
      filter_upwards [hIntZero] with n hn
      exact hn.symm
    exact tendsto_const_nhds.congr' hzeroEq
  have hIntLimit : (∫ x, u x * F x) = 0 :=
    (tendsto_nhds_unique hzeroConv hPairs.2.2).symm
  have hIdInf := nhesk_natural_smooth_identity hd hs0 hs1 hlower hupper
    Kinf hKinf htransInf u hucont hulocal hutail φ hφ hcompact
  have htwo : 2 * energyForm (fun _ : ℝ => Kinf) 0 u φ = 0 := hIdInf.2.trans hIntLimit
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num : (2 : ℝ) ≠ 0)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
