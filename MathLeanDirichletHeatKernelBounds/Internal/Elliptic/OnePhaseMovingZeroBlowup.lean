/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedRecentering
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedBlowupKernelPairing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Assemble the bounded fixed-origin blow-up theorem with actual moving-zero
recentering. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- A single subsequence for bounded actual minima recentered at moving zeros.
The amplitude and kernel pairing use the literal nested spatial rescaling. -/
theorem exists_onePhase_bounded_moving_zero_blowup_subsequence
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧
      let hhalf : 0 < (1 / 2 : ℝ) := by norm_num
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n)) →
        (∀ n x z b, K n (x + b) (z + b) = K n x z) →
        ∀ (D : ℕ → Set (Space d)),
          (∀ n, IsOpen (D n)) →
          (∀ n, Bornology.IsBounded (D n)) →
          (∀ n, Metric.closedBall (0 : Space d) 1 ⊆ D n) →
          ∀ (u : ∀ n, InteractionLift d s (D n)),
            (∀ n, ∀ z : InteractionLift d s (D n),
              (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict (D n)ᶜ]
                (u n : Space d → ℝ) →
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K n) 0
                  (u n : Space d → ℝ) (u n : Space d → ℝ) q) +
                  M * (volume (D n ∩ {x | 0 < (u n : Space d → ℝ) x})).toReal ≤
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K n) 0
                  (z : Space d → ℝ) (z : Space d → ℝ) q) +
                  M * (volume (D n ∩ {x | 0 < (z : Space d → ℝ) x})).toReal) →
            (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
            (∀ n, ContinuousOn (u n : Space d → ℝ) (D n)) →
            ∀ (y : ℕ → Space d),
              (∀ n, y n ∈ Metric.ball (0 : Space d) (1 / 8 : ℝ)) →
              (∀ n, (u n : Space d → ℝ) (y n) = 0) →
              ∀ (r : ℕ → ℝ),
                (hr : ∀ n, 0 < r n) →
                (hrzero : Tendsto r atTop (𝓝 0)) →
                let hR : ∀ n, 0 < 2 * r n :=
                  fun n => mul_pos (by norm_num) (hr n)
                ∃ V : Space d → ℝ,
                  Continuous V ∧
                  weightedTailNorm s V < ⊤ ∧
                  V 0 = 0 ∧
                  (∀ x, 0 ≤ V x) ∧
                  (∀ x, |V x| ≤ A * ‖x‖ ^ s) ∧
                  ∃ σ : ℕ → ℕ, StrictMono σ ∧
                    ∃ Kinf : Space d → Space d → ℝ≥0∞,
                      IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
                      (∀ x z b, Kinf (x + b) (z + b) = Kinf x z) ∧
                      TendstoLocallyUniformly
                        (fun n x => ((2 * r (σ n)) ^ s)⁻¹ *
                          (u (σ n) : Space d → ℝ)
                            (y (σ n) + r (σ n) • x)) V atTop ∧
                      (∀ Q : Set (Space d), IsCompact Q →
                        TendstoUniformlyOn
                          (fun n x => ((2 * r (σ n)) ^ s)⁻¹ *
                            (u (σ n) : Space d → ℝ)
                              (y (σ n) + r (σ n) • x)) V atTop Q) ∧
                      Tendsto (fun n => weightedTailNorm s
                        (fun x => ((2 * r (σ n)) ^ s)⁻¹ *
                          (u (σ n) : Space d → ℝ)
                            (y (σ n) + r (σ n) • x) - V x))
                        atTop (𝓝 0) ∧
                      (∀ L : ℝ, 0 < L →
                        MemLocalEnergy s (Metric.ball (0 : Space d) L)
                          (Metric.ball (0 : Space d) L) V ∧
                        (fractionalEnergy s (Metric.ball (0 : Space d) L)
                          (Metric.ball (0 : Space d) L) V).toReal ≤ A * L ^ d) ∧
                      (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop,
                        fractionalEnergy s (Metric.ball (0 : Space d) L)
                          (Metric.ball (0 : Space d) L)
                          (fun x => ((2 * r (σ n)) ^ s)⁻¹ *
                            (u (σ n) : Space d → ℝ)
                              (y (σ n) + r (σ n) • x)) < ⊤ ∧
                        (fractionalEnergy s (Metric.ball (0 : Space d) L)
                          (Metric.ball (0 : Space d) L)
                          (fun x => ((2 * r (σ n)) ^ s)⁻¹ *
                            (u (σ n) : Space d → ℝ)
                              (y (σ n) + r (σ n) • x))).toReal ≤ A * L ^ d) ∧
                      (∀ L : ℝ, 0 < L →
                        MemLocalEnergy s (Metric.ball (0 : Space d) L)
                          (Metric.ball (0 : Space d) (2 * L)) V ∧
                        ∀ w : Space d → ℝ, MemHs s w →
                          (∀ᵐ x ∂(volume : Measure (Space d)).restrict
                            (Metric.ball (0 : Space d) L)ᶜ, w x = 0) →
                          Tendsto
                            (fun n => energyForm
                              (rescaleKernel
                                (rescaleKernel (fun _ : ℝ => K (σ n)) s 0
                                  (y (σ n)) (1 / 2 : ℝ) hhalf
                                  (LinearIsometryEquiv.refl ℝ (Space d)))
                                s 0 (0 : Space d) (2 * r (σ n)) (hR (σ n))
                                (LinearIsometryEquiv.refl ℝ (Space d)))
                              0
                              (fun x => ((2 * r (σ n)) ^ s)⁻¹ *
                                (u (σ n) : Space d → ℝ)
                                  (y (σ n) + r (σ n) • x)) w)
                            atTop (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 V w))) := by
  classical
  have hMhat : 0 ≤ M * (1 / 2 : ℝ) ^ (2 * s) :=
    mul_nonneg hM
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) _)
  obtain ⟨A, hA, hfactory⟩ :=
    onePhase_bounded_minimizer_blowup_kernel_pairing_subsequence_exists
      hd hs hs1 hlower hupper (M * (1 / 2 : ℝ) ^ (2 * s)) hMhat
  refine ⟨A, hA, ?_⟩
  let hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  dsimp only
  intro K hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous y hy hzero r hr hrzero
  let hR : ∀ n, 0 < 2 * r n :=
    fun n => mul_pos (by norm_num) (hr n)
  let O : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.refl ℝ (Space d)
  let S : ℕ → Space d ≃ₜ Space d := fun n =>
    spatialAffine (y n) (1 / 2 : ℝ) hhalf O
  let Dhat : ℕ → Set (Space d) := fun n => S n ⁻¹' D n
  let Khat : ℕ → Kernel d := fun n =>
    rescaleKernel (fun _ : ℝ => K n) s 0 (y n) (1 / 2 : ℝ) hhalf O
  let K1 : ℕ → Space d → Space d → ℝ≥0∞ := fun n x z => Khat n 0 x z
  have hrec (n : ℕ) :=
    exists_onePhase_bounded_recentered_minimum
      hd hs hlower hupper (K n) (hK n) (htrans n)
      (D n) (hDopen n) (hDbounded n) (hDunit n) M hM (u n)
      (hminimum n) (hrange n) (hcontinuous n) (y n) (hy n) (hzero n)
  have hDhatOpen (n : ℕ) := (hrec n).1
  have hDhatBounded (n : ℕ) := (hrec n).2.1
  have hDhatUnit (n : ℕ) := (hrec n).2.2.1
  have hKhatElliptic (n : ℕ) := (hrec n).2.2.2.1
  have hvexists (n : ℕ) := (hrec n).2.2.2.2.2.2.2
  let v : ∀ n, InteractionLift d s (Dhat n) :=
    fun n => Classical.choose (hvexists n)
  have hvdata (n : ℕ) := Classical.choose_spec (hvexists n)
  have hvraw (n : ℕ) : ∀ x : Space d,
      (v n : Space d → ℝ) x =
        (u n : Space d → ℝ) (y n + (1 / 2 : ℝ) • x) :=
    (hvdata n).1
  have hvrange (n : ℕ) : ∀ x : Space d, 0 ≤ v n x ∧ v n x ≤ 1 :=
    (hvdata n).2.1
  have hvcontinuous (n : ℕ) :
      ContinuousOn (v n : Space d → ℝ) (Dhat n) := (hvdata n).2.2.1
  have hvzero (n : ℕ) : (v n : Space d → ℝ) 0 = 0 :=
    (hvdata n).2.2.2.1
  have hvminimum (n : ℕ) := (hvdata n).2.2.2.2
  have hKhatStaticEq (n : ℕ) : Khat n = (fun _ : ℝ => K1 n) := by
    funext t x z
    exact (hrec n).2.2.2.2.1 t x z
  have hK1Elliptic (n : ℕ) :
      IsEllipticKernel s lower upper (fun _ : ℝ => K1 n) := by
    rw [← hKhatStaticEq n]
    exact hKhatElliptic n
  have hK1Translation (n : ℕ) :
      ∀ x z b : Space d, K1 n (x + b) (z + b) = K1 n x z := by
    intro x z b
    exact (hrec n).2.2.2.2.2.1 0 x z b
  have hminimumHat (n : ℕ) :
      ∀ z : InteractionLift d s (Dhat n),
        (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict (Dhat n)ᶜ]
          (v n : Space d → ℝ) →
        (∫ q in ((Dhat n)ᶜ ×ˢ (Dhat n)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K1 n) 0
            (v n : Space d → ℝ) (v n : Space d → ℝ) q) +
            (M * (1 / 2 : ℝ) ^ (2 * s)) *
              (volume (Dhat n ∩ {x | 0 < (v n : Space d → ℝ) x})).toReal ≤
        (∫ q in ((Dhat n)ᶜ ×ˢ (Dhat n)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K1 n) 0
            (z : Space d → ℝ) (z : Space d → ℝ) q) +
            (M * (1 / 2 : ℝ) ^ (2 * s)) *
              (volume (Dhat n ∩ {x | 0 < (z : Space d → ℝ) x})).toReal := by
    intro z hz
    rw [← hKhatStaticEq n]
    exact hvminimum n z hz
  let R : ℕ → ℝ := fun n => 2 * r n
  have hRzero : Tendsto R atTop (𝓝 0) := by
    simpa only [R, mul_zero] using (tendsto_const_nhds.mul hrzero)
  obtain ⟨V, hVcontinuous, hVtail, hVzero, hVnonnegative, hVgrowth,
      σ, hσ, Kinf, hKinf, hKinfTranslation, hlocal, hcompact, hweighted,
      hlimit, hpre, hpairings⟩ :=
    hfactory (fun n => K1 n) hK1Elliptic hK1Translation Dhat
      hDhatOpen hDhatBounded hDhatUnit v hminimumHat hvrange hvcontinuous
      hvzero R hR hRzero
  have hscale (n : ℕ) (x : Space d) :
      (1 / 2 : ℝ) • ((2 * r n) • x) = r n • x := by
    rw [smul_smul, show (1 / 2 : ℝ) * (2 * r n) = r n by ring]
  have hprofile (n : ℕ) (x : Space d) :
      ((2 * r (σ n)) ^ s)⁻¹ * (v (σ n) : Space d → ℝ)
          ((2 * r (σ n)) • x) =
        ((2 * r (σ n)) ^ s)⁻¹ * (u (σ n) : Space d → ℝ)
          (y (σ n) + r (σ n) • x) := by
    rw [hvraw (σ n) ((2 * r (σ n)) • x), hscale (σ n) x]
  refine ⟨V, hVcontinuous, hVtail, hVzero, hVnonnegative, hVgrowth,
    σ, hσ, Kinf, hKinf, hKinfTranslation,
    ?_, ?_, ?_, hlimit, ?_, ?_⟩
  · simpa only [R, hprofile] using hlocal
  · simpa only [R, hprofile] using hcompact
  · simpa only [R, hprofile] using hweighted
  · intro L hL
    simpa only [R, hprofile] using hpre L hL
  · intro L hL
    obtain ⟨hbuffered, hpair⟩ := hpairings L hL
    refine ⟨hbuffered, ?_⟩
    intro w hw hwsupport
    simpa only [R, hprofile, ← hKhatStaticEq, Khat, O] using hpair w hw hwsupport

end MathLeanDirichletHeatKernelBounds.Internal
