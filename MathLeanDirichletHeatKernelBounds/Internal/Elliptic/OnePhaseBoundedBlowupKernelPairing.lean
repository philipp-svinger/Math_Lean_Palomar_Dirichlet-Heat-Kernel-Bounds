/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedBlowupLocalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalUniformKernelEnergyConvergence

/-! A single subsequence of actual bounded finite-interaction minima has local
compactness and buffered-ball kernel pairings with one limiting profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- The actual bounded one-phase minimum blow-up family has one subsequence
for its continuous profile limit and for all buffered-ball kernel pairings. -/
theorem onePhase_bounded_minimizer_blowup_kernel_pairing_subsequence_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
        ∀ (D : ℕ → Set (Space d)),
          (∀ n, IsOpen (D n)) →
          (∀ n, Bornology.IsBounded (D n)) →
          (∀ n, closedBall (0 : Space d) 1 ⊆ D n) →
          ∀ (u : ∀ n, InteractionLift d s (D n)),
            (∀ n, ∀ z : InteractionLift d s (D n),
              (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict (D n)ᶜ]
                (u n : Space d → ℝ) →
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ => K n) 0 (u n) (u n) q) +
                  M * (volume (D n ∩ {x | 0 < u n x})).toReal ≤
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ => K n) 0 z z q) +
                  M * (volume (D n ∩ {x | 0 < z x})).toReal) →
            (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
            (∀ n, ContinuousOn (u n : Space d → ℝ) (D n)) →
            (∀ n, u n 0 = 0) →
            ∀ (R : ℕ → ℝ) (hR : ∀ n, 0 < R n),
              Tendsto R atTop (𝓝 0) →
              ∃ v : Space d → ℝ, Continuous v ∧
                weightedTailNorm s v < ⊤ ∧
                v 0 = 0 ∧
                (∀ x, 0 ≤ v x) ∧
                (∀ x, |v x| ≤ A * ‖x‖ ^ s) ∧
                ∃ σ : ℕ → ℕ, StrictMono σ ∧
                  ∃ Kinf : Space d → Space d → ℝ≥0∞,
                    IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
                    (∀ x y a, Kinf (x + a) (y + a) = Kinf x y) ∧
                    TendstoLocallyUniformly
                      (fun n x => (R (σ n)^s)⁻¹ *
                        u (σ n) (R (σ n) • x)) v atTop ∧
                    (∀ Q : Set (Space d), IsCompact Q →
                      TendstoUniformlyOn
                        (fun n x => (R (σ n)^s)⁻¹ *
                          u (σ n) (R (σ n) • x))
                        v atTop Q) ∧
                    Tendsto (fun n => weightedTailNorm s
                      (fun x => (R (σ n)^s)⁻¹ *
                        u (σ n) (R (σ n) • x) - v x))
                      atTop (𝓝 0) ∧
                    (∀ L : ℝ, 0 < L →
                      MemLocalEnergy s (ball (0 : Space d) L)
                        (ball (0 : Space d) L) v ∧
                      (fractionalEnergy s (ball (0 : Space d) L)
                        (ball (0 : Space d) L) v).toReal ≤ A * L ^ d) ∧
                    (∀ L : ℝ, 0 < L →
                      ∀ᶠ n : ℕ in atTop,
                        fractionalEnergy s (ball (0 : Space d) L)
                            (ball (0 : Space d) L)
                            (fun x => (R (σ n)^s)⁻¹ *
                              u (σ n) (R (σ n) • x)) < ⊤ ∧
                          (fractionalEnergy s (ball (0 : Space d) L)
                            (ball (0 : Space d) L)
                            (fun x => (R (σ n)^s)⁻¹ *
                              u (σ n) (R (σ n) • x))).toReal ≤ A * L ^ d) ∧
                    (∀ L : ℝ, 0 < L →
                      MemLocalEnergy s (ball (0 : Space d) L)
                        (ball (0 : Space d) (2 * L)) v ∧
                      ∀ w : Space d → ℝ, MemHs s w →
                        (∀ᵐ x ∂(volume : Measure (Space d)).restrict
                          (ball (0 : Space d) L)ᶜ, w x = 0) →
                        Tendsto
                          (fun n => energyForm
                            (rescaleKernel (fun _ : ℝ => K (σ n)) s 0
                              (0 : Space d) (R (σ n)) (hR (σ n))
                              (LinearIsometryEquiv.refl ℝ (Space d)))
                            0
                            (fun x : Space d => (R (σ n)^s)⁻¹ *
                              u (σ n) (R (σ n) • x)) w)
                          atTop
                          (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 v w))) := by
  classical
  obtain ⟨A, hA, hfactory⟩ :=
    onePhase_bounded_minimizer_blowup_localEnergy_subsequence_exists
      hd hs hs1 hlower hupper M hM
  refine ⟨A, hA, ?_⟩
  intro K hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous hzero R hR hRzero
  obtain ⟨v, hvcontinuous, hvtail, hvzero, hvnonneg, hvgrowth,
      sigma0, hsigma0, hlocal, hcompact, hweighted, hpre, hlimit⟩ :=
    hfactory K hK htrans D hDopen hDbounded hDunit u hminimum hrange
      hcontinuous hzero R hR hRzero
  let f : ℕ → Space d → ℝ := fun n x =>
    (R (sigma0 n)^s)⁻¹ * u (sigma0 n) (R (sigma0 n) • x)
  let O : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.refl ℝ (Space d)
  let Khat : ℕ → Space d → Space d → ℝ≥0∞ := fun n x y =>
    rescaleKernel (fun _ : ℝ => K (sigma0 n)) s 0
      (0 : Space d) (R (sigma0 n)) (hR (sigma0 n)) O 0 x y
  have hKhatEq (n : ℕ) :
      (fun _ : ℝ => Khat n) =
        rescaleKernel (fun _ : ℝ => K (sigma0 n)) s 0
          (0 : Space d) (R (sigma0 n)) (hR (sigma0 n)) O := by
    funext t x y
    rfl
  have hKhat : ∀ n,
      IsEllipticKernel s lower upper (fun _ : ℝ => Khat n) := by
    intro n
    rw [hKhatEq n]
    exact MathLeanDirichletHeatKernelBounds.Internal.IsEllipticKernel.rescale
      (hK (sigma0 n)) 0 (0 : Space d) (R (sigma0 n))
        (hR (sigma0 n)) O
  have htranshat : ∀ (n : ℕ) (x y a : Space d),
      Khat n (x + a) (y + a) = Khat n x y := by
    intro n x y a
    simp only [Khat, rescaleKernel, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq]
    have hx : (0 : Space d) + R (sigma0 n) • (x + a) =
        ((0 : Space d) + R (sigma0 n) • x) + R (sigma0 n) • a := by
      simp only [smul_add, add_assoc]
    have hy : (0 : Space d) + R (sigma0 n) • (y + a) =
        ((0 : Space d) + R (sigma0 n) • y) + R (sigma0 n) • a := by
      simp only [smul_add, add_assoc]
    rw [hx, hy, htrans (sigma0 n)
      ((0 : Space d) + R (sigma0 n) • x)
      ((0 : Space d) + R (sigma0 n) • y)
      (R (sigma0 n) • a)]
  obtain ⟨tau, Kinf, htau, hKinf, htransInf, hkernelPairings⟩ :=
    exists_ellipticKernel_locally_uniform_energy_subsequence
      hd hs hs1 hlower hupper Khat hKhat htranshat
  have hglobalMeas (n : ℕ) :
      AEMeasurable (u (sigma0 n) : Space d → ℝ)
        (volume : Measure (Space d)) := by
    simpa only [Measure.restrict_univ] using
      (u (sigma0 n)).localEnergy.1
  have hmeas (n : ℕ) :
      AEMeasurable (f n) (volume : Measure (Space d)) := by
    let S := spatialAffine (0 : Space d) (R (sigma0 n)) (hR (sigma0 n)) O
    have hq : QuasiMeasurePreserving S
        (volume : Measure (Space d)) volume := by
      refine ⟨S.continuous.measurable.aemeasurable, ?_⟩
      change Measure.map (spatialAffine (0 : Space d) (R (sigma0 n))
        (hR (sigma0 n)) O) volume ≪ volume
      rw [spatialAffine_map_volume]
      exact Measure.smul_absolutelyContinuous
    simpa only [f, S, O, Function.comp_def, spatialAffine_apply, zero_add,
      LinearIsometryEquiv.coe_refl, id_eq, Pi.mul_def] using
      (aemeasurable_const.mul
        ((hglobalMeas n).comp_quasiMeasurePreserving hq))
  have hregional (L : ℝ) (hL : 0 < L) :
      ∃ B : ℝ≥0∞, B < ⊤ ∧
        ∀ᶠ n : ℕ in atTop,
          fractionalEnergy s (ball (0 : Space d) L)
            (ball (0 : Space d) L) (f n) ≤ B := by
    refine ⟨ENNReal.ofReal (A * L ^ d), ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards [hpre L hL] with n hn
    calc
      fractionalEnergy s (ball (0 : Space d) L)
          (ball (0 : Space d) L) (f n) =
        ENNReal.ofReal
          ((fractionalEnergy s (ball (0 : Space d) L)
            (ball (0 : Space d) L) (f n)).toReal) :=
        (ENNReal.ofReal_toReal (ne_of_lt hn.1)).symm
      _ ≤ ENNReal.ofReal (A * L ^ d) := ENNReal.ofReal_le_ofReal hn.2
  have hpairing :=
    hkernelPairings f v hmeas hvcontinuous hvtail hlocal hweighted hregional
  let sigma : ℕ → ℕ := fun n => sigma0 (tau n)
  have hsigma : StrictMono sigma := hsigma0.comp htau
  have hcompactFinal : ∀ Q : Set (Space d), IsCompact Q →
      TendstoUniformlyOn (fun n x => f (tau n) x) v atTop Q := by
    intro Q hQ
    exact (hcompact Q hQ).seq_tendstoUniformlyOn tau htau.tendsto_atTop
  have hlocalFinal :
      TendstoLocallyUniformly (fun n x => f (tau n) x) v atTop :=
    tendstoLocallyUniformly_iff_forall_isCompact.mpr hcompactFinal
  have hweightedFinal : Tendsto (fun n => weightedTailNorm s
      (fun x => f (tau n) x - v x)) atTop (𝓝 0) :=
    hweighted.comp htau.tendsto_atTop
  refine ⟨v, hvcontinuous, hvtail, hvzero, hvnonneg, hvgrowth,
    sigma, hsigma, Kinf, hKinf, htransInf, ?_, ?_, ?_, hlimit, ?_, ?_⟩
  · simpa only [sigma, f] using hlocalFinal
  · simpa only [sigma, f] using hcompactFinal
  · simpa only [sigma, f] using hweightedFinal
  · intro L hL
    simpa only [sigma] using htau.tendsto_atTop.eventually (hpre L hL)
  · intro L hL
    simpa only [sigma, f, O, hKhatEq] using hpairing L hL

end MathLeanDirichletHeatKernelBounds.Internal
