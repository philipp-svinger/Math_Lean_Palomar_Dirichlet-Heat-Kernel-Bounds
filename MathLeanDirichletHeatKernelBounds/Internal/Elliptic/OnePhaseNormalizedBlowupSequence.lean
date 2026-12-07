/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBlowupMinimumData

/-! Assemble the pointwise one-phase blow-up normalization along an actual
sequence of continuous minima with diverging marked-point heights. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
open MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- Diverging positive heights of actual continuous one-phase minima produce
one aligned sequence of normalized profiles, rescaled static kernels, and
vanishing phase penalties. The constant is fixed before the original domains,
minimizers, kernels, penalty, and marked points are supplied. -/
theorem exists_onePhase_normalized_blowup_sequence
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ H : ℝ, 0 < H ∧
      ∀ (D : ℕ → Set (Space d))
        (_hDopen : ∀ n, IsOpen (D n))
        (_hDbounded : ∀ n, Bornology.IsBounded (D n))
        (_hunit : ∀ n,
          Metric.closedBall (0 : Space d) 1 ⊆ D n)
        (M : ℝ) (_hM : 0 ≤ M)
        (K : ℕ → Space d → Space d → ℝ≥0∞)
        (_hK : ∀ n,
          IsEllipticKernel s lambda Lambda (fun _ : ℝ => K n))
        (_htrans : ∀ (n : ℕ) (x y a : Space d),
          K n (x + a) (y + a) = K n x y)
        (u : ∀ n, Variational.InteractionLift d s (D n))
        (_hminimum : ∀ n,
          ∀ w : Variational.InteractionLift d s (D n),
            (w : Space d → ℝ) =ᵐ[volume.restrict (D n)ᶜ]
              (u n : Space d → ℝ) →
            (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K n) 0
                (u n : Space d → ℝ) (u n : Space d → ℝ) q) +
                M * (volume (D n ∩
                  {x | 0 < (u n : Space d → ℝ) x})).toReal ≤
            (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K n) 0
                (w : Space d → ℝ) (w : Space d → ℝ) q) +
                M * (volume (D n ∩
                  {x | 0 < (w : Space d → ℝ) x})).toReal)
        (_hu_cont : ∀ n,
          ContinuousOn (u n : Space d → ℝ)
            (Metric.closedBall (0 : Space d) 1))
        (_hu_nonneg : ∀ (n : ℕ) (q : Space d),
          0 ≤ (u n : Space d → ℝ) q)
        (_hu_zero : ∀ n, (u n : Space d → ℝ) 0 = 0)
        (p : ℕ → Space d)
        (_hp : ∀ n, p n ∈ Metric.ball (0 : Space d) (1 / 8 : ℝ))
        (_hp_pos : ∀ n, 0 < (u n : Space d → ℝ) (p n))
        (_hpoint_atTop : Tendsto
          (fun n => (u n : Space d → ℝ) (p n)) atTop atTop),
      ∃ (Kprime : ℕ → Space d → Space d → ℝ≥0∞)
        (Mprime : ℕ → ℝ)
        (v : ℕ →
          Variational.InteractionLift d s
            (Metric.ball (0 : Space d) 2))
        (zeta : ℕ → Space d),
        (∀ n,
          IsEllipticKernel s lambda Lambda (fun _ : ℝ => Kprime n)) ∧
        (∀ (n : ℕ) (x y a : Space d),
          Kprime n (x + a) (y + a) = Kprime n x y) ∧
        (∀ n, 0 ≤ Mprime n ∧ Mprime n ≤ 1) ∧
        Tendsto Mprime atTop (𝓝 0) ∧
        (∀ n,
          ∀ w : Variational.InteractionLift d s
              (Metric.ball (0 : Space d) 2),
            (w : Space d → ℝ) =ᵐ[volume.restrict
                (Metric.ball (0 : Space d) 2)ᶜ]
              (v n : Space d → ℝ) →
            (∫ q in ((Metric.ball (0 : Space d) 2)ᶜ ×ˢ
                (Metric.ball (0 : Space d) 2)ᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => Kprime n) 0
                (v n : Space d → ℝ) (v n : Space d → ℝ) q) +
                Mprime n * (volume (Metric.ball (0 : Space d) 2 ∩
                  {q | 0 < (v n : Space d → ℝ) q})).toReal ≤
            (∫ q in ((Metric.ball (0 : Space d) 2)ᶜ ×ˢ
                (Metric.ball (0 : Space d) 2)ᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => Kprime n) 0
                (w : Space d → ℝ) (w : Space d → ℝ) q) +
                Mprime n * (volume (Metric.ball (0 : Space d) 2 ∩
                  {q | 0 < (w : Space d → ℝ) q})).toReal) ∧
        (∀ n, ContinuousOn (v n : Space d → ℝ)
          (Metric.closedBall (0 : Space d) 2)) ∧
        (∀ (n : ℕ) (q : Space d), 0 ≤ (v n : Space d → ℝ) q) ∧
        (∀ n, ∀ q ∈ Metric.ball (0 : Space d) 2,
          (v n : Space d → ℝ) q ≤ H) ∧
        (∀ n,
          (v n : Space d → ℝ) 0 = 0 ∧
          ‖zeta n‖ = 1 / 2 ∧
          (v n : Space d → ℝ) (zeta n) = 1) := by
  classical
  obtain ⟨H, hH, hdata⟩ :=
    exists_onePhase_blowup_minimum_data hd hs hs1 hlambda hLambda
  refine ⟨H, hH, ?_⟩
  intro D hDopen hDbounded hunit M hM K hK htrans u hminimum
    hu_cont hu_nonneg hu_zero p hp hp_pos hpoint_atTop
  have hselected (n : ℕ) :=
    hdata (D n) (hDopen n) (hDbounded n) (hunit n)
      M hM (K n) (hK n) (u n) (hminimum n) (hu_cont n)
      (hu_nonneg n) (hu_zero n) (p n) (hp n) (hp_pos n)
  choose center z rho hrho zeta hrho_le huz_pos hp_bound
    hzeta_norm hzeta_formula v hvformula hvzero hvzeta hvnonneg
    hvlocal hvcont hvminimum using hselected
  let S : ℕ → ℝ := fun n => (u n : Space d → ℝ) (p n)
  let height : ℕ → ℝ := fun n => (u n : Space d → ℝ) (z n)
  have hSpos : ∀ n, 0 < S n := by
    intro n
    simpa only [S] using hp_pos n
  have hSbound : ∀ n, S n ≤ H * height n := by
    intro n
    simpa only [S, height] using hp_bound n
  have hS_atTop : Tendsto S atTop atTop := by
    simpa only [S] using hpoint_atTop
  have hlower : ∀ n, H⁻¹ * S n ≤ height n := by
    intro n
    calc
      H⁻¹ * S n ≤ H⁻¹ * (H * height n) :=
        mul_le_mul_of_nonneg_left (hSbound n)
          (inv_nonneg.mpr hH.le)
      _ = (H⁻¹ * H) * height n := by rw [mul_assoc]
      _ = height n := by
        rw [inv_mul_cancel₀ (ne_of_gt hH), one_mul]
  let penalty : ℕ → ℝ := fun n =>
    M * (height n)⁻¹ ^ 2 * rho n ^ (2 * s)
  obtain ⟨hpen_nonneg_raw, hpen_tendsto_raw⟩ :=
    onePhase_blowup_penalty_vanishes hs.le hM
      (inv_pos.mpr hH) rho S height hrho hrho_le hSpos
      hS_atTop hlower
  have hpen_nonneg : ∀ n, 0 ≤ penalty n := by
    intro n
    simpa only [penalty] using hpen_nonneg_raw n
  have hpen_tendsto : Tendsto penalty atTop (𝓝 0) := by
    simpa only [penalty] using hpen_tendsto_raw
  have hIio : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpen_tendsto.eventually hIio)
  let O : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.refl ℝ (Space d)
  let Kprime : ℕ → Space d → Space d → ℝ≥0∞ := fun n x y =>
    rescaleKernel (fun _ : ℝ => K n) s 0 (center n) (rho n)
      (hrho n) O 0 x y
  let Kshift : ℕ → Space d → Space d → ℝ≥0∞ :=
    fun n => Kprime (n + N)
  let Mshift : ℕ → ℝ := fun n => penalty (n + N)
  let vshift : ℕ →
      Variational.InteractionLift d s (Metric.ball (0 : Space d) 2) :=
    fun n => v (n + N)
  let zetashift : ℕ → Space d := fun n => zeta (n + N)
  have hKprime_eq_scaled (n : ℕ) :
      (fun _ : ℝ => Kprime n) =
        rescaleKernel (fun _ : ℝ => K n) s 0 (center n) (rho n)
          (hrho n) O := by
    funext t x y
    rfl
  have hKprime : ∀ n,
      IsEllipticKernel s lambda Lambda (fun _ : ℝ => Kprime n) := by
    intro n
    rw [hKprime_eq_scaled n]
    exact MathLeanDirichletHeatKernelBounds.Internal.IsEllipticKernel.rescale
      (hK n) 0 (center n) (rho n) (hrho n) O
  have htransprime : ∀ (n : ℕ) (x y a : Space d),
      Kprime n (x + a) (y + a) = Kprime n x y := by
    intro n x y a
    simp only [Kprime, rescaleKernel, spatialAffine_apply, O, LinearIsometryEquiv.coe_refl, id_eq]
    have hx : center n + rho n • (x + a) =
        (center n + rho n • x) + rho n • a := by
      simp only [smul_add, add_assoc]
    have hy : center n + rho n • (y + a) =
        (center n + rho n • y) + rho n • a := by
      simp only [smul_add, add_assoc]
    rw [hx, hy, htrans n (center n + rho n • x)
      (center n + rho n • y) (rho n • a)]
  refine ⟨Kshift, Mshift, vshift, zetashift, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa only [Kshift] using hKprime (n + N)
  · intro n x y a
    simpa only [Kshift] using htransprime (n + N) x y a
  · intro n
    refine ⟨hpen_nonneg (n + N), ?_⟩
    have hNle : N ≤ n + N := by
      exact Nat.le_add_left N n
    exact (hN (n + N) hNle).le
  · exact hpen_tendsto.comp (tendsto_add_atTop_nat N)
  · intro n w hext
    have hkernel_shift :
        (fun _ : ℝ => Kshift n) =
          rescaleKernel (fun _ : ℝ => K (n + N)) s 0
            (center (n + N)) (rho (n + N)) (hrho (n + N)) O := by
      simpa only [Kshift] using hKprime_eq_scaled (n + N)
    rw [hkernel_shift]
    simpa only [Mshift, penalty, height, O] using
      hvminimum (n + N) w hext
  · intro n
    exact hvcont (n + N)
  · intro n q
    exact hvnonneg (n + N) q
  · intro n q hq
    exact hvlocal (n + N) q hq
  · intro n
    exact ⟨hvzero (n + N), hzeta_norm (n + N),
      hvzeta (n + N)⟩

end MathLeanDirichletHeatKernelBounds.Internal
