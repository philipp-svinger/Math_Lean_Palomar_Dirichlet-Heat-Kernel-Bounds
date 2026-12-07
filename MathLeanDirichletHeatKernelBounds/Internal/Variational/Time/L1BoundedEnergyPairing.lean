/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1Forcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyMollificationConvergence
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.Holder

/-! Pairing convergence for actual compatible energy paths against integrable
Hilbert-valued time data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

private theorem l1H_pairing_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure ℝ} (k : ℝ → H) (hk : Integrable k μ)
    (z : Lp H ∞ μ) : Integrable (fun t => inner ℝ (k t) (z t)) μ := by
  have hz : ∀ᵐ t ∂μ, ‖z t‖ ≤ ‖z‖ := by
    have hz' := ae_le_lpNorm_exponent_top (Lp.memLp z)
    simpa [lpNorm, Lp.norm_def] using hz'
  exact (innerSL ℝ).integrable_of_bilin_of_bdd_right ‖z‖ hk
    (Lp.memLp z).aestronglyMeasurable hz

private theorem l1H_pairing_error_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure ℝ} (f : ℝ → H) (hf : Integrable f μ)
    (z : Lp H ∞ μ) :
    |∫ t, inner ℝ (f t) (z t) ∂μ| ≤ ‖z‖ * ∫ t, ‖f t‖ ∂μ := by
  have hpair := l1H_pairing_integrable f hf z
  have hnorm : Integrable (fun t => ‖f t‖) μ := hf.norm
  have hz : ∀ᵐ t ∂μ, ‖z t‖ ≤ ‖z‖ := by
    have hz' := ae_le_lpNorm_exponent_top (Lp.memLp z)
    simpa [lpNorm, Lp.norm_def] using hz'
  have hbound : ∀ᵐ t ∂μ,
      |inner ℝ (f t) (z t)| ≤ ‖z‖ * ‖f t‖ := by
    filter_upwards [hz] with t hzt
    calc
      |inner ℝ (f t) (z t)| ≤ ‖f t‖ * ‖z t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f t‖ * ‖z‖ := mul_le_mul_of_nonneg_left hzt (norm_nonneg _)
      _ = ‖z‖ * ‖f t‖ := mul_comm _ _
  have hconst : Integrable (fun t => ‖z‖ * ‖f t‖) μ :=
    hnorm.const_mul ‖z‖
  calc
    |∫ t, inner ℝ (f t) (z t) ∂μ| ≤
        ∫ t, |inner ℝ (f t) (z t)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ t, ‖z‖ * ‖f t‖ ∂μ := integral_mono_ae hpair.abs hconst hbound
    _ = ‖z‖ * ∫ t, ‖f t‖ ∂μ := integral_const_mul _ _

private theorem l1H_pairing_sub_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure ℝ} (f g : ℝ → H) (hf : Integrable f μ) (hg : Integrable g μ)
    (z : Lp H ∞ μ) :
    |(∫ t, inner ℝ (f t) (z t) ∂μ) -
      ∫ t, inner ℝ (g t) (z t) ∂μ| ≤
      ‖z‖ * ∫ t, ‖f t - g t‖ ∂μ := by
  have hpairf := l1H_pairing_integrable f hf z
  have hpairg := l1H_pairing_integrable g hg z
  have hsub :
      (∫ t, inner ℝ (f t) (z t) ∂μ) -
        ∫ t, inner ℝ (g t) (z t) ∂μ =
      ∫ t, inner ℝ (f t - g t) (z t) ∂μ := by
    rw [← integral_sub hpairf hpairg]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [inner_sub_left]
  rw [hsub]
  exact l1H_pairing_error_bound (fun t => f t - g t) (hf.sub hg) z

private def l2H_firstPairingCLM
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (k : Lp H 2 (volume.restrict I)) :
    Lp V 2 (volume.restrict I) →L[ℝ] ℝ :=
  ((innerSL ℝ).lpPairing (volume.restrict I) 2 2 k).comp
    (Q.compLpL 2 (volume.restrict I))

private theorem l2H_firstPairingCLM_apply
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (k : Lp H 2 (volume.restrict I))
    (u : Lp V 2 (volume.restrict I)) :
    l2H_firstPairingCLM (Q := Q) k u =
      ∫ t, inner ℝ (k t) (Q (u t)) ∂(volume.restrict I) := by
  change (innerSL ℝ).lpPairing (volume.restrict I) 2 2 k
      ((Q.compLpL 2 (volume.restrict I)) u) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Q.coeFn_compLpL (p := 2) (μ := volume.restrict I) u] with t ht
  rw [ht]
  rfl

/-- Integrability of an actual `L¹(H)` pairing with the compatible `L∞(H)`
representative of an energy-intersection path. -/
theorem energyIntersection_l1H_pairing_integrable
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : V →L[ℝ] H} {a b : ℝ} (k : ℝ → H)
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (U : EnergyIntersection Q (Ioo a b)) :
    Integrable (fun t => inner ℝ (k t) ((U.val.2) t))
      (volume.restrict (Ioo a b)) :=
  l1H_pairing_integrable k hk U.val.2

/-- The actual `L¹(H)` pairing converges along compatible energy paths with a
uniform full energy norm bound and strong convergence of their first
components. No convergence of the second components in `L∞(H)` is required. -/
theorem energyIntersection_l1H_pairing_tendsto
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : V →L[ℝ] H} {a b : ℝ} (k : ℝ → H)
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (Uₙ : ℕ → EnergyIntersection Q (Ioo a b))
    (U₀ : EnergyIntersection Q (Ioo a b)) (M : ℝ) (hM : 0 ≤ M)
    (hUₙ : ∀ n, ‖Uₙ n‖ ≤ M)
    (hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    (∀ n, Integrable (fun t => inner ℝ (k t) ((Uₙ n).val.2 t))
      (volume.restrict (Ioo a b))) ∧
    Integrable (fun t => inner ℝ (k t) ((U₀.val.2) t))
      (volume.restrict (Ioo a b)) ∧
    Tendsto
      (fun n => ∫ t in Ioo a b, inner ℝ (k t) ((Uₙ n).val.2 t))
      atTop (𝓝 (∫ t in Ioo a b, inner ℝ (k t) ((U₀.val.2) t))) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have htr := l1HTruncation_L2_tendsto_L1 a b k hk
  have htr₂ := htr.1
  have htrconv := htr.2
  have htrInt (m : ℕ) : Integrable (l1HTruncation k m) μ := by
    exact memLp_one_iff_integrable.mp ((htr₂ m).mono_exponent (by norm_num))
  let k₂ (m : ℕ) : Lp H 2 μ := (htr₂ m).toLp (l1HTruncation k m)
  let B (m : ℕ) : Lp V 2 μ →L[ℝ] ℝ := l2H_firstPairingCLM (Q := Q) (k₂ m)
  let A (n : ℕ) : ℝ := ∫ t, inner ℝ (k t) ((Uₙ n).val.2 t) ∂μ
  let A₀ : ℝ := ∫ t, inner ℝ (k t) (U₀.val.2 t) ∂μ
  let C (n m : ℕ) : ℝ :=
    ∫ t, inner ℝ (l1HTruncation k m t) ((Uₙ n).val.2 t) ∂μ
  let C₀ (m : ℕ) : ℝ :=
    ∫ t, inner ℝ (l1HTruncation k m t) (U₀.val.2 t) ∂μ
  have htrRep (m : ℕ) : k₂ m =ᵐ[μ] fun t => l1HTruncation k m t :=
    (htr₂ m).coeFn_toLp
  have hBenergy (m : ℕ) (U : EnergyIntersection Q (Ioo a b)) :
      B m U.val.1 =
        ∫ t, inner ℝ (l1HTruncation k m t) (U.val.2 t) ∂μ := by
    change l2H_firstPairingCLM (Q := Q) (k₂ m) U.val.1 = _
    rw [l2H_firstPairingCLM_apply]
    have hcompat : ∀ᵐ t ∂μ, Q (U.val.1 t) = U.val.2 t := U.property
    apply integral_congr_ae
    filter_upwards [hcompat, htrRep m] with t hQ hk₂
    rw [hk₂, hQ]
  have hpairₙ (n : ℕ) :
      Integrable (fun t => inner ℝ (k t) ((Uₙ n).val.2 t)) μ :=
    l1H_pairing_integrable k hk (Uₙ n).val.2
  have hpair₀ : Integrable (fun t => inner ℝ (k t) (U₀.val.2 t)) μ :=
    l1H_pairing_integrable k hk U₀.val.2
  have hfirstPair (m : ℕ) :
      Tendsto (fun n => B m (Uₙ n).val.1) atTop
        (𝓝 (B m U₀.val.1)) := by
    exact ((B m).continuous.tendsto (U₀.val.1)).comp hfirst
  have htailEq (m : ℕ) :
      (∫ t, ‖k t - l1HTruncation k m t‖ ∂μ) =
        ∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖ := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact norm_sub_rev _ _
  have herrorₙ (n m : ℕ) :
      |A n - C n m| ≤ M *
        (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) := by
    have hsub := l1H_pairing_sub_bound k (l1HTruncation k m) hk
      (htrInt m) (Uₙ n).val.2
    have hnorm : ‖(Uₙ n).val.2‖ ≤ M := by
      calc
        ‖(Uₙ n).val.2‖ ≤ ‖Uₙ n‖ := by
          change ‖(Uₙ n).val.2‖ ≤ ‖(Uₙ n).val‖
          exact le_max_right _ _
        _ ≤ M := hUₙ n
    have htailNonneg : 0 ≤ ∫ t in Ioo a b,
        ‖l1HTruncation k m t - k t‖ := integral_nonneg_of_ae
          (Eventually.of_forall fun t => norm_nonneg _)
    dsimp only [A, C]
    calc
      |(∫ t, inner ℝ (k t) ((Uₙ n).val.2 t) ∂μ) -
          ∫ t, inner ℝ (l1HTruncation k m t) ((Uₙ n).val.2 t) ∂μ|
          ≤ ‖(Uₙ n).val.2‖ *
            ∫ t, ‖k t - l1HTruncation k m t‖ ∂μ := hsub
      _ ≤ M * (∫ t in Ioo a b,
          ‖l1HTruncation k m t - k t‖) := by
        rw [htailEq]
        exact mul_le_mul_of_nonneg_right hnorm htailNonneg
  have herror₀ (m : ℕ) :
      |A₀ - C₀ m| ≤ ‖U₀.val.2‖ *
        (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) := by
    have hsub := l1H_pairing_sub_bound k (l1HTruncation k m) hk
      (htrInt m) U₀.val.2
    dsimp only [A₀, C₀]
    calc
      |(∫ t, inner ℝ (k t) (U₀.val.2 t) ∂μ) -
          ∫ t, inner ℝ (l1HTruncation k m t) (U₀.val.2 t) ∂μ|
          ≤ ‖U₀.val.2‖ * ∫ t, ‖k t - l1HTruncation k m t‖ ∂μ := hsub
      _ = ‖U₀.val.2‖ *
          (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) := by rw [htailEq]
  refine ⟨hpairₙ, hpair₀, ?_⟩
  change Tendsto (fun n => A n) atTop (𝓝 A₀)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_atTop.2
  intro ε hε
  let K : ℝ := M + ‖U₀.val.2‖ + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  let δ : ℝ := ε / (3 * K)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have htailSmall : ∀ᶠ m : ℕ in atTop,
      (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) < δ :=
    htrconv.eventually (eventually_lt_nhds hδ)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 htailSmall
  have hδK : K * δ = ε / 3 := by
    dsimp [δ]
    field_simp [ne_of_gt hK]
  have htailBound :
      (M + ‖U₀.val.2‖) *
        (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) < ε / 3 := by
    have hKle : M + ‖U₀.val.2‖ ≤ K := by
      dsimp [K]
      linarith
    calc
      _ ≤ K * (∫ t in Ioo a b,
          ‖l1HTruncation k m t - k t‖) := by
        exact mul_le_mul_of_nonneg_right hKle (integral_nonneg_of_ae
          (Eventually.of_forall fun t => norm_nonneg _))
      _ < K * δ := mul_lt_mul_of_pos_left (hm m le_rfl) hK
      _ = ε / 3 := hδK
  have hfixedNorm : Tendsto
      (fun n => ‖B m (Uₙ n).val.1 - B m U₀.val.1‖) atTop (𝓝 0) := by
    exact (tendsto_iff_norm_sub_tendsto_zero).1 (hfirstPair m)
  have hfixedSmall : ∀ᶠ n : ℕ in atTop,
      ‖B m (Uₙ n).val.1 - B m U₀.val.1‖ < ε / 3 :=
    hfixedNorm.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfixedSmall
  refine ⟨N, ?_⟩
  intro n hn
  have hmiddle :
      |B m (Uₙ n).val.1 - B m U₀.val.1| < ε / 3 := by
    have := hN n hn
    simpa only [Real.norm_eq_abs] using this
  have hAn : |A n - C n m| ≤ M *
      (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) := herrorₙ n m
  have hA₀ : |A₀ - C₀ m| ≤ ‖U₀.val.2‖ *
      (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) := herror₀ m
  have hCeqₙ : C n m = B m (Uₙ n).val.1 := by
    exact (hBenergy m (Uₙ n)).symm
  have hCeq₀ : C₀ m = B m U₀.val.1 := by
    exact (hBenergy m U₀).symm
  have htriangle : |A n - A₀| ≤
      |A n - C n m| + |C n m - C₀ m| + |C₀ m - A₀| := by
    calc
      |A n - A₀| =
          |(A n - C n m) + (C n m - C₀ m) + (C₀ m - A₀)| := by
            congr 1
            ring
      _ ≤ |A n - C n m| + |C n m - C₀ m| + |C₀ m - A₀| := by
        calc
          _ ≤ |(A n - C n m) + (C n m - C₀ m)| + |C₀ m - A₀| :=
            abs_add_le _ _
          _ ≤ (|A n - C n m| + |C n m - C₀ m|) + |C₀ m - A₀| :=
            add_le_add (abs_add_le _ _) le_rfl
  have hA₀' : |C₀ m - A₀| ≤
      ‖U₀.val.2‖ *
        (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) := by
    calc
      |C₀ m - A₀| = |A₀ - C₀ m| := abs_sub_comm _ _
      _ ≤ _ := hA₀
  have hmiddleC : |C n m - C₀ m| < ε / 3 := by
    rw [hCeqₙ, hCeq₀]
    exact hmiddle
  have hsum :
      |A n - C n m| + |C₀ m - A₀| < ε / 3 := by
    calc
      _ ≤ M * (∫ t in Ioo a b,
            ‖l1HTruncation k m t - k t‖) +
          ‖U₀.val.2‖ * (∫ t in Ioo a b,
            ‖l1HTruncation k m t - k t‖) :=
        add_le_add hAn hA₀'
      _ = (M + ‖U₀.val.2‖) *
          (∫ t in Ioo a b, ‖l1HTruncation k m t - k t‖) := by rw [add_mul]
      _ < ε / 3 := htailBound
  have hfinal : |A n - A₀| < ε := by
    calc
      |A n - A₀| ≤
          |A n - C n m| + |C n m - C₀ m| + |C₀ m - A₀| := htriangle
      _ < ε := by linarith [hsum, hmiddleC]
  have hnorm : ‖A n - A₀‖ < ε := by
    simpa only [Real.norm_eq_abs] using hfinal
  simpa only [dist_eq_norm, sub_zero, norm_norm] using hnorm

/-- The pairing convergence theorem also applies after any measurable time
cutoff, since the cutoff contracts the full energy norm and preserves strong
first-component convergence. -/
theorem energyIntersection_timeIndicator_l1H_pairing_tendsto
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : V →L[ℝ] H} {a b : ℝ} (k : ℝ → H)
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (Uₙ : ℕ → EnergyIntersection Q (Ioo a b))
    (U₀ : EnergyIntersection Q (Ioo a b)) (M : ℝ) (hM : 0 ≤ M)
    (hUₙ : ∀ n, ‖Uₙ n‖ ≤ M)
    (hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1))
    (S : Set ℝ) (hS : MeasurableSet S) :
    (∀ n, Integrable
      (fun t => inner ℝ (k t)
        (((EnergyIntersection.timeIndicator (Uₙ n) S hS).val.2) t))
      (volume.restrict (Ioo a b))) ∧
    Integrable
      (fun t => inner ℝ (k t)
        (((EnergyIntersection.timeIndicator U₀ S hS).val.2) t))
      (volume.restrict (Ioo a b)) ∧
    Tendsto
      (fun n => ∫ t in Ioo a b, inner ℝ (k t)
        (((EnergyIntersection.timeIndicator (Uₙ n) S hS).val.2) t))
      atTop
      (𝓝 (∫ t in Ioo a b, inner ℝ (k t)
        (((EnergyIntersection.timeIndicator U₀ S hS).val.2) t))) := by
  apply energyIntersection_l1H_pairing_tendsto (a := a) (b := b) k hk
    (fun n => EnergyIntersection.timeIndicator (Uₙ n) S hS)
    (EnergyIntersection.timeIndicator U₀ S hS) M hM
  · intro n
    exact (EnergyIntersection.norm_timeIndicator_le (Uₙ n) S hS).trans (hUₙ n)
  · exact EnergyIntersection.timeIndicator_fst_tendsto_of_tendsto
      Uₙ U₀ S hS hfirst

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
