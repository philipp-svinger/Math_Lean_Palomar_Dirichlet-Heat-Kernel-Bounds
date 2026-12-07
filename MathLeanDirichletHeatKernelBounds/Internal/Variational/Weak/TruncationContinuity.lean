/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NormDominatedConvergence

/-! Strong continuity of normal contractions in the Gagliardo graph.
The proof uses convergence in measure followed by Vitali convergence for the
difference fields. It does not assert a Lipschitz bound on Hˢ differences. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem gagliardo_comp_norm_le {d : ℕ} (s : ℝ)
    {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (u : Space d → ℝ)
    (z : Space d × Space d) :
    ‖gagliardoDifference s (F ∘ u) z‖ ≤ ‖gagliardoDifference s u z‖ := by
  simp only [gagliardoDifference, Function.comp_apply, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    hF.dist_le_mul (u z.1) (u z.2)

private theorem hs_composition_snd_ae {d : ℕ} (s : ℝ)
    {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (h0 : F 0 = 0) (u : Hs d s) :
    ((Hs.ofMemHs s (F ∘ Hs.toL2 s u)
      ((Hs.memHs_rep s u).comp_lipschitz s hF h0)).val.snd :
        Space d × Space d → ℝ) =ᵐ[volume]
      gagliardoDifference s (F ∘ Hs.toL2 s u) :=
  (Hs.graph s _).trans (gagliardoDifference_congr_ae s (Hs.ofMemHs_ae s _ _))

/-- A normal contraction decreases the norm of a single Hˢ element.
This estimate makes no assertion about differences of two contracted elements. -/
theorem hs_comp_lipschitz_norm_le {d : ℕ} (s : ℝ)
    {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (h0 : F 0 = 0) (u : Hs d s) :
    ‖Hs.ofMemHs s (F ∘ Hs.toL2 s u)
      ((Hs.memHs_rep s u).comp_lipschitz s hF h0)‖ ≤ ‖u‖ := by
  let v := Hs.ofMemHs s (F ∘ Hs.toL2 s u)
    ((Hs.memHs_rep s u).comp_lipschitz s hF h0)
  have hv : Hs.toL2 s v = hF.compLp h0 (Hs.toL2 s u) :=
    Lp.ext ((Hs.ofMemHs_ae s _ _).trans (hF.coeFn_compLp h0 _).symm)
  have hL : ‖Hs.toL2 s v‖ ≤ ‖Hs.toL2 s u‖ := by
    rw [hv]
    simpa only [NNReal.coe_one, one_mul] using hF.norm_compLp_le h0 (Hs.toL2 s u)
  have hG : ‖v.val.snd‖ ≤ ‖u.val.snd‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hs_composition_snd_ae s hF h0 u, Hs.graph s u] with z hz hu
    rw [hz, hu]
    exact gagliardo_comp_norm_le s hF _ z)
  have hL2 := pow_le_pow_left₀ (norm_nonneg (Hs.toL2 s v)) hL 2
  have hG2 := pow_le_pow_left₀ (norm_nonneg v.val.snd) hG 2
  have hv2 := Hs.norm_sq s v
  have hu2 := Hs.norm_sq s u
  change ‖v‖ ≤ ‖u‖
  nlinarith [norm_nonneg v, norm_nonneg u]

/-- A normal contraction acts continuously on the full fractional energy
space. The spatial dimension and fractional exponent need no extra restriction
for this graph argument. -/
theorem hs_comp_lipschitz_continuous {d : ℕ} (s : ℝ)
    {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (h0 : F 0 = 0) :
    Continuous (fun u : Hs d s => Hs.ofMemHs s (F ∘ Hs.toL2 s u)
      ((Hs.memHs_rep s u).comp_lipschitz s hF h0)) := by
  let N : Hs d s → Hs d s := fun u => Hs.ofMemHs s (F ∘ Hs.toL2 s u)
    ((Hs.memHs_rep s u).comp_lipschitz s hF h0)
  have hfirst (u : Hs d s) : Hs.toL2 s (N u) = hF.compLp h0 (Hs.toL2 s u) := by
    apply Lp.ext
    exact (Hs.ofMemHs_ae s _ _).trans (hF.coeFn_compLp h0 _).symm
  have hsecond : Continuous (fun u : Hs d s => u.val.snd) :=
    (show Continuous (fun q : HsAmbient d => q.snd) from
      WithLp.continuous_snd (p := 2)
        (α := Lp ℝ 2 (volume : Measure (Space d)))
        (β := Lp ℝ 2 (volume : Measure (Space d × Space d)))).comp
      continuous_subtypeVal
  have hbound (u : Hs d s) : ∀ᵐ z ∂volume,
      ‖(N u).val.snd z‖ ≤ ‖u.val.snd z‖ := by
    filter_upwards [hs_composition_snd_ae s hF h0 u, Hs.graph s u] with z hz hu
    rw [hz, hu]
    exact gagliardo_comp_norm_le s hF _ z
  apply SeqContinuous.continuous
  intro u u₀ hu
  have hL : Tendsto (fun n => Hs.toL2 s (N (u n))) atTop
      (𝓝 (Hs.toL2 s (N u₀))) := by
    simpa only [hfirst, Function.comp_def] using
      ((hF.continuous_compLp h0).tendsto (Hs.toL2 s u₀)).comp (Hs.tendsto_toL2 s hu)
  have hG : Tendsto (fun n => (N (u n)).val.snd) atTop (𝓝 (N u₀).val.snd) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (Hs.tendsto_toL2 s (hu.comp hns))).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hconv : Tendsto (fun n => (u (ns (ms n))).val.snd) atTop (𝓝 u₀.val.snd) :=
      (hsecond.tendsto u₀).comp ((hu.comp hns).comp hms.tendsto_atTop)
    have haeTrue : (fun x : Space d =>
        Tendsto (fun n => Hs.toL2 s (u (ns (ms n))) x) atTop
          (𝓝 (Hs.toL2 s u₀ x))) =ᵐ[volume] (fun _ => True) := by
      filter_upwards [hae] with x hx
      exact propext ⟨fun _ => trivial, fun _ => hx⟩
    have hpointwise : ∀ᵐ z ∂volume,
        Tendsto (fun n => (N (u (ns (ms n)))).val.snd z) atTop
          (𝓝 ((N u₀).val.snd z)) := by
      have hp : ∀ᵐ z ∂((volume : Measure (Space d)).prod volume),
          Tendsto (fun n => gagliardoDifference s
            (F ∘ Hs.toL2 s (u (ns (ms n)))) z) atTop
              (𝓝 (gagliardoDifference s (F ∘ Hs.toL2 s u₀) z)) := by
        filter_upwards [ae_pair_of_ae haeTrue haeTrue] with z hz
        have hx := hz.1.symm ▸ trivial
        have hy := hz.2.symm ▸ trivial
        simp only [gagliardoDifference, Function.comp_apply]
        exact (((hF.continuous.tendsto _).comp hx).sub
          ((hF.continuous.tendsto _).comp hy)).div_const _
      have hp' : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
          Tendsto (fun n => gagliardoDifference s
            (F ∘ Hs.toL2 s (u (ns (ms n)))) z) atTop
              (𝓝 (gagliardoDifference s (F ∘ Hs.toL2 s u₀) z)) := by
        simpa only [space_pair_volume_eq_prod] using hp
      filter_upwards [hp', ae_all_iff.mpr (fun n =>
        hs_composition_snd_ae s hF h0 (u (ns (ms n)))),
        hs_composition_snd_ae s hF h0 u₀] with z hz hn hz₀
      change ∀ n, (N (u (ns (ms n)))).val.snd z =
        gagliardoDifference s (F ∘ Hs.toL2 s (u (ns (ms n)))) z at hn
      change (N u₀).val.snd z = gagliardoDifference s (F ∘ Hs.toL2 s u₀) z at hz₀
      simpa only [hn, hz₀] using hz
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    exact tendsto_eLpNorm_of_ae_of_convergent_majorant (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.memLp _)
      (fun n => Lp.memLp _) (Lp.memLp _)
      (fun n => hbound (u (ns (ms n)))) hpointwise
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hconv)
  apply tendsto_subtype_rng.mpr
  exact ((WithLp.prod_continuous_toLp 2
    (Lp ℝ 2 (volume : Measure (Space d)))
    (Lp ℝ 2 (volume : Measure (Space d × Space d)))).tendsto _).comp
      (hL.prodMk_nhds hG)

/-- Strong Hˢ continuity of the positive part used in comparison tests. -/
theorem positivePart_hs_continuous {d : ℕ} (s : ℝ) :
    Continuous (fun u : Hs d s => Hs.ofMemHs s (positivePart ∘ Hs.toL2 s u)
      ((Hs.memHs_rep s u).positivePart s)) :=
  hs_comp_lipschitz_continuous s positivePart_lipschitz (by simp [positivePart])

/-- Strong Hˢ continuity of the negative part. -/
theorem negativePart_hs_continuous {d : ℕ} (s : ℝ) :
    Continuous (fun u : Hs d s => Hs.ofMemHs s (negativePart ∘ Hs.toL2 s u)
      ((Hs.memHs_rep s u).negativePart s)) :=
  hs_comp_lipschitz_continuous s negativePart_lipschitz (by simp [negativePart])

/-- Nonnegative levels preserve zero and therefore act continuously on Hˢ. -/
theorem levelPositivePart_hs_continuous {d : ℕ} (s k : ℝ) (hk : 0 ≤ k) :
    Continuous (fun u : Hs d s => Hs.ofMemHs s
      (levelPositivePart k ∘ Hs.toL2 s u)
      ((Hs.memHs_rep s u).levelPositivePart s hk)) :=
  hs_comp_lipschitz_continuous s (levelPositivePart_lipschitz k)
    (by simp only [levelPositivePart, zero_sub, max_eq_right (neg_nonpos.mpr hk)])

/-- The same normal contraction is continuous on the actual zero-exterior
energy space, with its inherited Hˢ norm. -/
theorem hsZero_comp_lipschitz_continuous {d : ℕ} (s : ℝ) (D : Set (Space d))
    {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (h0 : F 0 = 0) :
    Continuous (fun u : HsZero d s D => HsZero.comp_lipschitz s D u hF h0) := by
  apply Continuous.subtype_mk
  exact (hs_comp_lipschitz_continuous s hF h0).comp continuous_subtypeVal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
