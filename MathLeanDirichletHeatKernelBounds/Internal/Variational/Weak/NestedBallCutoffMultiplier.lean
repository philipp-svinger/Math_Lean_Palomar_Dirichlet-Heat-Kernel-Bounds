/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffMultiplier

/-! A bounded fractional-energy multiplier built from the actual nested-ball
cutoff and its regional energy certificate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem nestedBallCutoff_global_memLocalEnergy
    {s : ℝ} (x₀ : Space d) (sigma : ℝ)
    (v : Hs d s) :
    MemLocalEnergy s (Metric.ball x₀ sigma) (Metric.ball x₀ sigma)
      (Hs.toL2 s v : Space d → ℝ) := by
  let u : Space d → ℝ := Hs.toL2 s v
  have hv := Hs.memHs_rep s v
  have huL : MemLp u 2 (volume : Measure (Space d)) := by
    simpa only [u] using hv.1
  have huE : fractionalEnergy s Set.univ Set.univ u < ∞ := by
    simpa only [u] using hv.2
  refine ⟨?_, ?_, ?_⟩
  · exact huL.aestronglyMeasurable.aemeasurable.mono_measure Measure.restrict_le_self
  · exact huL.mono_measure Measure.restrict_le_self
  · exact (fractionalEnergy_mono s u (Set.subset_univ _)
      (Set.subset_univ _)).trans_lt huE

private def nestedBallCutoffHs (s : ℝ) (eta : Space d → ℝ)
    (hmul : ∀ v : Hs d s,
      MemHs s (fun x => eta x * Hs.toL2 s v x)) (v : Hs d s) : Hs d s :=
  Hs.ofMemHs s (fun x => eta x * Hs.toL2 s v x) (hmul v)

private def nestedBallCutoffHsLinearMap (s : ℝ) (eta : Space d → ℝ)
    (hmul : ∀ v : Hs d s,
      MemHs s (fun x => eta x * Hs.toL2 s v x)) : Hs d s →ₗ[ℝ] Hs d s where
  toFun := nestedBallCutoffHs s eta hmul
  map_add' v w := by
    apply Hs.toL2_injective s
    apply Lp.ext
    rw [Hs.toL2_add]
    filter_upwards [Hs.ofMemHs_ae s _ (hmul (v + w)),
      Hs.ofMemHs_ae s _ (hmul v), Hs.ofMemHs_ae s _ (hmul w),
      Lp.coeFn_add (Hs.toL2 s v) (Hs.toL2 s w),
      Lp.coeFn_add (Hs.toL2 s (nestedBallCutoffHs s eta hmul v))
        (Hs.toL2 s (nestedBallCutoffHs s eta hmul w))] with x hsum hv hw hi ho
    change Hs.toL2 s (nestedBallCutoffHs s eta hmul (v + w)) x = _ at hsum ⊢
    change Hs.toL2 s (nestedBallCutoffHs s eta hmul v) x = _ at hv
    change Hs.toL2 s (nestedBallCutoffHs s eta hmul w) x = _ at hw
    rw [hsum, ho]
    simp only [Pi.add_apply]
    rw [hv, hw]
    change eta x * (Hs.toL2 s v + Hs.toL2 s w) x = _
    rw [hi]
    simp only [Pi.add_apply]
    exact mul_add _ _ _
  map_smul' c v := by
    apply Hs.toL2_injective s
    apply Lp.ext
    rw [Hs.toL2_smul]
    filter_upwards [Hs.ofMemHs_ae s _ (hmul (c • v)),
      Hs.ofMemHs_ae s _ (hmul v), Lp.coeFn_smul c (Hs.toL2 s v),
      Lp.coeFn_smul c (Hs.toL2 s (nestedBallCutoffHs s eta hmul v))]
      with x hsm hv hi ho
    change Hs.toL2 s (nestedBallCutoffHs s eta hmul (c • v)) x = _ at hsm
    change Hs.toL2 s (nestedBallCutoffHs s eta hmul v) x = _ at hv
    change Hs.toL2 s (nestedBallCutoffHs s eta hmul (c • v)) x =
      (c • Hs.toL2 s (nestedBallCutoffHs s eta hmul v)) x
    rw [hsm, ho]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hv]
    change eta x * (c • Hs.toL2 s v) x = _
    rw [hi]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem nestedBallCutoffHs_mem_HsZero
    {s : ℝ} (eta : Space d → ℝ)
    (hmul : ∀ v : Hs d s,
      MemHs s (fun x => eta x * Hs.toL2 s v x))
    (D : Set (Space d)) (v : HsZero d s D) :
    nestedBallCutoffHs s eta hmul (v : Hs d s) ∈ HsZero d s D := by
  let w : Space d → ℝ := fun x => eta x * Hs.toL2 s (v : Hs d s) x
  have hz : w =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
    filter_upwards [HsZero.exterior_ae_zero s D v] with x hx
    change eta x * Hs.toL2 s (v : Hs d s) x = 0
    rw [hx]
    simp only [Pi.zero_apply, mul_zero]
  change Hs.ofMemHs s w (hmul (v : Hs d s)) ∈ HsZero d s D
  exact (HsZero.ofMemHs s D w (hmul (v : Hs d s)) hz).property

private theorem nestedBallCutoffHs_norm_bound
    {s : ℝ} (x₀ : Space d) {rho sigma Cenergy : ℝ}
    (hrs : rho < sigma) (hCenergy : 0 ≤ Cenergy)
    (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hregional : ∀ u : Space d → ℝ,
      MemLocalEnergy s (Metric.ball x₀ sigma) (Metric.ball x₀ sigma) u →
        MemHs s (fun x => eta x * u x) ∧
          (∫ z : Space d × Space d,
            (gagliardoDifference s (fun x => eta x * u x) z) ^ 2) ≤
            2 * (∫ z : Space d × Space d in
              Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
              (gagliardoDifference s u z) ^ 2) +
              Cenergy * (sigma - rho) ^ (-2 * s) *
                (∫ y : Space d in Metric.ball x₀ sigma, (u y) ^ 2))
    (hmul : ∀ v : Hs d s,
      MemHs s (fun x => eta x * Hs.toL2 s v x)) (v : Hs d s) :
    ‖nestedBallCutoffHs s eta hmul v‖ ≤
      Real.sqrt (2 + Cenergy * (sigma - rho) ^ (-2 * s)) * ‖v‖ := by
  let u : Space d → ℝ := Hs.toL2 s v
  let B : Set (Space d) := Metric.ball x₀ sigma
  let w : Space d → ℝ := fun x => eta x * u x
  let hlocal := nestedBallCutoff_global_memLocalEnergy x₀ sigma v
  let hcut := hregional u hlocal
  let out : Hs d s := Hs.ofMemHs s w (hmul v)
  let c : ℝ := Cenergy * (sigma - rho) ^ (-2 * s)
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg hCenergy (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt hrs)) _)
  have hu := Hs.memHs_rep s v
  have huG : MemLp (gagliardoDifference s u) 2
      (volume : Measure (Space d × Space d)) := by
    simpa only [u] using ((memHs_iff_memLp_gagliardo s u).1 hu).2
  have huI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s u z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      huG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hwG : MemLp (gagliardoDifference s w) 2
      (volume : Measure (Space d × Space d)) :=
    ((memHs_iff_memLp_gagliardo s w).1 hcut.1).2
  have hwI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hwG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hregionalEnergyLE :
      (∫ z : Space d × Space d in B ×ˢ B,
        (gagliardoDifference s u z) ^ 2) ≤
        (fractionalEnergy s Set.univ Set.univ u).toReal := by
    calc
      (∫ z : Space d × Space d in B ×ˢ B,
        (gagliardoDifference s u z) ^ 2) ≤
          ∫ z : Space d × Space d, (gagliardoDifference s u z) ^ 2 :=
        setIntegral_le_integral huI
          (Filter.Eventually.of_forall fun z => sq_nonneg (gagliardoDifference s u z))
      _ = (fractionalEnergy s Set.univ Set.univ u).toReal :=
        (fractionalEnergy_toReal_eq_integral_gagliardo_sq s u huI).symm
  have hmassI : Integrable (fun x : Space d => u x ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hu.1.integrable_sq
  have hmassEq : (∫ x : Space d, u x ^ 2) = ‖Hs.toL2 s v‖ ^ 2 := by
    simpa only [u, L2.inner_def, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs] using (real_inner_self_eq_norm_sq (Hs.toL2 s v))
  have hmassLocalLE : (∫ x : Space d in B, u x ^ 2) ≤
      ‖Hs.toL2 s v‖ ^ 2 := by
    calc
      (∫ x : Space d in B, u x ^ 2) ≤ ∫ x : Space d, u x ^ 2 :=
        setIntegral_le_integral hmassI (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
      _ = ‖Hs.toL2 s v‖ ^ 2 := hmassEq
  have henergyOut :
      (fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s out : Space d → ℝ)).toReal ≤
        2 * (fractionalEnergy s Set.univ Set.univ u).toReal +
          c * ‖Hs.toL2 s v‖ ^ 2 := by
    have houtEnergyEq :
        (fractionalEnergy s Set.univ Set.univ
          (Hs.toL2 s out : Space d → ℝ)).toReal =
          ∫ z : Space d × Space d, (gagliardoDifference s w z) ^ 2 := by
      rw [fractionalEnergy_congr_ae s Set.univ Set.univ
        (Hs.ofMemHs_ae s w (hmul v))]
      exact fractionalEnergy_toReal_eq_integral_gagliardo_sq s w hwI
    rw [houtEnergyEq]
    calc
      _ ≤ 2 * (∫ z : Space d × Space d in B ×ˢ B,
          (gagliardoDifference s u z) ^ 2) +
          c * (∫ y : Space d in B, u y ^ 2) := by
        simpa only [B, c, w, u] using hcut.2
      _ ≤ 2 * (fractionalEnergy s Set.univ Set.univ u).toReal +
          c * ‖Hs.toL2 s v‖ ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_left hregionalEnergyLE (by norm_num))
          (mul_le_mul_of_nonneg_left hmassLocalLE hc)
  have hL2 : ‖Hs.toL2 s out‖ ≤ ‖Hs.toL2 s v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Hs.ofMemHs_ae s w (hmul v)] with x hx
    rw [hx, norm_mul]
    have hη := hrange x
    have hηnorm : ‖eta x‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hη.1] using hη.2
    exact mul_le_of_le_one_left (norm_nonneg _) hηnorm
  have hL2sq : ‖Hs.toL2 s out‖ ^ 2 ≤ ‖Hs.toL2 s v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hL2
  have hEin : 0 ≤ (fractionalEnergy s Set.univ Set.univ u).toReal :=
    ENNReal.toReal_nonneg
  have hsq : ‖out‖ ^ 2 ≤
      (2 + c) * ‖v‖ ^ 2 := by
    rw [Hs.norm_sq_eq_energy s out, Hs.norm_sq_eq_energy s v]
    nlinarith [mul_nonneg hc hEin]
  have harg : 0 ≤ 2 + c := by linarith
  have hroot : (Real.sqrt (2 + c) * ‖v‖) ^ 2 =
      (2 + c) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt harg]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  exact hsq.trans_eq hroot.symm

private def nestedBallCutoffHsZeroCLM
    {s : ℝ}
    (M : Hs d s →L[ℝ] Hs d s)
    (hpres : ∀ (D : Set (Space d)) (v : HsZero d s D),
      M (v : Hs d s) ∈ HsZero d s D)
    (D : Set (Space d)) : HsZero d s D →L[ℝ] HsZero d s D :=
  (M.comp (HsZero d s D).subtypeL).codRestrict (HsZero d s D) (hpres D)

/-- For each nested pair, the same chosen smooth cutoff defines a bounded
multiplier on the full energy graph and on every zero-exterior subspace. The
regional energy certificate is retained, and its multiplier can be used
directly in compact smooth-time weak tests. -/
theorem exists_nested_ball_cutoff_energy_multiplier
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cenergy : ℝ, 0 < Cenergy ∧
        ∀ (x₀ : Space d) (rho sigma : ℝ),
          0 ≤ rho → rho < sigma →
          ∃ eta : Space d → ℝ,
            ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
            (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
            HasCompactSupport eta ∧
            tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
            LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
            (∀ u : Space d → ℝ,
              MemLocalEnergy s (Metric.ball x₀ sigma)
                (Metric.ball x₀ sigma) u →
              MemHs s (fun x => eta x * u x) ∧
                (∫ z : Space d × Space d,
                  (gagliardoDifference s (fun x => eta x * u x) z) ^ 2) ≤
                  2 * (∫ z : Space d × Space d in
                    Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
                    (gagliardoDifference s u z) ^ 2) +
                    Cenergy * (sigma - rho) ^ (-2 * s) *
                      (∫ y : Space d in Metric.ball x₀ sigma, (u y) ^ 2)) ∧
            ∃ M : Hs d s →L[ℝ] Hs d s,
              (∀ v : Hs d s,
                (Hs.toL2 s (M v) : Space d → ℝ) =ᵐ[volume]
                  (fun x => eta x * Hs.toL2 s v x)) ∧
              (∀ v : Hs d s,
                ‖M v‖ ≤
                  Real.sqrt (2 + Cenergy * (sigma - rho) ^ (-2 * s)) * ‖v‖) ∧
              ∀ D : Set (Space d),
                ∃ M_D : HsZero d s D →L[ℝ] HsZero d s D,
                  (∀ v : HsZero d s D,
                    (Hs.toL2 s (M_D v : Hs d s) : Space d → ℝ) =ᵐ[volume]
                      (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) ∧
                  (∀ v : HsZero d s D,
                    ‖M_D v‖ ≤
                      Real.sqrt (2 + Cenergy * (sigma - rho) ^ (-2 * s)) * ‖v‖) ∧
                  (∀ v : HsZero d s D,
                    (M_D v : Hs d s) = M (v : Hs d s)) ∧
              ∀ (E : Set (Space d)) (hDE : D ⊆ E), MeasurableSet E →
                Bornology.IsBounded E → ∀ (I : Set ℝ) (v : HsZero d s D)
                  (ζ : ℝ → ℝ),
                  ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
                  tsupport ζ ⊆ I →
                  IsWeakTestFunction s I E
                    (fun z => ζ z.1 * energyTestRep
                                    (hsZeroDomainInclusionCLM s hDE (M_D v)) z.2)
                    (fun z => deriv ζ z.1 * energyTestRep
                                    (hsZeroDomainInclusionCLM s hDE (M_D v)) z.2) := by
  let hbase := exists_nested_ball_cutoff_regional_energy_bound hd hs0 hs1
  let Cchi : ℝ := Classical.choose hbase
  have hbaseSpec := Classical.choose_spec hbase
  have hCchi : 0 < Cchi := hbaseSpec.1
  let henergyExists := hbaseSpec.2
  let Cenergy : ℝ := Classical.choose henergyExists
  have henergySpec := Classical.choose_spec henergyExists
  have hCenergy : 0 < Cenergy := henergySpec.1
  have hfamily := henergySpec.2
  refine ⟨Cchi, hCchi, Cenergy, hCenergy, ?_⟩
  intro x₀ rho sigma hrho hrs
  have hcut := hfamily x₀ rho sigma hrho hrs
  let eta : Space d → ℝ := Classical.choose hcut
  have hetaSpec := Classical.choose_spec hcut
  have hetaSmooth := hetaSpec.1
  have hetaRange := hetaSpec.2.1
  have hetaInner := hetaSpec.2.2.1
  have hetaCompact := hetaSpec.2.2.2.1
  have hetaSupport := hetaSpec.2.2.2.2.1
  have hetaLip := hetaSpec.2.2.2.2.2.1
  have hregional := hetaSpec.2.2.2.2.2.2
  refine ⟨eta, hetaSmooth, hetaRange, hetaInner, hetaCompact, hetaSupport,
    hetaLip, hregional, ?_⟩
  let hmul : ∀ v : Hs d s,
      MemHs s (fun x => eta x * Hs.toL2 s v x) := by
    intro v
    exact (hregional (Hs.toL2 s v)
      (nestedBallCutoff_global_memLocalEnergy x₀ sigma v)).1
  let Mlinear := nestedBallCutoffHsLinearMap s eta hmul
  let K : ℝ := Real.sqrt (2 + Cenergy * (sigma - rho) ^ (-2 * s))
  have hbound : ∀ v : Hs d s, ‖Mlinear v‖ ≤ K * ‖v‖ := by
    intro v
    change ‖nestedBallCutoffHs s eta hmul v‖ ≤ K * ‖v‖
    dsimp [K]
    exact nestedBallCutoffHs_norm_bound x₀ hrs
      hCenergy.le eta hetaRange hregional hmul v
  let M : Hs d s →L[ℝ] Hs d s := Mlinear.mkContinuous K hbound
  have hMrep : ∀ v : Hs d s,
      (Hs.toL2 s (M v) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s v x) := by
    intro v
    change (Hs.toL2 s (nestedBallCutoffHs s eta hmul v) : Space d → ℝ) =ᵐ[volume]
      (fun x => eta x * Hs.toL2 s v x)
    exact Hs.ofMemHs_ae s _ (hmul v)
  have hMbound : ∀ v : Hs d s, ‖M v‖ ≤ K * ‖v‖ := by
    intro v
    change ‖Mlinear v‖ ≤ K * ‖v‖
    exact hbound v
  refine ⟨M, hMrep, ?_, ?_⟩
  · intro v
    simpa only [K] using hMbound v
  · intro D
    let hpres : ∀ (D : Set (Space d)) (v : HsZero d s D),
        M (v : Hs d s) ∈ HsZero d s D := by
      intro D v
      change nestedBallCutoffHs s eta hmul (v : Hs d s) ∈ HsZero d s D
      exact nestedBallCutoffHs_mem_HsZero eta hmul D v
    let M_D := nestedBallCutoffHsZeroCLM M hpres D
    have hMDrep : ∀ v : HsZero d s D,
        (Hs.toL2 s (M_D v : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => eta x * Hs.toL2 s (v : Hs d s) x) := by
      intro v
      change (Hs.toL2 s (nestedBallCutoffHs s eta hmul (v : Hs d s)) :
        Space d → ℝ) =ᵐ[volume]
          (fun x => eta x * Hs.toL2 s (v : Hs d s) x)
      exact Hs.ofMemHs_ae s _ (hmul (v : Hs d s))
    have hMDbound : ∀ v : HsZero d s D, ‖M_D v‖ ≤ K * ‖v‖ := by
      intro v
      change ‖M (v : Hs d s)‖ ≤ K * ‖(v : Hs d s)‖
      exact hMbound (v : Hs d s)
    refine ⟨M_D, hMDrep, ?_, ?_, ?_⟩
    · intro v
      simpa only [K] using hMDbound v
    · intro v
      rfl
    · intro E hDE hE hbE I v ζ hζ hc hζI
      exact energyTensor_isWeakTestFunction hE hbE I
        (hsZeroDomainInclusionCLM s hDE (M_D v)) ζ hζ hc hζI

end MathLeanDirichletHeatKernelBounds.Internal.Variational
