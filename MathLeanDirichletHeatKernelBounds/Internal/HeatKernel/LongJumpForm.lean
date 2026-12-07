/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms

/-! The spatial long-jump remainder in Meyer's decomposition. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- The real-valued part of the kernel supported on jumps longer than `ρ`. -/
def longJumpRealKernel {d : ℕ} (K : Kernel d) (ρ t : ℝ)
    (x y : Space d) : ℝ :=
  if ρ < ‖x - y‖ then (K t x y).toReal else 0

/-- Fixed-time measurability of the long-jump real kernel. -/
theorem longJumpRealKernel_measurable {d : ℕ} {s lower upper : ℝ}
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (ρ t : ℝ) :
    Measurable (fun z : Space d × Space d =>
      longJumpRealKernel K ρ t z.1 z.2) := by
  have hnear : MeasurableSet {z : Space d × Space d |
      ‖z.1 - z.2‖ ≤ ρ} :=
    (isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_snd))
      continuous_const).measurableSet
  have hfar : MeasurableSet {z : Space d × Space d |
      ρ < ‖z.1 - z.2‖} := by
    have heq : {z : Space d × Space d | ρ < ‖z.1 - z.2‖} =
        {z : Space d × Space d | ‖z.1 - z.2‖ ≤ ρ}ᶜ := by
      ext z
      simp
    rw [heq]
    exact hnear.compl
  unfold longJumpRealKernel
  exact Measurable.ite hfar
    (kernel_toReal_measurable_fixedTime hK t) measurable_const

/-- Symmetry of the original kernel passes to its long-jump part. -/
theorem longJumpRealKernel_symmetric {d : ℕ} {s lower upper : ℝ}
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (ρ t : ℝ) (x y : Space d) :
    longJumpRealKernel K ρ t x y = longJumpRealKernel K ρ t y x := by
  unfold longJumpRealKernel
  rw [show ‖y - x‖ = ‖x - y‖ by rw [← norm_neg, neg_sub]]
  split_ifs
  · exact congrArg ENNReal.toReal (hK.2.1 t x y)
  · rfl

/-- At long distances, the real kernel is bounded by the cutoff radial
majorant used for the removed-energy estimate. -/
theorem longJumpRealKernel_le_cutoffEnergyRadialMajorant
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (x y : Space d) :
    longJumpRealKernel K ρ t x y ≤
      upper * cutoffEnergyRadialMajorant s ρ (x - y) := by
  have hupper0 : 0 ≤ upper := le_trans hlower.le hupper
  unfold longJumpRealKernel
  by_cases hfar : ρ < ‖x - y‖
  · rw [ite_eq_left hfar]
    have hxy : x ≠ y := by
      intro h
      subst y
      simp at hfar
      linarith
    have hradial : cutoffEnergyRadialMajorant s ρ (x - y) =
        1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
      have hfar' : ρ ≤ ‖x - y‖ := le_of_lt hfar
      rw [cutoffEnergyRadialMajorant_far s hρ hfar',
        show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
        Real.rpow_neg
          (le_of_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))]
      ring
    have hk : (K t x y).toReal ≤
        upper * cutoffEnergyRadialMajorant s ρ (x - y) := by
      rw [hradial]
      rw [← realKernel_eq_offDiagonal t hxy]
      simpa only [div_eq_mul_inv, one_mul] using
        (realKernel_bounds hK hlower hupper t hxy).2
    exact hk
  · rw [ite_eq_right hfar]
    exact mul_nonneg hupper0
      (cutoffEnergyRadialMajorant_nonneg s ρ (x - y))

/-- The mixed long-jump product is integrable. Young's inequality bounds it
by the first-coordinate and second-coordinate square majorants from
`EnergyCutoff`. -/
theorem longJumpMixedIntegrand_integrable {d : ℕ} {s lower upper : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ)
    {u v : Space d → ℝ}
    (hu : MemLp u 2 (volume : Measure (Space d)))
    (hv : MemLp v 2 (volume : Measure (Space d))) :
    Integrable (fun z : Space d × Space d =>
      v z.1 * ((u z.1 - u z.2) * longJumpRealKernel K ρ t z.1 z.2))
      (volume : Measure (Space d × Space d)) := by
  let radial : Space d → ℝ := cutoffEnergyRadialMajorant s ρ
  let qv : Space d × Space d → ℝ := fun z =>
    (v z.1) ^ 2 * radial (z.1 - z.2)
  let qux : Space d × Space d → ℝ := fun z =>
    (u z.1) ^ 2 * radial (z.1 - z.2)
  let quy : Space d × Space d → ℝ := fun z =>
    (u z.2) ^ 2 * radial (z.1 - z.2)
  let G : Space d × Space d → ℝ := fun z =>
    v z.1 * ((u z.1 - u z.2) * longJumpRealKernel K ρ t z.1 z.2)
  have hqv : Integrable qv (volume : Measure (Space d × Space d)) := by
    exact integrable_sq_mul_cutoffEnergyRadialMajorant_fst
      hd hs hs1 hρ hv
  have hqux : Integrable qux (volume : Measure (Space d × Space d)) := by
    exact integrable_sq_mul_cutoffEnergyRadialMajorant_fst
      hd hs hs1 hρ hu
  have hquy : Integrable quy (volume : Measure (Space d × Space d)) := by
    exact integrable_sq_mul_cutoffEnergyRadialMajorant
      hd hs hs1 hρ hu
  have hmajorant : Integrable
      (fun z : Space d × Space d => upper * (2 * qv z + qux z + quy z))
      (volume : Measure (Space d × Space d)) := by
    convert ((hqv.const_mul 2).add (hqux.add hquy)).const_mul upper using 1
    funext z
    dsimp [qv, qux, quy]
    ring
  have hmeas : AEStronglyMeasurable G
      (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact ((hv.aestronglyMeasurable.aemeasurable.comp_fst).mul
      ((hu.aestronglyMeasurable.aemeasurable.comp_fst.sub
        hu.aestronglyMeasurable.aemeasurable.comp_snd).mul
        (longJumpRealKernel_measurable hK ρ t).aemeasurable)).aestronglyMeasurable
  apply Integrable.mono' hmajorant hmeas
  filter_upwards [] with z
  have hL0 : 0 ≤ longJumpRealKernel K ρ t z.1 z.2 := by
    unfold longJumpRealKernel
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hL := longJumpRealKernel_le_cutoffEnergyRadialMajorant
    hK hlower hupper hρ t z.1 z.2
  have hYoung1 : |v z.1| * |u z.1| ≤
      (v z.1) ^ 2 + (u z.1) ^ 2 := by
    nlinarith [sq_nonneg (|v z.1| - |u z.1|),
      sq_abs (v z.1), sq_abs (u z.1)]
  have hYoung2 : |v z.1| * |u z.2| ≤
      (v z.1) ^ 2 + (u z.2) ^ 2 := by
    nlinarith [sq_nonneg (|v z.1| - |u z.2|),
      sq_abs (v z.1), sq_abs (u z.2)]
  have htriangle : |u z.1 - u z.2| ≤ |u z.1| + |u z.2| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (u z.1) 0 (u z.2)
  have hproduct : |v z.1| * |u z.1 - u z.2| ≤
      2 * (v z.1) ^ 2 + (u z.1) ^ 2 + (u z.2) ^ 2 := by
    calc
      |v z.1| * |u z.1 - u z.2| ≤
          |v z.1| * (|u z.1| + |u z.2|) :=
        mul_le_mul_of_nonneg_left htriangle (abs_nonneg _)
      _ = |v z.1| * |u z.1| + |v z.1| * |u z.2| := by ring
      _ ≤ (v z.1) ^ 2 + (u z.1) ^ 2 +
          ((v z.1) ^ 2 + (u z.2) ^ 2) := add_le_add hYoung1 hYoung2
      _ = 2 * (v z.1) ^ 2 + (u z.1) ^ 2 + (u z.2) ^ 2 := by ring
  change ‖G z‖ ≤ upper * (2 * qv z + qux z + quy z)
  have hnormG : ‖G z‖ =
      |v z.1| * |u z.1 - u z.2| * longJumpRealKernel K ρ t z.1 z.2 := by
    dsimp [G]
    rw [abs_mul, abs_mul, abs_of_nonneg hL0]
    ring
  rw [hnormG]
  calc
    |v z.1| * |u z.1 - u z.2| *
        longJumpRealKernel K ρ t z.1 z.2 ≤
      (2 * (v z.1) ^ 2 + (u z.1) ^ 2 + (u z.2) ^ 2) *
        longJumpRealKernel K ρ t z.1 z.2 :=
      mul_le_mul_of_nonneg_right hproduct hL0
    _ ≤ (2 * (v z.1) ^ 2 + (u z.1) ^ 2 + (u z.2) ^ 2) *
        (upper * radial (z.1 - z.2)) :=
      mul_le_mul_of_nonneg_left hL
        (by positivity : 0 ≤ 2 * (v z.1) ^ 2 + (u z.1) ^ 2 + (u z.2) ^ 2)
    _ = upper * (2 * qv z + qux z + quy z) := by
      dsimp [qv, qux, quy, radial]
      ring

/-- For actual `Hˢ` inputs, deleting the short-jump form leaves exactly the
iterated long-jump interaction. Both energy forms have the frozen `1/2`
normalization; symmetry of the long-jump kernel removes that factor. -/
theorem hsEnergyForm_sub_jumpTruncated_eq_longJumpPairing
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (u v : Hs d s) :
    energyForm K t (Hs.toL2 s u) (Hs.toL2 s v) -
        energyForm (jumpTruncatedKernel K ρ) t
          (Hs.toL2 s u) (Hs.toL2 s v) =
      ∫ x : Space d, Hs.toL2 s v x *
        ∫ y : Space d,
          (Hs.toL2 s u x - Hs.toL2 s u y) *
            longJumpRealKernel K ρ t x y := by
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s v
  let F : Space d × Space d → ℝ := fun z =>
    energyIntegrand K t f g z -
      energyIntegrand (jumpTruncatedKernel K ρ) t f g z
  let G : Space d × Space d → ℝ := fun z =>
    g z.1 * ((f z.1 - f z.2) * longJumpRealKernel K ρ t z.1 z.2)
  have hf : MemHs s f := Hs.memHs_rep s u
  have hg : MemHs s g := Hs.memHs_rep s v
  have hfull : Integrable (energyIntegrand K t f g)
      (volume : Measure (Space d × Space d)) :=
    energyIntegrand_integrable hd hK hlower hupper t f g hf hg
  have hshort : Integrable
      (energyIntegrand (jumpTruncatedKernel K ρ) t f g)
      (volume : Measure (Space d × Space d)) := by
    simpa only [f, g] using
      jumpTruncated_integrand_integrable hd hK hlower hupper ρ t u v
  have hF : Integrable F (volume : Measure (Space d × Space d)) := by
    dsimp only [F]
    exact hfull.sub hshort
  have huLp : MemLp f 2 (volume : Measure (Space d)) :=
    (Hs.memHs_rep s u).1
  have hvLp : MemLp g 2 (volume : Measure (Space d)) :=
    (Hs.memHs_rep s v).1
  have hG : Integrable G (volume : Measure (Space d × Space d)) := by
    simpa only [G, f, g] using
      longJumpMixedIntegrand_integrable hd hs hs1 hK hlower hupper hρ t huLp hvLp
  have hFpoint : ∀ z : Space d × Space d,
      F z = (f z.1 - f z.2) * (g z.1 - g z.2) *
        longJumpRealKernel K ρ t z.1 z.2 := by
    intro z
    by_cases hfar : ρ < ‖z.1 - z.2‖
    · have hnear : ¬ ‖z.1 - z.2‖ ≤ ρ := not_le_of_gt hfar
      simp [F, energyIntegrand, jumpTruncatedKernel,
        longJumpRealKernel, hfar, hnear]
    · have hnear : ‖z.1 - z.2‖ ≤ ρ := le_of_not_gt hfar
      simp [F, energyIntegrand, jumpTruncatedKernel,
        longJumpRealKernel, hfar, hnear]
  have hform : energyForm K t f g - jumpTruncatedEnergy K ρ t u v =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, F z := by
    calc
      energyForm K t f g - jumpTruncatedEnergy K ρ t u v =
          (1 / 2 : ℝ) *
            ((∫ z : Space d × Space d, energyIntegrand K t f g z) -
              ∫ z : Space d × Space d,
                energyIntegrand (jumpTruncatedKernel K ρ) t f g z) := by
        rw [energyForm_eq_productIntegral hd hK hlower hupper t f g hf hg,
          jumpTruncatedEnergy_eq_productIntegral hd hK hlower hupper ρ t u v]
        dsimp [f, g]
        ring
      _ = (1 / 2 : ℝ) * ∫ z : Space d × Space d, F z := by
        rw [← integral_sub hfull hshort]
  have hGprod : Integrable G
      ((volume : Measure (Space d)).prod (volume : Measure (Space d))) := by
    rw [← space_pair_volume_eq_prod]
    exact hG
  have hswap := Measure.measurePreserving_swap
    (μ := (volume : Measure (Space d)))
    (ν := (volume : Measure (Space d)))
  have hGswapProd : Integrable (fun z : Space d × Space d => G z.swap)
      ((volume : Measure (Space d)).prod (volume : Measure (Space d))) :=
    hswap.integrable_comp_of_integrable hGprod
  have hGswap : Integrable (fun z : Space d × Space d => G z.swap)
      (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact hGswapProd
  have hSwapIntegral :
      (∫ z : Space d × Space d, G z.swap) =
        ∫ z : Space d × Space d, G z := by
    have h := hswap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding G
    rw [← space_pair_volume_eq_prod] at h
    exact h
  have hFsplit : ∫ z : Space d × Space d, F z =
      2 * ∫ z : Space d × Space d, G z := by
    have hpoint : ∀ z : Space d × Space d, F z = G z + G z.swap := by
      intro z
      rw [hFpoint z]
      simp only [G, Prod.swap]
      rw [longJumpRealKernel_symmetric hK ρ t z.2 z.1]
      ring
    calc
      (∫ z : Space d × Space d, F z) =
          ∫ z : Space d × Space d, (G z + G z.swap) := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact hpoint z
      _ = (∫ z : Space d × Space d, G z) +
          ∫ z : Space d × Space d, G z.swap := integral_add hG hGswap
      _ = 2 * ∫ z : Space d × Space d, G z := by
        rw [hSwapIntegral]
        ring
  have hGiterated :
      (∫ z : Space d × Space d, G z) =
        ∫ x : Space d, g x *
          ∫ y : Space d,
            (f x - f y) * longJumpRealKernel K ρ t x y := by
    calc
      (∫ z : Space d × Space d, G z) =
          ∫ x : Space d, ∫ y : Space d, G (x, y) :=
        integral_space_pair_eq_iterated G hG
      _ = ∫ x : Space d, g x *
          ∫ y : Space d,
            (f x - f y) * longJumpRealKernel K ρ t x y := by
        apply integral_congr_ae
        filter_upwards [] with x
        change (∫ y : Space d,
            g x * ((f x - f y) * longJumpRealKernel K ρ t x y)) = _
        rw [integral_const_mul]
  change energyForm K t f g - jumpTruncatedEnergy K ρ t u v =
    ∫ x : Space d, g x *
      ∫ y : Space d,
        (f x - f y) * longJumpRealKernel K ρ t x y
  calc
    energyForm K t f g - jumpTruncatedEnergy K ρ t u v =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d, F z := hform
    _ = ∫ z : Space d × Space d, G z := by
      rw [hFsplit]
      ring
    _ = ∫ x : Space d, g x *
        ∫ y : Space d,
          (f x - f y) * longJumpRealKernel K ρ t x y := hGiterated

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
