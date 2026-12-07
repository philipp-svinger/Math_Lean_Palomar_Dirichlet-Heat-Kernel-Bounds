/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffNearBounds

/-! The supplied cutoff globalizes local energy.
The proof exposes the existing arbitrary-cutoff argument rather than choosing
an unrelated cutoff from an existential geometry theorem. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

variable {d : ℕ}

private theorem givenCutoff_aemeasurable_gagliardoDifference
    (s : ℝ) {v : Space d → ℝ}
    (hv : AEMeasurable v (volume : Measure (Space d))) :
    AEMeasurable (gagliardoDifference s v)
      (volume : Measure (Space d × Space d)) := by
  let v' := hv.mk v
  have heq : gagliardoDifference s v =ᵐ[
      (volume : Measure (Space d × Space d))]
      gagliardoDifference s v' := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae hv.ae_eq_mk hv.ae_eq_mk] with z hz
    change (v z.1 - v z.2) / _ = (v' z.1 - v' z.2) / _
    rw [hz.1, hz.2]
  exact ((measurable_gagliardoDifference s hv.measurable_mk).aemeasurable).congr
    heq.symm

private theorem givenCutoff_gagliardo_sq_le
    {s delta Cchi : ℝ} (hdelta : 0 < delta) (hCchi : 0 ≤ Cchi)
    (B : Set (Space d)) (eta u : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / delta)) eta)
    (hzero : ∀ {x}, x ∉ B → eta x = 0) :
    let P := B ×ˢ B
    let u₀ := B.indicator u
    let w := fun x => eta x * u x
    let D := Cchi ^ 2 + 1
    let K := fun z : Space d × Space d => cutoffEnergyRadialMajorant s delta (z.1 - z.2)
    let F := fun z => (gagliardoDifference s u z) ^ 2
    ∀ z : Space d × Space d, (gagliardoDifference s w z) ^ 2 ≤
      2 * P.indicator F z + 2 * D * ((u₀ z.1) ^ 2 * K z) + 2 * D * ((u₀ z.2) ^ 2 * K z) := by
  let P : Set (Space d × Space d) := B ×ˢ B
  let u₀ : Space d → ℝ := B.indicator u
  let w : Space d → ℝ := fun x => eta x * u x
  let D : ℝ := Cchi ^ 2 + 1
  let K : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let F : Space d × Space d → ℝ := fun z => (gagliardoDifference s u z) ^ 2
  let T : Space d × Space d → ℝ := fun z =>
    2 * P.indicator F z +
      2 * D * ((u₀ z.1) ^ 2 * K z) +
      2 * D * ((u₀ z.2) ^ 2 * K z)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hwu (x : Space d) : w x = eta x * u₀ x := by
    by_cases hx : x ∈ B
    · simp [w, u₀, Set.indicator_of_mem hx]
    · simp [w, u₀, hx, hzero hx]
  have hTnonneg (z : Space d × Space d) : 0 ≤ T z := by
    have hPF : 0 ≤ P.indicator F z := by
      by_cases hz : z ∈ P
      · rw [Set.indicator_of_mem hz]
        exact sq_nonneg _
      · simp only [Set.indicator_of_notMem hz]
        exact le_rfl
    have hK : 0 ≤ K z :=
      cutoffEnergyRadialMajorant_nonneg s delta (z.1 - z.2)
    have hfst' : 0 ≤ (u₀ z.1) ^ 2 * K z :=
      mul_nonneg (sq_nonneg _) hK
    have hsnd' : 0 ≤ (u₀ z.2) ^ 2 * K z :=
      mul_nonneg (sq_nonneg _) hK
    change 0 ≤ 2 * P.indicator F z +
      2 * D * ((u₀ z.1) ^ 2 * K z) +
      2 * D * ((u₀ z.2) ^ 2 * K z)
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hPF)
        (mul_nonneg (mul_nonneg (by norm_num) hD) hfst'))
      (mul_nonneg (mul_nonneg (by norm_num) hD) hsnd')
  have hinc (x y : Space d) :
      (eta x - eta y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
        D * cutoffEnergyRadialMajorant s delta (x - y) := by
    simpa only [D, K] using
      (cutoff_increment_sq_div_le_majorant
        (s := s) (Cchi := Cchi) (delta := delta)
        hCchi hdelta eta hrange hlip x y)
  have hpoint (z : Space d × Space d) :
      (gagliardoDifference s w z) ^ 2 ≤ T z := by
    by_cases hz : z ∈ P
    · have hz' : z.1 ∈ B ∧ z.2 ∈ B := by
        simpa only [P, Set.mem_prod] using hz
      rcases hz' with ⟨hx, hy⟩
      by_cases hxy : z.1 = z.2
      · have hzero : gagliardoDifference s w z = 0 := by
          unfold gagliardoDifference
          simp only [hxy, sub_self, zero_div]
        simpa only [hzero, zero_pow (by decide : 2 ≠ 0)] using hTnonneg z
      · have hdist : 0 < ‖z.1 - z.2‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hden : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
          Real.rpow_pos_of_pos hdist _
        have hnum := cutoff_product_sq_le (u z.1) (u z.2) (eta z.1) (eta z.2)
          1 |eta z.1 - eta z.2|
          (by rw [abs_of_nonneg (hrange z.1).1]; exact (hrange z.1).2) le_rfl
        have hlocal :
            (gagliardoDifference s w z) ^ 2 ≤
              2 * (gagliardoDifference s u z) ^ 2 +
                2 * (u z.2) ^ 2 *
                  ((eta z.1 - eta z.2) ^ 2 /
                    ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
          have hn := div_le_div_of_nonneg_right hnum hden.le
          simp only [one_pow, mul_one, sq_abs] at hn
          calc
            _ = (eta z.1 * u z.1 - eta z.2 * u z.2) ^ 2 /
                ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := gagliardoDifference_sq s w z
            _ ≤ _ := hn
            _ = _ := by rw [gagliardoDifference_sq]; ring
        have hnearMul :
            2 * (u z.2) ^ 2 *
                ((eta z.1 - eta z.2) ^ 2 /
                  ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) ≤
              2 * (u z.2) ^ 2 *
                (D * cutoffEnergyRadialMajorant s delta (z.1 - z.2)) :=
          mul_le_mul_of_nonneg_left (hinc z.1 z.2)
            (mul_nonneg (by norm_num) (sq_nonneg _))
        have hlocal' :
            (gagliardoDifference s w z) ^ 2 ≤
              2 * F z + 2 * D * (u z.2) ^ 2 * K z := by
          dsimp [F, K]
          calc
            _ ≤ 2 * (gagliardoDifference s u z) ^ 2 +
                2 * (u z.2) ^ 2 *
                  ((eta z.1 - eta z.2) ^ 2 /
                    ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := hlocal
            _ ≤ 2 * (gagliardoDifference s u z) ^ 2 +
                2 * (u z.2) ^ 2 *
                  (D * cutoffEnergyRadialMajorant s delta (z.1 - z.2)) :=
              add_le_add (le_refl _) hnearMul
            _ = _ := by ring
        have hradx : 0 ≤ 2 * D * (u z.1) ^ 2 * K z := by
          dsimp [K]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD)
            (sq_nonneg _))
            (cutoffEnergyRadialMajorant_nonneg s delta (z.1 - z.2))
        dsimp [T]
        rw [Set.indicator_of_mem hz]
        simp only [u₀, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
        nlinarith only [hlocal', hradx]
    · have hz' : ¬ (z.1 ∈ B ∧ z.2 ∈ B) := by
        simpa only [P, Set.mem_prod] using hz
      have hsumEq :
          (gagliardoDifference s w z) ^ 2 =
            ((u₀ z.1) ^ 2 + (u₀ z.2) ^ 2) *
              ((eta z.1 - eta z.2) ^ 2 /
                ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
        by_cases hx : z.1 ∈ B
        · have hy : z.2 ∉ B := by
            intro hy
            exact hz' ⟨hx, hy⟩
          rw [gagliardoDifference_sq]
          rw [hwu z.1, hwu z.2]
          simp only [u₀, Set.indicator_of_mem hx,
            Set.indicator_of_notMem hy, hzero hy]
          ring
        · by_cases hy : z.2 ∈ B
          · rw [gagliardoDifference_sq]
            rw [hwu z.1, hwu z.2]
            simp only [u₀, Set.indicator_of_notMem hx,
              Set.indicator_of_mem hy, hzero hx]
            ring
          · rw [gagliardoDifference_sq]
            rw [hwu z.1, hwu z.2]
            simp only [u₀, Set.indicator_of_notMem hx,
              Set.indicator_of_notMem hy, hzero hx, hzero hy]
            ring
      have hK : 0 ≤ cutoffEnergyRadialMajorant s delta (z.1 - z.2) :=
        cutoffEnergyRadialMajorant_nonneg s delta (z.1 - z.2)
      have hsum : 0 ≤ (u₀ z.1) ^ 2 + (u₀ z.2) ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hcross :
          (gagliardoDifference s w z) ^ 2 ≤
            D * ((u₀ z.1) ^ 2 * K z + (u₀ z.2) ^ 2 * K z) := by
        calc
          _ = ((u₀ z.1) ^ 2 + (u₀ z.2) ^ 2) *
              ((eta z.1 - eta z.2) ^ 2 /
                ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := hsumEq
          _ ≤ ((u₀ z.1) ^ 2 + (u₀ z.2) ^ 2) *
              (D * cutoffEnergyRadialMajorant s delta (z.1 - z.2)) :=
            mul_le_mul_of_nonneg_left (hinc z.1 z.2) hsum
          _ = _ := by dsimp [K]; ring
      have hradx : 0 ≤ 2 * D * (u₀ z.1) ^ 2 * K z := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD)
          (sq_nonneg _)) hK
      have hrady : 0 ≤ 2 * D * (u₀ z.2) ^ 2 * K z := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD)
          (sq_nonneg _)) hK
      dsimp [T]
      rw [Set.indicator_of_notMem hz]
      nlinarith only [hcross, hradx, hrady]
  exact hpoint

/-- A given smooth bounded Lipschitz cutoff globalizes regional energy.
The output uses the supplied cutoff itself, without selecting another one. -/
theorem givenCutoff_local_energy_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) {sigma delta m Cchi : ℝ}
    (hsigma : 0 < sigma) (hdelta : 0 < delta) (hmσ : m < sigma)
    (hCchi : 0 ≤ Cchi) (eta : Space d → ℝ)
    (heta : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (houter : tsupport eta ⊆ Metric.ball x₀ m)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / delta)) eta)
    (u : Space d → ℝ)
    (hu : MemLocalEnergy s (Metric.ball x₀ sigma)
      (Metric.ball x₀ sigma) u) :
    MemHs s (fun x => eta x * u x) ∧
      (∫ z : Space d × Space d,
        (gagliardoDifference s (fun x => eta x * u x) z) ^ 2) ≤
        2 * (∫ z : Space d × Space d in
          Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
          (gagliardoDifference s u z) ^ 2) +
          (4 * (Cchi ^ 2 + 1) *
            ((d : ℝ) * (volume : Measure (Space d)).real
              (Metric.ball (0 : Space d) 1) *
                ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))) *
            delta ^ (-2 * s) *
              (∫ y : Space d in Metric.ball x₀ sigma, (u y) ^ 2) := by
  let B : Set (Space d) := Metric.ball x₀ sigma
  let P : Set (Space d × Space d) := B ×ˢ B
  let u₀ : Space d → ℝ := B.indicator u
  let w : Space d → ℝ := fun x => eta x * u x
  let D : ℝ := Cchi ^ 2 + 1
  let A : ℝ := (d : ℝ) * (volume : Measure (Space d)).real
    (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  let K : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let F : Space d × Space d → ℝ := fun z => (gagliardoDifference s u z) ^ 2
  let T : Space d × Space d → ℝ := fun z =>
    2 * P.indicator F z +
      2 * D * ((u₀ z.1) ^ 2 * K z) +
      2 * D * ((u₀ z.2) ^ 2 * K z)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hB.prod hB
  have hu₀ : MemLp u₀ 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hu.2.1
  have hzero {x : Space d} (hx : x ∉ B) : eta x = 0 := by
    by_contra hne
    have hxS : x ∈ Function.support eta := by
      change eta x ≠ 0
      exact hne
    have hxT : x ∈ tsupport eta := subset_tsupport eta hxS
    have hxM : x ∈ Metric.ball x₀ m := houter hxT
    have hx' : dist x x₀ < m := hxM
    have hx'' : dist x x₀ < sigma := lt_trans hx' hmσ
    exact hx hx''
  have hwu (x : Space d) : w x = eta x * u₀ x := by
    by_cases hx : x ∈ B
    · simp [w, u₀, Set.indicator_of_mem hx]
    · simp [w, u₀, hx, hzero hx]
  have hetaMeas : Measurable eta := heta.continuous.measurable
  have hw₀ : MemLp (fun x => eta x * u₀ x) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun x => eta x * u₀ x) volume :=
      hetaMeas.aestronglyMeasurable.mul hu₀.aestronglyMeasurable
    apply MemLp.of_le_mul (c := 1) hu₀ hmeas
    filter_upwards [] with x
    rcases hrange x with ⟨hη0, hη1⟩
    simpa only [Real.norm_eq_abs, abs_mul, one_mul,
      abs_of_nonneg hη0] using
      mul_le_of_le_one_left (abs_nonneg (u₀ x)) hη1
  have hwLp : MemLp w 2 volume := by
    have heq : w = (fun x => eta x * u₀ x) := by
      funext x
      exact hwu x
    rw [heq]
    exact hw₀
  have hloc : IntegrableOn (fun z : Space d × Space d =>
      (gagliardoDifference s u z) ^ 2) P volume :=
    integrableOn_ball_gagliardo_sq hsigma hu
  have hreg : Integrable (P.indicator F) volume := hloc.integrable_indicator hP
  have hfst : Integrable (fun z : Space d × Space d =>
      (u₀ z.1) ^ 2 * K z) volume := by
    simpa only [K] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant_fst
        hd hs0 hs1 hdelta hu₀)
  have hsnd : Integrable (fun z : Space d × Space d =>
      (u₀ z.2) ^ 2 * K z) volume := by
    simpa only [K] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant
        hd hs0 hs1 hdelta hu₀)
  have hTI : Integrable T volume := by
    dsimp [T]
    convert ((hreg.const_mul 2).add
      (hfst.const_mul (2 * D))).add
        (hsnd.const_mul (2 * D)) using 1
  have hGmeas : AEStronglyMeasurable
      (fun z : Space d × Space d => (gagliardoDifference s w z) ^ 2) volume :=
    ((givenCutoff_aemeasurable_gagliardoDifference s
      hwLp.aestronglyMeasurable.aemeasurable).pow_const 2).aestronglyMeasurable
  have hpoint :=
    givenCutoff_gagliardo_sq_le (s := s) hdelta hCchi B eta u hrange hlip hzero
  have hGsq : Integrable
      (fun z : Space d × Space d => (gagliardoDifference s w z) ^ 2) volume := by
    apply Integrable.mono' hTI hGmeas
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint z
  have hw : MemHs s w := by
    apply (memHs_iff_memLp_gagliardo s w).2
    refine ⟨hwLp, ?_⟩
    exact (memLp_two_iff_integrable_sq
      (givenCutoff_aemeasurable_gagliardoDifference s
        hwLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).2 hGsq
  have hTintegral :
      (∫ z : Space d × Space d, T z) =
        2 * (∫ z in P, F z) + 4 * D * A * delta ^ (-2 * s) * (∫ y in B, (u y) ^ 2) := by
    calc
      _ = ∫ z : Space d × Space d,
          2 * P.indicator F z + (2 * D) * ((u₀ z.1) ^ 2 * K z + (u₀ z.2) ^ 2 * K z) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun z => by dsimp only [T]; ring)
      _ = _ := by
        have hscaled := (hfst.add hsnd).const_mul (2 * D)
        change (∫ z : Space d × Space d,
          2 * P.indicator F z +
            (2 * D) * (((fun z => (u₀ z.1) ^ 2 * K z) + fun z => (u₀ z.2) ^ 2 * K z) z)) = _
        rw [integral_add (hreg.const_mul 2) hscaled, integral_const_mul,
          integral_const_mul, integral_indicator hP]
        dsimp only [Pi.add_apply, K]
        rw [integral_sum_sq_mul_cutoffEnergyRadialMajorant_indicator hd hs0 hs1 hdelta hB hu₀,
          integral_cutoffEnergyRadialMajorant hd hs0 hs1 hdelta]
        dsimp only [A]
        ring
  refine ⟨hw, ?_⟩
  have hbound := integral_mono hGsq hTI hpoint
  change _ ≤ (∫ z : Space d × Space d, T z) at hbound
  simpa only [hTintegral, D, A] using hbound

end MathLeanDirichletHeatKernelBounds.Internal.Interior
