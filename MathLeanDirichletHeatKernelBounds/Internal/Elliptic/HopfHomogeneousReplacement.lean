/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UniformL2SourceEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBufferedComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction

/-! A nonnegative homogeneous comparison for the local weak Harnack step. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal

private theorem two_le_of_invExponent_lt_half {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : invExponent p < 1 / 2) : 2 ≤ p := by
  by_contra! hn
  have hInv : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hn.le
  have hFin : p⁻¹ ≠ ∞ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞)⁻¹ ≠ ∞)
    (ENNReal.inv_le_inv.mpr hp)
  have hb : 1 / 2 ≤ invExponent p := by
    simpa [invExponent] using ENNReal.toReal_mono hFin hInv
  exact h.not_ge hb

/-- In the standing dimension range, the strict boundary forcing gap implies
that both mixed exponents admit the finite-measure L² embedding. -/
theorem two_le_mixed_exponents_of_subcritical_gap
    {d : ℕ} {s : ℝ} (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s) :
    2 ≤ q ∧ 2 ≤ r := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd₀ : 0 < (d : ℝ) := hs₂.trans hd
  have hq₀ : 0 ≤ invExponent q := ENNReal.toReal_nonneg
  have hr₀ : 0 ≤ invExponent r := ENNReal.toReal_nonneg
  constructor
  · apply two_le_of_invExponent_lt_half hq
    by_contra! h
    have hf := mul_le_mul_of_nonneg_left h hs₂.le
    linarith only [hf, hGap, mul_nonneg hd₀.le hr₀]
  · apply two_le_of_invExponent_lt_half hr
    by_contra! h
    have hf := mul_le_mul_of_nonneg_left h hd₀.le
    linarith only [hf, hGap, hd, mul_nonneg hs₂.le hq₀]

/-- A genuine continuous domain-L² trace of an a.e. nonnegative solution is
nonnegative on the whole closed interval. -/
theorem nonnegative_l2_trace_of_nonnegative_spacetime
    {d : ℕ} {a b : ℝ} (hab : a < b) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D))
    (hH : ContinuousOn H (Icc a b))
    (hRep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x))
    (hNonneg : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), 0 ≤ u z) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict D, 0 ≤ H t x := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let P (t : ℝ) := Lp.posPart (H t)
  have hP : ContinuousOn P (Icc a b) := Lp.continuous_posPart.comp_continuousOn hH
  have hEq : P =ᵐ[volume.restrict (Ioo a b)] H := by
    filter_upwards [hRep, ae_slices_of_ae_spacetime_restrict hNonneg] with t ht hu
    apply Lp.ext
    filter_upwards [ht, hu, Lp.coeFn_posPart (H t)] with x hx hux hmax
    exact hmax.trans (max_eq_left (hx.symm ▸ hux))
  have hEqOn : EqOn P H (Icc a b) :=
    Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
      (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hEq) hP hH
  intro t ht
  filter_upwards [Lp.coeFn_posPart (H t)] with x hx
  have he := congrArg (fun v : Lp ℝ 2 (volume.restrict D) => v x) (hEqOn ht)
  exact (le_max_right (H t x) 0).trans_eq (hx.symm.trans he)

/-- Subtract the positive zero-data forced solution on the actual region.
Buffered comparison makes the homogeneous difference nonnegative and no
larger than the original solution, and it retains the original exterior.
The original trace is only a continuous L² representative. -/
theorem nonnegative_homogeneous_replacement_with_trace_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (D : Set (Space d)) (hD : IsOpen D)
    (hDB : D ⊆ ball x₀ R) {a b : ℝ} (hab : a < b)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)) :
    let I := Ioo a b
    IsWeakSolution s K I D u f →
    MemLp f 2 (volume.restrict (I ×ˢ D)) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
    ContinuousOn H (Icc a b) →
    (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) →
    ∃ (v : SpaceTime d → ℝ) (Hv : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K I D v 0 ∧
      (∀ t x, x ∉ D → v (t, x) = u (t, x)) ∧
      (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ v z ∧ v z ≤ u z) ∧
      ContinuousOn Hv (Icc a b) ∧ Hv a = H a ∧
      (∀ᵐ t ∂volume.restrict I,
        (Hv t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => v (t, x)) := by
  intro I hu hF hF₀ hU₀ hH hRep
  have hU₀D : ∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono le_rfl (subset_univ D)) hU₀
  have hInit := nonnegative_l2_trace_of_nonnegative_spacetime hab D u H hH hRep hU₀D
    a ⟨le_rfl, hab.le⟩
  obtain ⟨_, _, hSolve⟩ := uniform_l2_source_weak_solution_energy_bound hd hs hs₁ hR hlower
  obtain ⟨w, W, hw, hwExt, hW, hW₀, hSections, _, _⟩ :=
    hSolve x₀ D hD hDB upper K hupper hK a b hab f hF
  have hWRep : ∀ᵐ t ∂volume.restrict I,
      (W t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => w (t, x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hm, he⟩ := hSections t ⟨ht.1.le, ht.2.le⟩
    exact he ▸ hm.coeFn_toLp
  have hwExtAE : w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
    exact hwExt z.1 z.2 hz.2
  have hUp : 0 ≤ upper := hlower.le.trans hupper
  have hKUp (t : ℝ) (x y : Space d) (hxy : x ≠ y) :
      K t x y ≤ ENNReal.ofReal (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
    (hK.2.2 t x y hxy).2
  have hwExtLe : w ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] u := by
    have hU₀' := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (le_rfl : I ⊆ I) (subset_univ Dᶜ)) hU₀
    filter_upwards [hwExtAE, hU₀'] with z hz hu'
    simpa only [hz, Pi.zero_apply] using hu'
  have hWInit : (W a : Space d → ℝ) ≤ᵐ[volume.restrict D] (H a : Space d → ℝ) := by
    rw [hW₀]
    filter_upwards [hInit, Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx he
    simpa only [he, Pi.zero_apply] using hx
  have hWU : w ≤ᵐ[volume.restrict (I ×ˢ D)] u :=
    (weakSubSup_buffered_comparison hd s a b hs hs₁ hab D w u f f
      (weakSolution_isWeakSubsolution hw) (weakSolution_isWeakSupersolution hu)
      (Filter.Eventually.of_forall fun _ => le_rfl) hwExtLe W H hW hH hWRep hRep hWInit
      hUp hK.1 hKUp).2
  have hz : IsWeakSolution s K I D (0 : SpaceTime d → ℝ) 0 := by
    simpa only [sub_self, show (fun _ : SpaceTime d => (0 : ℝ)) = 0 from rfl] using
      publicWeakSolution_sub_sources hw hw
  have hTraceZero : ∀ᵐ t ∂volume.restrict I,
      ((0 : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[volume.restrict D]
        fun _ => 0 :=
    Filter.Eventually.of_forall fun _ => Lp.coeFn_zero ℝ 2 (volume.restrict D)
  have hwNonneg : (0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (I ×ˢ D)] w :=
    (weakSubSup_buffered_comparison hd s a b hs hs₁ hab D 0 w 0 f
      (weakSolution_isWeakSubsolution hz) (weakSolution_isWeakSupersolution hw)
      hF₀ hwExtAE.symm.le (fun _ => 0) W continuousOn_const hW hTraceZero hWRep
      (by rw [hW₀]) hUp hK.1 hKUp).2
  let v (z : SpaceTime d) := u z - w z
  have hv : IsWeakSolution s K I D v 0 := by
    simpa only [v, sub_self, show (fun _ : SpaceTime d => (0 : ℝ)) = 0 from rfl] using
      publicWeakSolution_sub_sources hu hw
  have hvExt (t : ℝ) (x : Space d) (hx : x ∉ D) : v (t, x) = u (t, x) := by
    dsimp only [v]
    rw [hwExt t x hx, sub_zero]
  let Hv := fun t => H t - W t
  have hVa : Hv a = H a := by simp only [Hv, hW₀, sub_zero]
  have hVRep : ∀ᵐ t ∂volume.restrict I, (Hv t : Space d → ℝ) =ᵐ[volume.restrict D]
      fun x => v (t, x) := by
    filter_upwards [hRep, hWRep] with t ht hu
    filter_upwards [Lp.coeFn_sub (H t) (W t), ht, hu] with x hx ht' hu'
    change (Hv t : Space d → ℝ) x = u (t, x) - w (t, x)
    have hx' : (Hv t : Space d → ℝ) x = (H t : Space d → ℝ) x - (W t : Space d → ℝ) x := hx
    rw [hx', ht', hu']
  refine ⟨v, Hv, hv, hvExt, ?_, hH.sub hW, hVa, hVRep⟩
  have hUnion : (I ×ˢ D) ∪ (I ×ˢ Dᶜ) = I ×ˢ (univ : Set (Space d)) := by
    rw [← Set.prod_union, union_compl_self]
  rw [← hUnion]
  refine (ae_restrict_union_iff _ _ _).2 ⟨?_, ?_⟩
  · filter_upwards [hWU, hwNonneg] with z hz hnonneg
    exact ⟨sub_nonneg.mpr hz, sub_le_self _ hnonneg⟩
  · have hU₀' := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (le_rfl : I ⊆ I) (subset_univ Dᶜ)) hU₀
    filter_upwards [hwExtAE, hU₀'] with z hz hu'
    simpa only [v, hz, Pi.zero_apply, sub_zero, le_refl, and_true] using hu'

/-- Subtract the positive zero-data forced solution on the actual region.
Buffered comparison makes the homogeneous difference nonnegative and no
larger than the original solution, and it retains the original exterior.
The original trace is only a continuous L² representative. -/
theorem nonnegative_homogeneous_replacement_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (D : Set (Space d)) (hD : IsOpen D)
    (hDB : D ⊆ ball x₀ R) {a b : ℝ} (hab : a < b)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)) :
    let I := Ioo a b
    IsWeakSolution s K I D u f →
    MemLp f 2 (volume.restrict (I ×ˢ D)) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
    ContinuousOn H (Icc a b) →
    (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) →
    ∃ v : SpaceTime d → ℝ, IsWeakSolution s K I D v 0 ∧
      (∀ t x, x ∉ D → v (t, x) = u (t, x)) ∧
      ∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ v z ∧ v z ≤ u z := by
  intro I hu hF hf₀ hu₀ hH hRep
  obtain ⟨v, _, hv, hExt, hRange, _, _, _⟩ :=
    nonnegative_homogeneous_replacement_with_trace_exists hd hs hs₁ hlower hupper
      x₀ hR D hD hDB hab K hK u f H hu hF hf₀ hu₀ hH hRep
  exact ⟨v, hv, hExt, hRange⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
