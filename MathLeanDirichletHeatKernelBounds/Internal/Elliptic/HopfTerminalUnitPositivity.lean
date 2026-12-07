/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfHomogeneousReplacement
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialHighSetHalfSlab
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfTailOrder
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialTraceRestriction

/-! Positive lower bounds on cylinders reaching the terminal time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational Interior
open scoped ENNReal Topology

private theorem lower_bound_near_compact_slice
    {d : ℕ} (U : SpaceTime d → ℝ) {O : Set (SpaceTime d)} (hO : IsOpen O)
    (hU : ContinuousOn U O) (a : ℝ) (K : Set (Space d)) (hK : IsCompact K)
    (hIn : ∀ x ∈ K, (a, x) ∈ O) {M : ℝ} (hUgt : ∀ x ∈ K, M < U (a, x)) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Ioo (a - η) (a + η), ∀ x ∈ K, M ≤ U (t, x) := by
  let S : Set (SpaceTime d) := {z | M < U z}
  have hTub : S ∈ 𝓝 a ×ˢ 𝓝ˢ K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro y hy
    rw [← nhds_prod_eq]
    exact (hU.continuousAt (hO.mem_nhds (hIn y hy))).tendsto (Ioi_mem_nhds (hUgt y hy))
  obtain ⟨J, hJ, L, hL, hJL⟩ := mem_prod_iff.mp hTub
  obtain ⟨η, hη, hηJ⟩ := Metric.mem_nhds_iff.mp hJ
  refine ⟨η, hη, fun t ht y hy => ?_⟩
  have ht' : t ∈ ball a η := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hyL : y ∈ L := mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hL) y hy)
  have hVal : (t, y) ∈ S := hJL ⟨hηJ ht', hyL⟩
  exact hVal.le

private theorem lower_trace_at_initial_unit_ball
    {d : ℕ} {c a : ℝ} (ha : c < a) (ha₀ : a < 0)
    (u U : SpaceTime d → ℝ)
    (hU : IsContinuousRepresentativeOn (Ioo c 0 ×ˢ ball (0 : Space d) 2) u U)
    {M : ℝ} (hPos : ∀ x ∈ closedBall (0 : Space d) 1, M < U (a, x))
    (H : ℝ → Lp ℝ 2 (volume.restrict (ball (0 : Space d) 1)))
    (hc : ContinuousOn H (Icc a 0))
    (hRep : ∀ᵐ t ∂volume.restrict (Ioo a 0),
      (H t : Space d → ℝ) =ᵐ[volume.restrict (ball (0 : Space d) 1)] fun x => u (t, x)) :
    ∀ᵐ x ∂volume.restrict (ball (0 : Space d) 1), M ≤ H a x := by
  let B := ball (0 : Space d) 1
  let P := closedBall (0 : Space d) 1
  let O := Ioo c 0 ×ˢ ball (0 : Space d) 2
  have hP : P ⊆ ball (0 : Space d) 2 := closedBall_subset_ball (by norm_num)
  obtain ⟨η, hη, hHeight⟩ := lower_bound_near_compact_slice
    U (isOpen_Ioo.prod isOpen_ball : IsOpen O) hU.1 a P (isCompact_closedBall _ _)
    (fun x hx => ⟨⟨ha, ha₀⟩, hP hx⟩) hPos
  let b := min (a + η) 0
  have hab : a < b := lt_min (lt_add_of_pos_right _ hη) ha₀
  have hba : b ≤ 0 := min_le_right _ _
  have hJ : Ioo a b ⊆ Ioo a 0 := Ioo_subset_Ioo_right hba
  have hJc : Icc a b ⊆ Icc a 0 := Icc_subset_Icc_right hba
  have hJopen : Ioo a b ⊆ Ioo c 0 := Ioo_subset_Ioo ha.le hba
  have hUDom : Ioo a b ×ˢ B ⊆ O := prod_mono hJopen (ball_subset_ball (by norm_num))
  have hEq := ae_restrict_of_ae_restrict_of_subset hUDom hU.2
  have hHeightU : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ B), M ≤ u z := by
    have hMeas : MeasurableSet (Ioo a b ×ˢ B) := measurableSet_Ioo.prod measurableSet_ball
    filter_upwards [hEq, ae_restrict_mem hMeas] with z he hz
    rw [he]
    exact hHeight z.1 ⟨(sub_lt_self a hη).trans hz.1.1,
      hz.1.2.trans_le (min_le_left _ _)⟩ z.2 (ball_subset_closedBall hz.2)
  have hTrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂volume.restrict B, (-(H t) : Lp ℝ 2 (volume.restrict B)) x ≤ -M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ hRep,
      ae_slices_of_ae_spacetime_restrict hHeightU] with t ht hu
    filter_upwards [ht, hu, Lp.coeFn_neg (H t)] with x hx hu' hn
    change (-(H t) : Lp ℝ 2 (volume.restrict B)) x = -(H t x) at hn
    rw [hn, hx]
    exact neg_le_neg hu'
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hAt := continuousOn_lp_ae_upper_bound (volume.restrict B) hab
    (fun t => -H t) (hc.neg.mono hJc) hTrace a ⟨le_rfl, hab.le⟩
  filter_upwards [hAt, Lp.coeFn_neg (H a)] with x hx hn
  change (-(H a) : Lp ℝ 2 (volume.restrict B)) x = -(H a x) at hn
  rw [hn] at hx
  exact neg_le_neg_iff.mp hx

/-- A quantitative positive amplitude on the initial closed unit ball
propagates to the later half slab through the terminal time. The source
is removed using the actual zero-data correction and its trace. -/
theorem nonnegative_solution_lower_to_unit_terminal_time_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ δ₀ β C : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < β ∧ 0 < C ∧
      ∀ {δ c : ℝ}, 0 < δ → δ ≤ δ₀ → c < -δ →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (u f U : SpaceTime d → ℝ) (p : ℝ≥0∞), 2 ≤ p →
      let I := Ioo (-δ) 0
      let D := ball (0 : Space d) 2
      IsWeakSolution s K I D u f →
      MemLp f 2 (volume.restrict (I ×ˢ D)) →
      (∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ f z) →
      (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
      tailTimeNorm p I s 1 (0 : Space d) u < ∞ →
      IsContinuousRepresentativeOn (Ioo c 0 ×ˢ D) u U →
      ∀ m : ℝ, 0 < m → (∀ x ∈ closedBall (0 : Space d) 1, m ≤ U (-δ, x)) →
      ∀ H : ℝ → Lp ℝ 2 (volume.restrict D),
        ContinuousOn H (Icc (-δ) 0) →
        (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) →
      ∀ z ∈ Ioo (-δ / 2) 0 ×ˢ ball (0 : Space d) (1 / 2), C * δ ^ β * m ≤ U z := by
  obtain ⟨δ₀, κ, β, hδ₀, hδ₁, hκ, _, hβ, hHigh⟩ :=
    publicWeak_finiteLp_unit_initial_highSet_halfSlab_positivity_exists hd hs hs₁
      lower upper hlower hupper
  refine ⟨δ₀, β, κ / 128, hδ₀, hδ₁, (by norm_num : (0 : ℝ) < 2).trans hβ,
    div_pos hκ (by norm_num), ?_⟩
  intro δ c hδ hδle hc K hK u f U p hp I D hu hf hf₀ hu₀ hTail hU m hm hPos H hH hRep
  have ha : -δ < (0 : ℝ) := neg_neg_of_pos hδ
  obtain ⟨v, Hv, hv, _, hRange, hHv, hvInit, hvRep⟩ :=
    nonnegative_homogeneous_replacement_with_trace_exists hd hs hs₁ hlower hupper
      (0 : Space d) (by norm_num : (0 : ℝ) < 2) D isOpen_ball Subset.rfl
      ha K hK u f H hu hf hf₀ hu₀ hH hRep
  have hv₀ : ∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ v z :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono Subset.rfl (subset_univ D))
      (hRange.mono fun _ hz => hz.1)
  have hvTail : tailTimeNorm p I s 1 (0 : Space d) v < ∞ :=
    (ordinary_tail_time_norm_mono_of_ae_nonneg p s 1 (0 : Space d) I v u
      hv.2.2.2.1 hRange).trans_lt hTail
  obtain ⟨F, hF, hFRep, _, hHeight⟩ := hHigh p hp δ 1 hδ zero_lt_one le_rfl
    (by simpa only [one_pow, mul_one] using hδle) K hK v hv hvTail hv₀
  let B := ball (0 : Space d) 1
  have hBD : B ⊆ D := ball_subset_ball (by norm_num)
  let LpR := domainL2RestrictCLM hBD
  let H₁ : ℝ → Lp ℝ 2 (volume.restrict B) := fun t => LpR (H t)
  have hH₁ : ContinuousOn H₁ (Icc (-δ) 0) := LpR.continuous.comp_continuousOn hH
  have hH₁Rep : ∀ᵐ t ∂volume.restrict I,
      (H₁ t : Space d → ℝ) =ᵐ[volume.restrict B] fun x => u (t, x) := by
    filter_upwards [hRep] with t ht
    exact (domainL2RestrictCLM_ae hBD (H t)).trans (ae_restrict_of_ae_restrict_of_subset hBD ht)
  let M := m / 2
  have hM : 0 < M := half_pos hm
  have hStart : ∀ᵐ x ∂volume.restrict B, M ≤ H₁ (-δ) x :=
    lower_trace_at_initial_unit_ball hc ha u U hU
      (fun x hx => (half_lt_self hm).trans_le (hPos x hx)) H₁ hH₁ hH₁Rep
  have hFEq : F =ᵐ[volume.restrict I] fun t => LpR (Hv t) := by
    filter_upwards [hFRep, hvRep] with t hf' hv'
    exact Lp.ext (hf'.trans
      (((domainL2RestrictCLM_ae hBD (Hv t)).trans
        (ae_restrict_of_ae_restrict_of_subset hBD hv')).symm))
  have hFEqOn : EqOn F (fun t => LpR (Hv t)) (Icc (-δ) 0) :=
    Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) ha.ne
      (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hFEq) hF
      (LpR.continuous.comp_continuousOn hHv)
  have hFeq : F (-δ) = H₁ (-δ) := by
    change F (-δ) = LpR (H (-δ))
    exact (hFEqOn ⟨le_rfl, ha.le⟩).trans (congrArg LpR hvInit)
  have hHighSet : (1 : ℝ) * volume.real B ≤
      ((volume.restrict B) {x | M ≤ (F (-δ) : Space d → ℝ) x}).toReal := by
    rw [hFeq, one_mul]
    have hAll : ∀ᵐ x ∂volume.restrict B, x ∈ {x | M ≤ (H₁ (-δ) : Space d → ℝ) x} := hStart
    have hSet : {x | M ≤ (H₁ (-δ) : Space d → ℝ) x}
        =ᵐ[volume.restrict B] (univ : Set (Space d)) :=
      hAll.mono fun _ hx => ⟨fun _ => trivial, fun _ => hx⟩
    rw [measure_congr hSet, Measure.restrict_apply_univ]
    exact le_rfl
  have hTailNeg : ∀ᵐ t ∂volume.restrict I,
      tail s 1 (0 : Space d) (fun z => negativePart (v z)) t = 0 := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict (hRange.mono fun _ hz => hz.1)] with t ht
    have hNeg : (fun x => negativePart (v (t, x))) =ᵐ[volume] fun _ => 0 := by
      rw [Measure.restrict_univ] at ht
      exact ht.mono fun _ hx => max_eq_right (neg_nonpos.mpr hx)
    calc
      _ = tail s 1 (0 : Space d) (fun _ => 0) t :=
        tail_congr_ae s 1 (0 : Space d) (v := fun _ => 0) t hNeg
      _ = 0 := by
        simp only [tail, abs_zero, zero_div, ENNReal.ofReal_zero, lintegral_zero, mul_zero]
  let L := ((κ * (1 / 2) * δ ^ β) * ((1 / 16) * M)) / 2
  let Q := Ioo (-δ / 2) 0 ×ˢ ball (0 : Space d) (1 / 2)
  have hQI : Q ⊆ I ×ˢ (univ : Set (Space d)) :=
    prod_mono (Ioo_subset_Ioo_left (by linarith only [hδ])) (subset_univ _)
  have hQO : Q ⊆ Ioo c 0 ×ˢ D :=
    prod_mono (Ioo_subset_Ioo_left (by linarith only [hc, hδ])) (ball_subset_ball (by norm_num))
  have hvLower : ∀ᵐ z ∂volume.restrict Q, L ≤ v z :=
    hHeight M hM (hTailNeg.mono fun _ ht => ht.trans_le bot_le) hHighSet
  have hULower : ∀ᵐ z ∂volume.restrict Q, L ≤ U z := by
    filter_upwards [hvLower, ae_restrict_of_ae_restrict_of_subset hQI hRange,
      ae_restrict_of_ae_restrict_of_subset hQO hU.2] with z hz hzu he
    exact hz.trans (hzu.2.trans_eq he)
  have hUC := hU.1.mono hQO
  have he := Measure.eqOn_open_of_ae_eq (hULower.mono fun _ hz => max_eq_left hz)
    (isOpen_Ioo.prod isOpen_ball : IsOpen Q) (hUC.sup continuousOn_const) hUC
  intro z hz
  calc
    κ / 128 * δ ^ β * m = L := by dsimp only [L, M]; ring
    _ ≤ U z := (le_max_right (U z) L).trans_eq (he hz)

/-- Strict positivity on the initial closed unit ball gives a positive
lower bound on the later half slab through the terminal time. -/
theorem nonnegative_solution_positive_to_unit_terminal_time_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ {δ c : ℝ}, 0 < δ → δ ≤ δ₀ → c < -δ →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (u f U : SpaceTime d → ℝ) (p : ℝ≥0∞), 2 ≤ p →
      let I := Ioo (-δ) 0
      let D := ball (0 : Space d) 2
      IsWeakSolution s K I D u f →
      MemLp f 2 (volume.restrict (I ×ˢ D)) →
      (∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ f z) →
      (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
      tailTimeNorm p I s 1 (0 : Space d) u < ∞ →
      IsContinuousRepresentativeOn (Ioo c 0 ×ˢ D) u U →
      (∀ x ∈ closedBall (0 : Space d) 1, 0 < U (-δ, x)) →
      ∀ H : ℝ → Lp ℝ 2 (volume.restrict D),
        ContinuousOn H (Icc (-δ) 0) →
        (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) →
      ∃ L : ℝ, 0 < L ∧
        ∀ z ∈ Ioo (-δ / 2) 0 ×ˢ ball (0 : Space d) (1 / 2), L ≤ U z := by
  obtain ⟨δ₀, β, C, hδ₀, hδ₁, _, hC, hLower⟩ :=
    nonnegative_solution_lower_to_unit_terminal_time_exists hd hs hs₁ hlower hupper
  refine ⟨δ₀, hδ₀, hδ₁, ?_⟩
  intro δ c hδ hδle hc K hK u f U p hp I D hu hf hf₀ hu₀ hTail hU hPos H hH hRep
  let S := closedBall (0 : Space d) 1
  have hCont : ContinuousOn (fun x => U (-δ, x)) S := by
    apply hU.1.comp (continuous_const.prodMk continuous_id).continuousOn
    exact fun x hx => ⟨⟨hc, neg_neg_of_pos hδ⟩, closedBall_subset_ball (by norm_num) hx⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : Space d) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hCont
  have hm : 0 < U (-δ, x) := hPos x hx
  exact ⟨C * δ ^ β * U (-δ, x), by positivity,
    hLower hδ hδle hc K hK u f U p hp hu hf hf₀ hu₀ hTail hU _ hm hmin H hH hRep⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
