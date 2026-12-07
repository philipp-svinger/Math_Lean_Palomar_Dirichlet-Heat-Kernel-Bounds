/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedWeakLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceApproximation

/-! Bounded-source solves, strict mixed-source absorption, and strong energy-path limits. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Subtraction cancels the common Hilbert source and initial datum. This is
the equation to which mixed-source difference estimates will be applied. -/
theorem IsParabolicSolutionL1H.sub_common_data
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
    {F G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → H} {h₀ : H}
    {u w : Lp V 2 (volume.restrict (Ioo a b))}
    {g e : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h z : ℝ → H}
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (hw : IsParabolicSolutionL1H T A a b G k h₀ w e z) :
    IsParabolicSolutionL1H T A a b (F - G) 0 0 (u - w) (g - e) (h - z) := by
  refine ⟨integrable_zero _ _ _, ?_, ?_, hu.2.2.2.1.sub hw.2.2.2.1, ?_, ?_⟩
  · simpa only [sub_self] using HasMixedEnergyTimeDerivative.sub T a b u w g e k k
      hu.1 hw.1 hu.2.1 hw.2.1
  · rw [map_sub, ← hu.2.2.1, ← hw.2.2.1]
    abel
  · filter_upwards [hu.2.2.2.2.1, hw.2.2.2.2.1, Lp.coeFn_sub u w]
      with t ht hz he
    simp only [Pi.sub_apply] at he ⊢
    rw [he, map_sub, ht, hz]
  · simp only [Pi.sub_apply, hu.2.2.2.2.2, hw.2.2.2.2.2, sub_self]

/-- A vanishing two-index forcing remainder makes actual solves with common
data strongly Cauchy in L²V and uniformly Cauchy in H. The source hypothesis
is the localized small-ε pairing estimate, not convergence of sources or
time derivatives in L²V*. The concrete strict mixed-source specialization is
`mixedSource_approximating_cauchy`. -/
theorem parabolic_approximations_cauchy_of_pairing_absorption
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (k : ℝ → H) (h₀ : H)
    (G : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (u : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
    (g : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (h : ℕ → ℝ → H)
    (hu : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n))
    (hpair : ∀ ε : ℝ, 0 < ε → ∃ e : ℕ × ℕ → ℝ,
      (∀ j, 0 ≤ e j) ∧ Tendsto e (atTop ×ˢ atTop) (𝓝 0) ∧
      ∀ (n m : ℕ) (M : ℝ), 0 ≤ M →
        (∀ t ∈ Icc a b, ‖h n t - h m t‖ ≤ M) →
        ∀ t ∈ Icc a b, |∫ τ in a..t, (G n - G m) τ ((u n - u m) τ)| ≤
          ε * (‖u n - u m‖ ^ 2 + M ^ 2) + e (n, m)) :
    CauchySeq u ∧ UniformCauchySeqOn h atTop (Icc a b) := by
  let R := Real.exp (2 * A.ω * (b - a))
  let C := 1 + ((1 / 2 : ℝ) + A.ω * (b - a) * R) / A.α + R
  have hR : 0 < R := Real.exp_pos _
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hω : 0 ≤ A.ω := A.ω_nonneg
  have hα : 0 < A.α := A.α_pos
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε := 1 / (4 * C)
  have hε : 0 < ε := one_div_pos.mpr (mul_pos (by norm_num) hC)
  have hsmall : 4 * C * ε ≤ 1 := by
    have heq : 4 * C * ε = 1 := by dsimp only [ε]; field_simp
    exact heq.le
  obtain ⟨e, he0, he, hp⟩ := hpair ε hε
  apply energy_cauchy_of_vanishing_remainder u h (fun j => 4 * C * e j)
    (by simpa only [mul_zero] using he.const_mul (4 * C))
  intro n m
  have hd : IsParabolicSolutionL1H T A a b (G n - G m) 0 0
      (u n - u m) (g n - g m) (h n - h m) := by
    simpa only [add_sub_add_left_eq_sub] using (hu n).sub_common_data (hu m)
  have hb := hd.energy_absorption hab ε (e (n, m)) hε.le (he0 (n, m)) hsmall
    (by
      intro M hM hh t ht
      simpa only [Pi.zero_apply, inner_zero_left, add_zero] using hp n m M hM hh t ht)
  simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, Pi.sub_apply]
    using hb.2

/-- Construct solutions of every bounded approximation with the same dual
source, integrable Hilbert source, and arbitrary Hilbert initial datum.
The spatial dual pairing holds simultaneously for all energy vectors.
The original mixed norm controls the sources, and finite admissible lower
exponents give convergence even when an original exponent is infinite.
This theorem does not assert convergence of the solutions themselves. -/
theorem mixedSource_approximating_solutions
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D))) (A : MeasurableEnergyForm T)
    (hab : a < b) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (hs : 0 < s) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    ∃ (Q P : ℝ≥0∞)
      (G : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (u : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧ 1 ≤ P ∧ P ≤ r ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s ∧
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
          G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
            (T.inclusion v) x) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox (hf.mk f) n) ≤
          mixedLpNorm q r (Ioo a b) D f) ∧
      Tendsto (fun n => mixedLpNorm Q P (Ioo a b) D
        (fun z => boundedSourceApprox (hf.mk f) n z - f z)) atTop (𝓝 0) ∧
      (q ≠ ∞ → r ≠ ∞ → Tendsto (fun n => mixedLpNorm q r (Ioo a b) D
        (fun z => boundedSourceApprox (hf.mk f) n z - f z)) atTop (𝓝 0)) ∧
      (∀ n m, IsParabolicSolutionL1H T A a b (G n - G m) 0 0
        (u n - u m) (g n - g m) (h n - h m)) := by
  obtain ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP, ha, ht, htf⟩ :=
    mixedSource_ae_bounded_approximation hs hd q r hq hr hgap a b D hbD f hf hN
  have hex (n : ℕ) := boundedSource_dual_memLp (a := a) (b := b) T hD hbD
    (boundedSourceApprox (hf.mk f) n) (ha n).1.aestronglyMeasurable n
      (Eventually.of_forall (ha n).2.1)
  choose G hG hGn using hex
  have hsolve (n : ℕ) : ∃ (u : Lp V 2 (volume.restrict (Ioo a b)))
      (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ u g h := by
    obtain ⟨u, ⟨g, h, hu⟩, _⟩ :=
      parabolic_exists_unique_l1H T A a b hab (F₀ + G n) k hk h₀
    exact ⟨u, g, h, hu⟩
  choose u g h hu using hsolve
  refine ⟨Q, P, G, u, g, h, hQ1, hQq, hQ, hP1, hPr, hP, hQP, ?_, ht, htf, ?_⟩
  · intro n
    exact ⟨hu n, (hG n).mono (fun _ ht => ht.2), (ha n).2.2.2⟩
  · intro n m
    simpa only [add_sub_add_left_eq_sub] using (hu n).sub_common_data (hu m)

/-- A finite L¹-time L²-space source has actual Bochner-integrable Hilbert
sections, with exactly its original mixed norm. Only product a.e.
measurability is required. -/
theorem mixedSource_L1L2_sections {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hN : mixedLpNorm 1 2 I D f < ∞) :
    ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
      Integrable k (volume.restrict I) ∧
      (∀ᵐ t ∂volume.restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => f (t, x))) ∧
      ENNReal.ofReal (∫ t in I, ‖k t‖) = mixedLpNorm 1 2 I D f := by
  let ψ := hf.mk f
  let k := l2Slice (volume.restrict D) ψ
  have hm : StronglyMeasurable k :=
    stronglyMeasurable_l2Slice (volume.restrict D) ψ hf.measurable_mk
  have hNe : mixedLpNorm 1 2 I D ψ = mixedLpNorm 1 2 I D f :=
    (mixedLpNorm_congr_ae 1 2 I D hf.ae_eq_mk).symm
  have hfin := ae_lt_top_of_ennreal_eLpNorm_lt_top (volume.restrict I) 1
    (by norm_num) (fun t => eLpNorm (fun x => ψ (t, x)) 2 (volume.restrict D))
    (hNe.trans_lt hN)
  have hrep : ∀ᵐ t ∂volume.restrict I,
      (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => ψ (t, x)) :=
    hfin.mono fun t ht => l2Slice_ae (volume.restrict D) ψ t ht
  have he : eLpNorm k 1 (volume.restrict I) = mixedLpNorm 1 2 I D f := by
    rw [← hNe]
    apply eLpNorm_congr_eNorm_ae hm.aestronglyMeasurable
      (measurable_spatial_eLpNorm 2 D ψ hf.measurable_mk).aestronglyMeasurable
    filter_upwards [hrep] with t ht
    rw [eNorm_eq_self, Lp.eNorm_def, eLpNorm_congr_ae ht]
  have hk : Integrable k (volume.restrict I) :=
    memLp_one_iff_integrable.mp (by rwa [memLp_iff_eLpNorm_of_ne_zero (p := 1) (by norm_num), he])
  refine ⟨k, hk, ?_, ?_⟩
  · filter_upwards [hrep, ae_slices_of_ae_spacetime_restrict hf.ae_eq_mk] with t ht ht'
    have ht' : (fun x => f (t, x)) =ᵐ[volume.restrict D] (fun x => ψ (t, x)) := ht'
    exact ht.trans ht'.symm
  · rw [ofReal_integral_norm_eq_lintegral_eNorm hk,
      ← eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable, he]

/-- On finite cylinders the range q ≥ 1, r ≥ 2 embeds into L¹(H).
This includes arbitrary Lᵖ-time L∞-space sources, with p below two, and
retains the original mixed norm and the exact finite-measure factors. -/
theorem mixedSource_hilbert_sections {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (hbD : Bornology.IsBounded D) (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 2 ≤ r)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞) :
    ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
      Integrable k (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => f (t, x))) ∧
      ENNReal.ofReal (∫ t in Ioo a b, ‖k t‖) ≤
        volume D ^ (1 / 2 - 1 / r.toReal) *
          mixedLpNorm q r (Ioo a b) D f *
          volume (Ioo a b) ^ (1 - 1 / q.toReal) := by
  let I := Ioo a b
  have hI : volume I < ∞ :=
    (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self).measure_lt_top
  have hD : volume D < ∞ := hbD.measure_lt_top
  have hqinv : 1 / q.toReal ≤ 1 := by
    by_cases hqt : q = ∞
    · simp [hqt]
    · simpa using one_div_le_one_div_of_le (by norm_num)
        ((ENNReal.toReal_le_toReal (by norm_num) hqt).mpr hq)
  have hrinv : 1 / r.toReal ≤ 1 / 2 := by
    by_cases hrt : r = ∞
    · simp [hrt]
    · exact one_div_le_one_div_of_le (by norm_num)
        ((ENNReal.toReal_le_toReal (by norm_num) hrt).mpr hr)
  have hbound : mixedLpNorm 1 2 I D f ≤
      volume D ^ (1 / 2 - 1 / r.toReal) * mixedLpNorm q r I D f *
        volume I ^ (1 - 1 / q.toReal) := by
    have ht := mixedLpNorm_time_embedding 1 q 2 le_rfl hq I hI D
      (hf.mk f) hf.measurable_mk
    have hs := mixedLpNorm_space_embedding q 2 r hq (by norm_num) hr I D hD
      (hf.mk f) hf.measurable_mk
    have h := ht.trans (mul_le_mul' hs le_rfl)
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one,
      ← mixedLpNorm_congr_ae 1 2 I D hf.ae_eq_mk,
      ← mixedLpNorm_congr_ae q r I D hf.ae_eq_mk] using h
  have hfinite : mixedLpNorm 1 2 I D f < ∞ := hbound.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hrinv) hD.ne) hN)
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hqinv) hI.ne))
  obtain ⟨k, hk, hrep, he⟩ := mixedSource_L1L2_sections f hf hfinite
  exact ⟨k, hk, hrep, he.trans_le hbound⟩

/-- Replace the Hilbert source norm in the proved solution estimate by a
quantitative data bound. This is used after the mixed-norm embedding. -/
theorem parabolic_l1H_energy_bound_of_integral_norm_le
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
    {F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → H} {h₀ : H} {u : Lp V 2 (volume.restrict (Ioo a b))}
    {g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h : ℝ → H}
    (hab : a < b) (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (M : ℝ) (hM : (∫ t in Ioo a b, ‖k t‖) ≤ M) :
    let R := Real.exp (2 * A.ω * (b - a))
    let C := 1 + 2 * R + 4 * A.ω * (b - a) * R
    let B := 2 * A.α * C * ‖h₀‖ ^ 2 + C ^ 2 * ‖F‖ ^ 2 +
      2 * A.α * R * C * M ^ 2
    A.α ^ 2 * ‖u‖ ^ 2 ≤ B ∧
      ∀ t ∈ Icc a b, A.α * ‖h t‖ ^ 2 ≤
        2 * A.α * R * ‖h₀‖ ^ 2 + 2 * R * B + 2 * R * ‖F‖ ^ 2 +
          4 * A.α * R ^ 2 * M ^ 2 := by
  dsimp only
  have hα := A.α_pos.le
  have hω := A.ω_nonneg
  have htime : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hnorm : 0 ≤ ∫ t in Ioo a b, ‖k t‖ := integral_nonneg fun _ => norm_nonneg _
  have hsq : (∫ t in Ioo a b, ‖k t‖) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ hnorm hM 2
  obtain ⟨hv, hh⟩ := parabolic_l1H_energy_bound hab hu
  constructor
  · exact hv.trans (by gcongr)
  · intro t ht
    exact (hh t ht).trans (by gcongr)

/-- Actual solvability for q ≥ 1, r ≥ 2 function sources, with a common
L² dual source, L¹ Hilbert source and arbitrary Hilbert initial datum.
The added source is constructed from the spacetime function. Its norm bound
uses the original exponents, including infinity; no L² dual derivative of
the resulting solution is assumed. The remaining r < 2 strict-gap range
requires the general mixed energy-limit construction. -/
theorem parabolic_exists_unique_hilbert_mixed_source
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D))) (A : MeasurableEnergyForm T)
    (hab : a < b) (hbD : Bornology.IsBounded D)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 2 ≤ r)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k₀ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk₀ : Integrable k₀ (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    let M := (volume D ^ (1 / 2 - 1 / r.toReal) *
      mixedLpNorm q r (Ioo a b) D f *
      volume (Ioo a b) ^ (1 - 1 / q.toReal)).toReal
    ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
      Integrable k (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => f (t, x))) ∧
      (∫ t in Ioo a b, ‖k t‖) ≤ M ∧
      (∫ t in Ioo a b, ‖(k₀ + k) t‖) ≤ (∫ t in Ioo a b, ‖k₀ t‖) + M ∧
      ∃! u : Lp V 2 (volume.restrict (Ioo a b)),
        ∃ (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (h : ℝ → Lp ℝ 2 (volume.restrict D)),
          IsParabolicSolutionL1H T A a b F₀ (k₀ + k) h₀ u g h := by
  intro M
  obtain ⟨k, hk, hrep, hb⟩ := mixedSource_hilbert_sections hbD q r hq hr f hf hN
  have hqinv : 1 / q.toReal ≤ 1 := by
    by_cases hqt : q = ∞
    · simp [hqt]
    · simpa using one_div_le_one_div_of_le (by norm_num)
        ((ENNReal.toReal_le_toReal (by norm_num) hqt).mpr hq)
  have hrinv : 1 / r.toReal ≤ 1 / 2 := by
    by_cases hrt : r = ∞
    · simp [hrt]
    · exact one_div_le_one_div_of_le (by norm_num)
        ((ENNReal.toReal_le_toReal (by norm_num) hrt).mpr hr)
  have hfin : volume D ^ (1 / 2 - 1 / r.toReal) *
      mixedLpNorm q r (Ioo a b) D f *
      volume (Ioo a b) ^ (1 - 1 / q.toReal) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hrinv) hbD.measure_lt_top.ne) hN)
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hqinv)
        (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self).measure_lt_top.ne)
  have hb' : (∫ t in Ioo a b, ‖k t‖) ≤ M := by
    have h := ENNReal.toReal_mono hfin.ne hb
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at h
  refine ⟨k, hk, hrep, hb', ?_,
    parabolic_exists_unique_l1H T A a b hab F₀ (k₀ + k) (hk₀.add hk) h₀⟩
  calc
    (∫ t in Ioo a b, ‖(k₀ + k) t‖) ≤
        ∫ t in Ioo a b, ‖k₀ t‖ + ‖k t‖ :=
      integral_mono (hk₀.add hk).norm (hk₀.norm.add hk.norm) (fun _ => norm_add_le _ _)
    _ = (∫ t in Ioo a b, ‖k₀ t‖) + ∫ t in Ioo a b, ‖k t‖ :=
      integral_add hk₀.norm hk.norm
    _ ≤ _ := add_le_add le_rfl hb'

set_option maxHeartbeats 200000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option backward.isDefEq.respectTransparency false in
set_option maxSynthPendingDepth 5 in
/-- A solved zero-exterior energy path belongs to the compatible parabolic
energy intersection. Its representative retains every section of the actual
continuous trace; no L² dual derivative of the total source is required. -/
theorem IsParabolicSolutionL1H.energyIntersection
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hs : 0 ≤ (d : ℝ) + 2 * s) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    ∀ {T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))}
      {A : MeasurableEnergyForm T},
    T.inclusion = HsZero.toL2DomainCLM s D →
    ∀ {F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
      {k : ℝ → Lp ℝ 2 (volume.restrict D)} {h₀ : Lp ℝ 2 (volume.restrict D)}
      {u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))}
      {g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
      {h : ℝ → Lp ℝ 2 (volume.restrict D)},
    IsParabolicSolutionL1H T A a b F k h₀ u g h →
    ∃ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U w ∧
      (∀ t x, x ∉ D → w (t, x) = 0) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => w (t, x)) = h t) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT F k h₀ u g h hu
  have hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (u t)) := by
    simpa only [hT, HsZero.toL2DomainCLM_apply] using hu.2.2.2.2.1
  let up : ℝ → HsZero d s D := u
  have hup : MemLp up 2 (volume.restrict (Ioo a b)) := Lp.memLp u
  have hh : ContinuousOn h (Icc a b) := hu.2.2.2.1
  have hex0 := energyRepresentative_zeroExterior (d := d) (s := s) (a := a) (b := b)
    hs D hD hbD
  have hex1 := hex0 up
  have hex2 := hex1 hup
  have hex3 := hex2 h
  have hex4 := hex3 hh
  have hex5 := hex4 hae
  obtain ⟨w, hw, hw0, hsec, hrep, _, _, hN, _⟩ := hex5
  have hz : w =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.compl)] with z hz
    exact hw0 z.1 z.2 hz.2
  have hN' : mixedLpNorm ∞ 2 (Ioo a b) univ w < ∞ := by
    rwa [mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 (Ioo a b) D hD w hz]
  have hrep' : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (parabolicEnergyInclusion d s D (u t) : Space d → ℝ) =ᵐ[volume]
        (fun x => w (t, x)) := hrep.mono fun _ ht => ht.symm
  have ho0 := EnergyIntersection.of_representative (d := d) (V := HsZero d s D)
    (I := Ioo a b) (parabolicEnergyInclusion d s D) u w
  have ho1 := ho0 hw
  have ho2 := ho1 hrep'
  have ho3 := ho2 hN'
  obtain ⟨U, hU, hwU⟩ := ho3
  exact ⟨U, w, hU, hwU, hw0, hsec⟩

set_option maxHeartbeats 800000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
/-- Identify the L² dual pairing of a represented energy path with its
absolutely integrable spacetime source pairing. This connects bounded-source
solves to convergence in the parabolic energy dual. -/
theorem parabolicEnergy_dualPair_eq_spacetime
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (f : SpaceTime d → ℝ)
    (hG : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      G t v = ∫ x in D, f (t, x) * (HsZero.toL2Domain s D v) x)
    (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ)
    (hw : ParabolicEnergy.Represents U w)
    (hi : Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D))) :
    (∫ t in I, G t (U.val.1 t)) = ∫ z in I ×ˢ D, f z * w z := by
  have hsource : (fun t => G t (U.val.1 t)) =ᵐ[volume.restrict I]
      (fun t => ∫ x in D, f (t, x) * w (t, x)) := by
    filter_upwards [hG, hw.2] with t hGt hwt
    rw [hGt (U.val.1 t)]
    have hsec : (HsZero.toL2Domain s D (U.val.1 t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => w (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ D
        (parabolicEnergyInclusion d s D (U.val.1 t))).trans
          (hwt.filter_mono (ae_mono Measure.restrict_le_self))
    apply integral_congr_ae
    filter_upwards [hsec] with x hx
    rw [hx]
  rw [integral_congr_ae hsource, spacetime_restrict_eq_prod] at ⊢
  rw [spacetime_restrict_eq_prod] at hi
  exact (integral_prod _ hi).symm

private theorem max_sq_le_add_sq (x y : ℝ) : (max x y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with hle | hle
  · rw [max_eq_right hle]
    linarith [sq_nonneg x]
  · rw [max_eq_left hle]
    linarith [sq_nonneg y]

set_option maxHeartbeats 50000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- A measurable cutoff is controlled by the energy component and any a.e.
domain-H trace bound, without requiring a time derivative of either path. -/
theorem parabolicEnergy_cutoff_sq_le_of_trace_bound
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (hD : MeasurableSet D) (U : ParabolicEnergy d s D I)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hae : h =ᵐ[volume.restrict I]
      (fun t => HsZero.toL2Domain s D (U.val.1 t)))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᵐ t ∂volume.restrict I, ‖h t‖ ≤ M)
    (S : Set ℝ) (hS : MeasurableSet S) :
    ‖U.timeIndicator S hS‖ ^ 2 ≤ ‖U.val.1‖ ^ 2 + M ^ 2 := by
  have hn : ‖U.timeIndicator S hS‖ ≤ max ‖U.val.1‖ M :=
    (EnergyIntersection.norm_timeIndicator_le U S hS).trans
      (parabolicEnergy_norm_le_of_trace_bound hD U h hae M hM hb)
  have hsq : ‖U.timeIndicator S hS‖ ^ 2 ≤ (max ‖U.val.1‖ M) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (le_max_of_le_left (norm_nonneg U.val.1))).mpr hn
  exact hsq.trans (max_sq_le_add_sq ‖U.val.1‖ M)

set_option maxHeartbeats 100000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual continuous trace controls the norm of every measurable time
cutoff of the compatible energy path. No derivative of the cutoff is used. -/
theorem IsParabolicSolutionL1H.energyIntersection_cutoff_sq_le
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    {T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))}
    {A : MeasurableEnergyForm T}
    {F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → Lp ℝ 2 (volume.restrict D)} {h₀ : Lp ℝ 2 (volume.restrict D)}
    {u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))}
    {g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {h : ℝ → Lp ℝ 2 (volume.restrict D)}
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (hD : MeasurableSet D) (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (U : ParabolicEnergy d s D (Ioo a b)) (hU : U.val.1 = u)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ t ∈ Icc a b, ‖h t‖ ≤ M)
    (S : Set ℝ) (hS : MeasurableSet S) :
    ‖U.timeIndicator S hS‖ ^ 2 ≤ ‖u‖ ^ 2 + M ^ 2 := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  have hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (U.val.1 t)) := by
    simpa only [hU, hT, HsZero.toL2DomainCLM_apply] using hu.2.2.2.2.1
  have hb' : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖h t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hb t (Ioo_subset_Icc_self ht)
  simpa only [hU] using parabolicEnergy_cutoff_sq_le_of_trace_bound hD U h hae M hM hb' S hS

set_option maxHeartbeats 100000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- Local absorption in the parabolic energy norm implies actual solution
energy control, with arbitrary H initial data and an L¹H source. Constants
are fixed by the form and interval before the absorption error is supplied. -/
theorem IsParabolicSolutionL1H.parabolicEnergy_absorption
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    {T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))}
    {A : MeasurableEnergyForm T}
    {F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → Lp ℝ 2 (volume.restrict D)} {h₀ : Lp ℝ 2 (volume.restrict D)}
    {u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))}
    {g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {h : ℝ → Lp ℝ 2 (volume.restrict D)}
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (hab : a < b) (hD : MeasurableSet D)
    (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (U : ParabolicEnergy d s D (Ioo a b)) (hU : U.val.1 = u) :
    let R := Real.exp (2 * A.ω * (b - a))
    let C := 1 + ((1 / 2 : ℝ) + A.ω * (b - a) * R) / A.α + R
    ∀ (ε e : ℝ), 0 ≤ ε → 0 ≤ e → 4 * C * ε ≤ 1 →
      (∀ t ∈ Icc a b,
        |∫ τ in a..t, F τ (u τ) + inner ℝ (k τ) (h τ)| ≤
          ε * ‖U.timeIndicator (Ioo a t) measurableSet_Ioo‖ ^ 2 + e) →
      0 < C ∧ ‖u‖ ^ 2 ≤ 4 * C * (‖h₀‖ ^ 2 + e) ∧
        ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ 4 * C * (‖h₀‖ ^ 2 + e) := by
  intro R C ε e hε he hsmall hpair
  apply hu.energy_absorption hab ε e hε he hsmall
  intro M hM hb t ht
  have hcut : ‖U.timeIndicator (Ioo a t) measurableSet_Ioo‖ ^ 2 ≤ ‖u‖ ^ 2 + M ^ 2 :=
    hu.energyIntersection_cutoff_sq_le hD hT U hU M hM hb (Ioo a t) measurableSet_Ioo
  have hbound : ε * ‖U.timeIndicator (Ioo a t) measurableSet_Ioo‖ ^ 2 + e ≤
      ε * (‖u‖ ^ 2 + M ^ 2) + e :=
    add_le_add (mul_le_mul_of_nonneg_left hcut hε) (le_refl e)
  exact le_trans (hpair t ht) hbound

set_option maxHeartbeats 50000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- Integrate the actual spatial dual difference over a time interval using
the identified L² energy component of the represented path. -/
theorem parabolicEnergy_dualPairDifference_interval_eq
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (G H : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (U : ParabolicEnergy d s D (Ioo a b))
    (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))) (hU : U.val.1 = u)
    (t : ℝ) (hat : a ≤ t) :
    (∫ τ in Ioo a t, ParabolicEnergy.dualPairDifference G H U τ) =
      ∫ τ in a..t, (G - H) τ (u τ) := by
  rw [intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]
  have heq : ParabolicEnergy.dualPairDifference G H U =
      (fun τ => (G - H) τ (u τ)) :=
    congrArg (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
      fun τ => (G - H) τ (v τ)) hU
  exact congrArg (fun p : ℝ → ℝ => ∫ τ in Ioo a t, p τ) heq

set_option maxHeartbeats 50000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- A minimal represented energy path for an actual solution. The stronger
all-time section conclusion remains available from `energyIntersection`. -/
theorem IsParabolicSolutionL1H.parabolicEnergy_representative
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hs : 0 ≤ (d : ℝ) + 2 * s) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))}
    {A : MeasurableEnergyForm T} (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    {F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → Lp ℝ 2 (volume.restrict D)} {h₀ : Lp ℝ 2 (volume.restrict D)}
    {u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))}
    {g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {h : ℝ → Lp ℝ 2 (volume.restrict D)}
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h) :
    ∃ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U w := by
  let hex := hu.energyIntersection hs hD hbD hT
  let U := Classical.choose hex
  let hexw := Classical.choose_spec hex
  let w := Classical.choose hexw
  have hw := Classical.choose_spec hexw
  exact ⟨U, w, hw.1, hw.2.1⟩

set_option maxHeartbeats 150000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual bounded-source solves with common dual and L¹ Hilbert forcing
and common arbitrary H initial data converge in the Cauchy sense in both
energy components. This covers the full strict mixed gap, including infinite
exponents, without convergence of the spatial duals or time derivatives. -/
theorem mixedSource_approximating_cauchy {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : MeasurableSet D) (hDB : D ⊆ Metric.ball x₀ R)
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T) (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D)) (h₀ : Lp ℝ 2 (volume.restrict D))
    (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (u : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
    (hu : ∀ n, IsParabolicSolutionL1H T A (t₀ - R ^ (2 * s)) t₀
      (F₀ + G n) k h₀ (u n) (g n) (h n))
    (hG : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀),
      ∀ v : HsZero d s D,
        G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x) :
    CauchySeq u ∧ UniformCauchySeqOn h atTop (Icc (t₀ - R ^ (2 * s)) t₀) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let a := t₀ - R ^ (2 * s)
  have hab : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hsd : 0 ≤ (d : ℝ) + 2 * s :=
    add_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hs.1.le)
  have hbD : Bornology.IsBounded D := Metric.isBounded_ball.subset hDB
  apply parabolic_approximations_cauchy_of_pairing_absorption T A hab F₀ k h₀ G u g h hu
  intro ε hε
  let hlocal := mixedSource_local_dualPair_absorption hs hd q r hq hr hgap
    R hR t₀ x₀ D hDB f hf hN ε hε
  let e : ℕ × ℕ → ℝ := Classical.choose hlocal
  have he := Classical.choose_spec hlocal
  refine ⟨e, he.1, he.2.1, ?_⟩
  intro n m M hM hh t ht
  have hdif : IsParabolicSolutionL1H T A a t₀ (G n - G m) 0 0
      (u n - u m) (g n - g m) (h n - h m) := by
    simpa only [add_sub_add_left_eq_sub] using (hu n).sub_common_data (hu m)
  let hex := hdif.parabolicEnergy_representative hsd hD hbD hT
  let U : ParabolicEnergy d s D (Ioo a t₀) := Classical.choose hex
  let hexw := Classical.choose_spec hex
  let w : SpaceTime d → ℝ := Classical.choose hexw
  have hw := Classical.choose_spec hexw
  have hU : U.val.1 = u n - u m := hw.1
  have hsub : Ioo a t ⊆ Ioo a t₀ := fun τ hτ => ⟨hτ.1, hτ.2.trans_le ht.2⟩
  have hp := (he.2.2 G hG n m U w hw.2 (Ioo a t) measurableSet_Ioo hsub).2
  have heq := parabolicEnergy_dualPairDifference_interval_eq (G n) (G m) U
    (u n - u m) hU t ht.1
  have hp' : |∫ τ in a..t, (G n - G m) τ ((u n - u m) τ)| ≤
      ε * ‖U.timeIndicator (Ioo a t) measurableSet_Ioo‖ ^ 2 + e (n, m) := by
    exact (congrArg abs heq).symm.le.trans hp
  have hh' : ∀ τ ∈ Icc a t₀, ‖(h n - h m) τ‖ ≤ M := hh
  have hcut := hdif.energyIntersection_cutoff_sq_le hD hT U hU M hM hh'
    (Ioo a t) measurableSet_Ioo
  exact hp'.trans (add_le_add (mul_le_mul_of_nonneg_left hcut hε.le) (le_refl _))

set_option maxHeartbeats 100000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- Parabolic-energy absorption on a genuine restricted solution. The
represented energy component is only assumed to agree a.e. with the
original energy path on the subinterval. Its H trace is the original trace. -/
theorem IsParabolicSolutionL1H.short_parabolicEnergy_absorption
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    {T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))}
    {A : MeasurableEnergyForm T}
    {F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → Lp ℝ 2 (volume.restrict D)} {h₀ : Lp ℝ 2 (volume.restrict D)}
    {u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))}
    {g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {h : ℝ → Lp ℝ 2 (volume.restrict D)}
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (hab : a < b) (hD : MeasurableSet D)
    (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (c e : ℝ) (hac : a ≤ c) (hce : c < e) (heb : e ≤ b)
    (U : ParabolicEnergy d s D (Ioo c e))
    (hU : (U.val.1 : ℝ → HsZero d s D) =ᵐ[volume.restrict (Ioo c e)]
      (u : ℝ → HsZero d s D)) :
    let R := Real.exp (2 * A.ω * (e - c))
    let C := 1 + ((1 / 2 : ℝ) + A.ω * (e - c) * R) / A.α + R
    ∀ (ε δ : ℝ), 0 ≤ ε → 0 ≤ δ → 4 * C * ε ≤ 1 →
      (∀ t ∈ Icc c e,
        |∫ τ in c..t, F τ (u τ) + inner ℝ (k τ) (h τ)| ≤
          ε * ‖U.timeIndicator (Ioo c t) measurableSet_Ioo‖ ^ 2 + δ) →
      0 < C ∧ (∫ τ in c..e, ‖u τ‖ ^ 2) ≤ 4 * C * (‖h c‖ ^ 2 + δ) ∧
        ∀ t ∈ Icc c e, ‖h t‖ ^ 2 ≤ 4 * C * (‖h c‖ ^ 2 + δ) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  intro R C ε δ hε hδ hsmall hpair
  have hsub : Ioo c e ⊆ Ioo a b := fun τ hτ => ⟨hac.trans_lt hτ.1, hτ.2.trans_le heb⟩
  have hae : h =ᵐ[volume.restrict (Ioo c e)]
      (fun τ => HsZero.toL2Domain s D (U.val.1 τ)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu.2.2.2.2.1, hU]
      with τ hτ huτ
    rw [huτ]
    simpa only [hT, HsZero.toL2DomainCLM_apply] using hτ
  have hE : ‖U.val.1‖ ^ 2 = ∫ τ in c..e, ‖u τ‖ ^ 2 :=
    energyPath_sq_norm_eq_of_restriction hce.le U.val.1 hU
  apply hu.short_energy_absorption hab c e hac hce heb ε δ hε hδ hsmall
  intro M hM hh t ht
  have hb : ∀ᵐ τ ∂volume.restrict (Ioo c e), ‖h τ‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact hh τ (Ioo_subset_Icc_self hτ)
  have hcut := parabolicEnergy_cutoff_sq_le_of_trace_bound hD U h hae M hM hb
    (Ioo c t) measurableSet_Ioo
  have hcut' : ‖U.timeIndicator (Ioo c t) measurableSet_Ioo‖ ^ 2 ≤
      (∫ τ in c..e, ‖u τ‖ ^ 2) + M ^ 2 :=
    hcut.trans (add_le_add hE.le (le_refl _))
  exact (hpair t ht).trans (add_le_add (mul_le_mul_of_nonneg_left hcut' hε) (le_refl δ))

set_option maxHeartbeats 100000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- Construct genuinely restricted approximations on every positive closed
subinterval. Their energy paths remain Cauchy and their actual traces remain
uniformly Cauchy, including at the restart time. -/
theorem mixedSource_approximating_short_cauchy {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : MeasurableSet D) (hDB : D ⊆ Metric.ball x₀ R)
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T) (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D)) (h₀ : Lp ℝ 2 (volume.restrict D))
    (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (u : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
    (hu : ∀ n, IsParabolicSolutionL1H T A (t₀ - R ^ (2 * s)) t₀
      (F₀ + G n) k h₀ (u n) (g n) (h n))
    (hG : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀),
      ∀ v : HsZero d s D,
        G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x)
    (c e : ℝ) (hac : t₀ - R ^ (2 * s) ≤ c) (_hce : c < e) (het : e ≤ t₀) :
    ∃ u' : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo c e)),
      (∀ n, (u' n : ℝ → HsZero d s D) =ᵐ[volume.restrict (Ioo c e)]
        (u n : ℝ → HsZero d s D)) ∧
      CauchySeq u' ∧ UniformCauchySeqOn h atTop (Icc c e) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hc := mixedSource_approximating_cauchy hs hd q r hq hr hgap
    R hR t₀ x₀ D hD hDB T A hT f hf hN F₀ k h₀ G u g h hu hG
  have hsub : Ioo c e ⊆ Ioo (t₀ - R ^ (2 * s)) t₀ := fun τ hτ =>
    ⟨hac.trans_lt hτ.1, hτ.2.trans_le het⟩
  let hex := energyPath_restrict_cauchy hsub u hc.1
  let u' := Classical.choose hex
  have hu' := Classical.choose_spec hex
  exact ⟨u', hu'.2, hu'.1,
    hc.2.mono (fun τ hτ => ⟨hac.trans hτ.1, hτ.2.trans het⟩)⟩

set_option maxHeartbeats 100000 in
-- Set the elaboration budget for the mixed-source estimates and energy pairings.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual bounded-approximation family has a strong L²V and uniform-H
limit in the full strict mixed range. The limit has the genuine continuous
H trace, compatibility, and prescribed initial datum. No limiting dual
derivative is asserted; passing the mixed weak equation is a separate step.
Such approximation families are constructed by `mixedSource_approximating_solutions`. -/
theorem mixedSource_approximating_energy_limit {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : MeasurableSet D) (hDB : D ⊆ Metric.ball x₀ R)
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T) (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D)) (h₀ : Lp ℝ 2 (volume.restrict D))
    (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (u : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
    (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
    (hu : ∀ n, IsParabolicSolutionL1H T A (t₀ - R ^ (2 * s)) t₀
      (F₀ + G n) k h₀ (u n) (g n) (h n))
    (hG : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀),
      ∀ v : HsZero d s D,
        G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x) :
    ∃ (uLimit : Lp (HsZero d s D) 2 (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
      (hLimit : ℝ → Lp ℝ 2 (volume.restrict D)),
      Tendsto u atTop (𝓝 uLimit) ∧
      TendstoUniformlyOn h hLimit atTop (Icc (t₀ - R ^ (2 * s)) t₀) ∧
      ContinuousOn hLimit (Icc (t₀ - R ^ (2 * s)) t₀) ∧
      hLimit =ᵐ[volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)]
        (fun t => T.inclusion (uLimit t)) ∧ hLimit (t₀ - R ^ (2 * s)) = h₀ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hab : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hc := mixedSource_approximating_cauchy hs hd q r hq hr hgap
    R hR t₀ x₀ D hD hDB T A hT f hf hN F₀ k h₀ G u g h hu hG
  apply energyPath_limit_of_cauchy T (t₀ - R ^ (2 * s)) t₀ hab u h
    (fun n => (hu n).2.2.2.1) (fun n => (hu n).2.2.2.2.1) hc.1 hc.2 h₀
  have heq : (fun n => h n (t₀ - R ^ (2 * s))) = (fun _ : ℕ => h₀) :=
    funext fun n => (hu n).2.2.2.2.2
  rw [heq]
  exact tendsto_const_nhds

end MathLeanDirichletHeatKernelBounds.Internal.Variational
