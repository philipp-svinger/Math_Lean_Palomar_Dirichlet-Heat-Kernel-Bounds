/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedSolver

/-! Energy bounds for actual solves whose additional source is bounded in
the continuous dual of the compatible parabolic energy space. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Topology InnerProductSpace

private theorem mixedBounds_young (c p x : ℝ) (hc : 0 < c) :
    p * x ≤ (1 / (12 * c)) * x ^ 2 + 3 * c * p ^ 2 := by
  have hden : 0 < 12 * c := mul_pos (by norm_num) hc
  have heq : (1 / (12 * c)) * x ^ 2 + 3 * c * p ^ 2 =
      (x ^ 2 + 36 * c ^ 2 * p ^ 2) / (12 * c) := by
    field_simp [hc.ne']
    ring
  rw [heq]
  apply (le_div_iff₀ hden).mpr
  nlinarith only [sq_nonneg (x - 6 * c * p)]

private theorem mixedBounds_three_pairings
    (c p x k m B y : ℝ) (hc : 0 < c) (hy : y ^ 2 ≤ x ^ 2 + m ^ 2) :
    p * x + m * k + B * y ≤
      (1 / (4 * c)) * (x ^ 2 + m ^ 2) +
        3 * c * (p ^ 2 + k ^ 2 + B ^ 2) := by
  let δ := 1 / (12 * c)
  have hδ : 0 ≤ δ := (one_div_pos.mpr (mul_pos (by norm_num) hc)).le
  have hp : p * x ≤ δ * x ^ 2 + 3 * c * p ^ 2 := mixedBounds_young c p x hc
  have hk : k * m ≤ δ * m ^ 2 + 3 * c * k ^ 2 := mixedBounds_young c k m hc
  have hB : B * y ≤ δ * y ^ 2 + 3 * c * B ^ 2 := mixedBounds_young c B y hc
  have hy' := mul_le_mul_of_nonneg_left hy hδ
  have hn : 0 ≤ δ * (x ^ 2 + m ^ 2) :=
    mul_nonneg hδ (add_nonneg (sq_nonneg x) (sq_nonneg m))
  have hcoeff : 1 / (4 * c) = 3 * δ := by
    dsimp only [δ]
    field_simp [hc.ne']
    ring
  rw [hcoeff]
  nlinarith only [hp, hk, hB, hy', hn]

private theorem energyIntersection_cutoff_dualPair_eq
    {V K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (Q : V →L[ℝ] K) {a b : ℝ}
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (U : EnergyIntersection Q (Ioo a b))
    (u : Lp V 2 (volume.restrict (Ioo a b))) (hU : U.val.1 = u)
    (t : ℝ) (ht : t ∈ Icc a b) :
    (∫ τ in Ioo a b, G τ
      (((U.timeIndicator (Ioo a t) measurableSet_Ioo).val.1 : ℝ → V) τ)) =
        ∫ τ in a..t, G τ (u τ) := by
  have hsub : Ioo a t ⊆ Ioo a b := fun τ hτ => ⟨hτ.1, hτ.2.trans_le ht.2⟩
  have hcut :
      ((U.timeIndicator (Ioo a t) measurableSet_Ioo).val.1 : ℝ → V)
        =ᵐ[volume.restrict (Ioo a b)] (Ioo a t).indicator (u : ℝ → V) := by
    simpa only [hU] using EnergyIntersection.timeIndicator_fst_ae U
      (Ioo a t) measurableSet_Ioo
  calc
    _ = ∫ τ in Ioo a b, (Ioo a t).indicator (fun τ => G τ (u τ)) τ := by
      apply integral_congr_ae
      filter_upwards [hcut] with τ hτ
      rw [hτ]
      by_cases hmem : τ ∈ Ioo a t
      · simp only [indicator_of_mem hmem]
      · simp only [indicator_of_notMem hmem, map_zero]
    _ = ∫ τ in Ioo a t, G τ (u τ) := by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    _ = ∫ τ in a..t, G τ (u τ) := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

/-- An additional L² spatial dual source can be estimated by its identified
energy functional on a time cutoff. The common dual and Hilbert sources
retain their original L² and L¹ norms. -/
theorem energyFunctional_interval_pairing_bound
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (Q : V →L[ℝ] K) {a b : ℝ} (hab : a < b)
    (F₀ G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (u : Lp V 2 (volume.restrict (Ioo a b))) (k h : ℝ → H)
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hh : AEStronglyMeasurable h (volume.restrict (Ioo a b)))
    (U : EnergyIntersection Q (Ioo a b)) (hU : U.val.1 = u)
    (E : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (hE : ∀ W : EnergyIntersection Q (Ioo a b),
      E W = ∫ τ in Ioo a b, G τ ((W.val.1 : ℝ → V) τ))
    (B : ℝ) (hEB : ‖E‖ ≤ B) (M : ℝ)
    (hM : ∀ᵐ τ ∂volume.restrict (Ioo a b), ‖h τ‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc a b) :
    |∫ τ in a..t, (F₀ + G) τ (u τ) + ⟪k τ, h τ⟫_ℝ| ≤
      ‖F₀‖ * ‖u‖ + M * (∫ τ in Ioo a b, ‖k τ‖) +
        B * ‖U.timeIndicator (Ioo a t) measurableSet_Ioo‖ := by
  have hsub : Ioo a t ⊆ Ioo a b := fun τ hτ => ⟨hτ.1, hτ.2.trans_le ht.2⟩
  have hmeasure : volume.restrict (Ioo a t) ≤ volume.restrict (Ioo a b) :=
    Measure.restrict_mono_set volume hsub
  have hi₀ : Integrable (fun τ => F₀ τ (u τ) + ⟪k τ, h τ⟫_ℝ)
      (volume.restrict (Ioo a t)) :=
    (energy_l2Dual_l1H_pairing_bound _ F₀ u k h hk hh M hM).1.mono_measure hmeasure
  have hiG : Integrable (fun τ => G τ (u τ)) (volume.restrict (Ioo a t)) :=
    (dualPair_integrable G u).mono_measure hmeasure
  have hsplit : (∫ τ in a..t, (F₀ + G) τ (u τ) + ⟪k τ, h τ⟫_ℝ) =
      (∫ τ in a..t, F₀ τ (u τ) + ⟪k τ, h τ⟫_ℝ) +
        (∫ τ in a..t, G τ (u τ)) := by
    simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ τ in Ioo a t, (F₀ τ (u τ) + ⟪k τ, h τ⟫_ℝ) + G τ (u τ) := by
        apply integral_congr_ae
        filter_upwards [(Lp.coeFn_add F₀ G).filter_mono (ae_mono hmeasure)] with τ hτ
        simp only [hτ, Pi.add_apply, _root_.add_apply]
        ring
      _ = _ := integral_add hi₀ hiG
  have hbase := energy_l2Dual_l1H_pairing_subinterval_bound
    a b a t hab le_rfl ht.1 ht.2 F₀ u k h hk hh M hM
  let W := U.timeIndicator (Ioo a t) measurableSet_Ioo
  have hcut : E W = ∫ τ in a..t, G τ (u τ) :=
    (hE W).trans (energyIntersection_cutoff_dualPair_eq Q G U u hU t ht)
  have hsource : |∫ τ in a..t, G τ (u τ)| ≤ B * ‖W‖ := by
    rw [← hcut, ← Real.norm_eq_abs]
    exact (E.le_opNorm W).trans (mul_le_mul_of_nonneg_right hEB (norm_nonneg W))
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hbase hsource)

private theorem mixedBounds_enlarge (c H S : ℝ) (hc : 0 < c) (hH : 0 ≤ H)
    (hS : 0 ≤ S) :
    4 * c * (H + 3 * c * S) ≤ 4 * c * (1 + 3 * c) * (H + S) := by
  calc
    _ ≤ 4 * c * ((1 + 3 * c) * H + (1 + 3 * c) * S) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hc.le)
      exact add_le_add
        (by nlinarith only [mul_nonneg hc.le hH])
        (mul_le_mul_of_nonneg_right (by linarith) hS)
    _ = _ := by ring

/-- Actual solutions with an identified, bounded parabolic-energy functional
have a uniform energy bound independent of the L² dual norm of the additional
source. The constant is selected before all forcing and solution data. -/
theorem mixedSource_energy_bound_of_energyFunctional
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hs : 0 ≤ (d : ℝ) + 2 * s) (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D) (hab : a < b) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D),
    ∃ C : ℝ, 0 < C ∧
      ∀ (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (k : ℝ → Lp ℝ 2 (volume.restrict D)) (h₀ : Lp ℝ 2 (volume.restrict D))
        (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
        (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (h : ℝ → Lp ℝ 2 (volume.restrict D))
        (E : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ) (B : ℝ),
      IsParabolicSolutionL1H T A a b (F₀ + G) k h₀ u g h →
      (∀ W : ParabolicEnergy d s D (Ioo a b),
        E W = ∫ τ in Ioo a b, G τ ((W.val.1 : ℝ → HsZero d s D) τ)) →
      ‖E‖ ≤ B →
      ‖u‖ ^ 2 ≤ C * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
        (∫ τ in Ioo a b, ‖k τ‖) ^ 2 + B ^ 2) ∧
      ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 +
        (∫ τ in Ioo a b, ‖k τ‖) ^ 2 + B ^ 2) := by
  intro T A hT
  let R := Real.exp (2 * A.ω * (b - a))
  let C₀ := 1 + ((1 / 2 : ℝ) + A.ω * (b - a) * R) / A.α + R
  have hR : 0 < R := Real.exp_pos _
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hω : 0 ≤ A.ω := A.ω_nonneg
  have hα : 0 < A.α := A.α_pos
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨4 * C₀ * (1 + 3 * C₀), by positivity, ?_⟩
  intro F₀ k h₀ G u g h E B hu hE hEB
  have hrep := hu.parabolicEnergy_representative hs hD hbD hT
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hrep
  have hrepW := Classical.choose_spec hrep
  have hU : U.val.1 = u := (Classical.choose_spec hrepW).1
  have hh : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    (T.inclusion.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).congr
      hu.2.2.2.2.1.symm
  let K := ∫ τ in Ioo a b, ‖k τ‖
  let S := ‖F₀‖ ^ 2 + K ^ 2 + B ^ 2
  have hS : 0 ≤ S := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  let ε := 1 / (4 * C₀)
  let e := 3 * C₀ * S
  have hε : 0 ≤ ε := (one_div_pos.mpr (mul_pos (by norm_num) hC₀)).le
  have he : 0 ≤ e := mul_nonneg (mul_nonneg (by norm_num) hC₀.le) hS
  have hsmall : 4 * C₀ * ε ≤ 1 := by
    have heq : 4 * C₀ * ε = 1 := by
      dsimp only [ε]
      field_simp [hC₀.ne']
    exact heq.le
  have hpair : ∀ M : ℝ, 0 ≤ M → (∀ t ∈ Icc a b, ‖h t‖ ≤ M) →
      ∀ t ∈ Icc a b,
        |∫ τ in a..t, (F₀ + G) τ (u τ) + ⟪k τ, h τ⟫_ℝ| ≤
          ε * (‖u‖ ^ 2 + M ^ 2) + e := by
    intro M hM hb t ht
    have hb' : ∀ᵐ τ ∂volume.restrict (Ioo a b), ‖h τ‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      exact hb τ (Ioo_subset_Icc_self hτ)
    have hp := energyFunctional_interval_pairing_bound
      (V := HsZero d s D) (H := Lp ℝ 2 (volume.restrict D))
      (K := Lp ℝ 2 (volume : Measure (Space d)))
      (parabolicEnergyInclusion d s D) hab F₀ G u k h hu.1 hh U hU E hE B hEB M hb' t ht
    have hcut := hu.energyIntersection_cutoff_sq_le hD hT U hU M hM hb
      (Ioo a t) measurableSet_Ioo
    exact hp.trans (mixedBounds_three_pairings C₀ ‖F₀‖ ‖u‖ K M B
      ‖U.timeIndicator (Ioo a t) measurableSet_Ioo‖ hC₀ hcut)
  have hbound := hu.energy_absorption hab ε e hε he hsmall hpair
  have henlarge : 4 * C₀ * (‖h₀‖ ^ 2 + e) ≤
      (4 * C₀ * (1 + 3 * C₀)) * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 + K ^ 2 + B ^ 2) := by
    have hn := mixedBounds_enlarge C₀ (‖h₀‖ ^ 2) S hC₀ (sq_nonneg _) hS
    dsimp only [e, S] at hn ⊢
    convert hn using 1; ring
  exact ⟨hbound.2.1.trans henlarge, fun t ht => (hbound.2.2 t ht).trans henlarge⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
