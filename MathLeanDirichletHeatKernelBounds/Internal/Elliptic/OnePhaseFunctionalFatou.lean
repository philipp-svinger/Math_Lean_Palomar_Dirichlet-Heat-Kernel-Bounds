/-
Copyright (c) 2026. All rights reserved.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseLowerSemicontinuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Fatou estimates for the one-phase global `Hˢ` functional. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ}

/-- Positivity-phase volume is lower semicontinuous for the canonical
representatives of global `Hˢ` elements under almost-everywhere convergence. -/
theorem onePhase_positiveVolume_liminf_of_ae
    (D : Set (Space d)) {s : ℝ} (u : ℕ → Hs d s) (v : Hs d s)
    (hD : MeasurableSet D)
    (hae : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => (Hs.toL2 s (u n) : Space d → ℝ) x) atTop
        (𝓝 ((Hs.toL2 s v : Space d → ℝ) x))) :
    (volume : Measure (Space d)) (D ∩
      {x | 0 < (Hs.toL2 s v : Space d → ℝ) x}) ≤
      liminf (fun n => (volume : Measure (Space d)) (D ∩
        {x | 0 < (Hs.toL2 s (u n) : Space d → ℝ) x})) atTop := by
  let umodel : ℕ → Space d → ℝ := fun n =>
    ((Hs.memHs_rep s (u n)).1.aestronglyMeasurable.aemeasurable).mk
      (Hs.toL2 s (u n) : Space d → ℝ)
  let vmodel : Space d → ℝ :=
    ((Hs.memHs_rep s v).1.aestronglyMeasurable.aemeasurable).mk
      (Hs.toL2 s v : Space d → ℝ)
  have humodel (n : ℕ) : Measurable (umodel n) := by
    dsimp [umodel]
    exact ((Hs.memHs_rep s (u n)).1.aestronglyMeasurable.aemeasurable).measurable_mk
  have hvmodel : Measurable vmodel := by
    dsimp [vmodel]
    exact (Hs.memHs_rep s v).1.aestronglyMeasurable.aemeasurable.measurable_mk
  have hurep (n : ℕ) :
      (Hs.toL2 s (u n) : Space d → ℝ) =ᵐ[volume] umodel n := by
    dsimp [umodel]
    exact (Hs.memHs_rep s (u n)).1.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hvrep : (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume] vmodel := by
    dsimp [vmodel]
    exact (Hs.memHs_rep s v).1.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hmodels : ∀ᵐ x ∂(volume : Measure (Space d)),
      ∀ n, (Hs.toL2 s (u n) : Space d → ℝ) x = umodel n x :=
    ae_all_iff.mpr hurep
  have hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => umodel n x) atTop (𝓝 (vmodel x)) := by
    filter_upwards [hae, hmodels, hvrep] with x hx hseq hv
    rw [← hv]
    exact hx.congr' (Filter.Eventually.of_forall fun n => hseq n)
  have htargetSet :
      (D ∩ {x | 0 < (Hs.toL2 s v : Space d → ℝ) x}) =ᵐ[volume]
        (D ∩ {x | 0 < vmodel x}) := by
    filter_upwards [hvrep] with x hx
    simp [hx]
  have htargetMeasure :
      (volume : Measure (Space d)) (D ∩ {x | 0 < vmodel x}) =
        (volume : Measure (Space d))
          (D ∩ {x | 0 < (Hs.toL2 s v : Space d → ℝ) x}) :=
    measure_congr htargetSet.symm
  have hphaseSet (n : ℕ) :
      (D ∩ {x | 0 < (Hs.toL2 s (u n) : Space d → ℝ) x}) =ᵐ[volume]
        (D ∩ {x | 0 < umodel n x}) := by
    filter_upwards [hurep n] with x hx
    simp [hx]
  have hphaseMeasure (n : ℕ) :
      (volume : Measure (Space d)) (D ∩ {x | 0 < umodel n x}) =
        (volume : Measure (Space d))
          (D ∩ {x | 0 < (Hs.toL2 s (u n) : Space d → ℝ) x}) :=
    measure_congr (hphaseSet n).symm
  have hbase := onePhase_positiveVolume_liminf D umodel vmodel hD humodel
    hvmodel hconv
  calc
    (volume : Measure (Space d))
        (D ∩ {x | 0 < (Hs.toL2 s v : Space d → ℝ) x}) =
      (volume : Measure (Space d)) (D ∩ {x | 0 < vmodel x}) :=
        htargetMeasure.symm
    _ ≤ liminf (fun n => (volume : Measure (Space d))
        (D ∩ {x | 0 < umodel n x})) atTop := hbase
    _ = liminf (fun n => (volume : Measure (Space d))
        (D ∩ {x | 0 < (Hs.toL2 s (u n) : Space d → ℝ) x})) atTop := by
      congr 1
      funext n
      exact hphaseMeasure n

/-- The full double-kernel energy of the canonical representative of a global
`Hˢ` element equals twice the project's half-normalized energy form. The
integral is the literal `ENNReal` pair integral and needs no finiteness premise. -/
theorem onePhase_globalHs_kernelEnergy_eq_ofReal
    (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (v : Hs d s) :
    (∫⁻ z : Space d × Space d,
      ENNReal.ofReal (((Hs.toL2 s v : Space d → ℝ) z.1 -
        (Hs.toL2 s v : Space d → ℝ) z.2) ^ 2) *
        K t z.1 z.2 ∂(volume : Measure (Space d × Space d))) =
      ENNReal.ofReal (2 * hsEnergyForm K t v v) := by
  let f : Space d → ℝ := Hs.toL2 s v
  have hf : MemHs s f := Hs.memHs_rep s v
  have hfi := energyIntegrand_integrable hd hK hlower hupper t f f hf hf
  have hnonneg : 0 ≤ᵐ[(volume : Measure (Space d × Space d))]
      energyIntegrand K t f f := by
    filter_upwards with z
    change 0 ≤ (f z.1 - f z.2) * (f z.1 - f z.2) * (K t z.1 z.2).toReal
    rw [show (f z.1 - f z.2) * (f z.1 - f z.2) =
      (f z.1 - f z.2) ^ 2 by ring]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hdiag : ∀ᵐ z ∂(volume : Measure (Space d × Space d)), z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa [diagonal] using volume_diagonal_eq_zero hd
  have hpair :
      (fun z : Space d × Space d =>
        ENNReal.ofReal ((f z.1 - f z.2) ^ 2) * K t z.1 z.2) =ᵐ[
          (volume : Measure (Space d × Space d))]
      (fun z => ENNReal.ofReal (energyIntegrand K t f f z)) := by
    filter_upwards [hdiag] with z hxy
    have hfinite := kernel_ne_top_offDiagonal hK t hxy
    have hsource : energyIntegrand K t f f z =
        (f z.1 - f z.2) ^ 2 * (K t z.1 z.2).toReal := by
      simp only [energyIntegrand]
      ring
    rw [hsource, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_toReal hfinite]
  have hbridge := ofReal_integral_eq_lintegral_ofReal hfi hnonneg
  have hform :
      (∫ z : Space d × Space d, energyIntegrand K t f f z) =
        2 * hsEnergyForm K t v v := by
    unfold hsEnergyForm
    rw [energyForm_eq_productIntegral hd hK hlower hupper t f f hf hf]
    ring
  calc
    _ = ∫⁻ z : Space d × Space d,
        ENNReal.ofReal (energyIntegrand K t f f z) ∂volume :=
      lintegral_congr_ae hpair
    _ = ENNReal.ofReal
        (∫ z : Space d × Space d, energyIntegrand K t f f z) := hbridge.symm
    _ = ENNReal.ofReal (2 * hsEnergyForm K t v v) := congrArg ENNReal.ofReal hform

private theorem onePhase_sum_fatou_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β)
    {P : ℕ → α → ℝ≥0∞} {Q : ℕ → β → ℝ≥0∞} {p : α → ℝ≥0∞} {q : β → ℝ≥0∞}
    (hP : ∀ n, Measurable (P n)) (hQ : ∀ n, Measurable (Q n))
    (hp : Measurable p) (hq : Measurable q)
    (hpLim : ∀ᵐ x ∂μ, p x ≤ liminf (fun n => P n x) atTop)
    (hqLim : ∀ᵐ x ∂ν, q x ≤ liminf (fun n => Q n x) atTop) {C : ℝ≥0∞}
    (hBound : ∀ n, (∫⁻ x, P n x ∂μ) + (∫⁻ x, Q n x ∂ν) ≤ C) :
    (∫⁻ x, p x ∂μ) + (∫⁻ x, q x ∂ν) ≤ C := by
  let F (n : ℕ) : α ⊕ β → ℝ≥0∞ := Sum.elim (P n) (Q n)
  let f : α ⊕ β → ℝ≥0∞ := Sum.elim p q
  let τ := μ.map Sum.inl + ν.map Sum.inr
  have hF (n : ℕ) : Measurable (F n) := (hP n).sumElim (hQ n)
  have hf : Measurable f := hp.sumElim hq
  have hSet : MeasurableSet {z | f z ≤ liminf (fun n => F n z) atTop} :=
    measurableSet_le hf (Measurable.liminf hF)
  have hAE : ∀ᵐ z ∂τ, f z ≤ liminf (fun n => F n z) atTop := by
    rw [show τ = μ.map Sum.inl + ν.map Sum.inr from rfl, ae_add_measure_iff]
    constructor
    · rw [ae_map_iff measurable_inl.aemeasurable hSet]
      exact hpLim
    · rw [ae_map_iff measurable_inr.aemeasurable hSet]
      exact hqLim
  have hIntegral {P₀ : α → ℝ≥0∞} {Q₀ : β → ℝ≥0∞}
      (h : Measurable (Sum.elim P₀ Q₀)) :
      (∫⁻ z, Sum.elim P₀ Q₀ z ∂τ) = (∫⁻ x, P₀ x ∂μ) + ∫⁻ x, Q₀ x ∂ν := by
    dsimp [τ]
    rw [lintegral_add_measure, lintegral_map h measurable_inl, lintegral_map h measurable_inr]
    rfl
  calc
    _ = ∫⁻ z, f z ∂τ := (hIntegral hf).symm
    _ ≤ liminf (fun n => ∫⁻ z, F n z ∂τ) atTop :=
      (lintegral_mono_ae hAE).trans (lintegral_liminf_le' (fun n => (hF n).aemeasurable))
    _ ≤ C := Filter.liminf_le_of_frequently_le (Frequently.of_forall fun n =>
      (hIntegral (hF n)).trans_le (hBound n))

private theorem onePhase_measurable_kernel_phase_bound
    (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (t : ℝ) {A : Set (Space d × Space d)} {D : Set (Space d)} (hD : MeasurableSet D)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (hconv : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (M : ℝ) {C : ℝ≥0∞}
    (hBound : ∀ n, (∫⁻ z in A, ENNReal.ofReal ((u n z.1 - u n z.2) ^ 2) * K t z.1 z.2) +
      ENNReal.ofReal M * volume (D ∩ {x | 0 < u n x}) ≤ C) :
    (∫⁻ z in A, ENNReal.ofReal ((v z.1 - v z.2) ^ 2) * K t z.1 z.2) +
      ENNReal.ofReal M * volume (D ∩ {x | 0 < v x}) ≤ C := by
  let P (f : Space d → ℝ) (z : Space d × Space d) :=
    ENNReal.ofReal ((f z.1 - f z.2) ^ 2) * K t z.1 z.2
  let Q (f : Space d → ℝ) :=
    (D ∩ {x | 0 < f x}).indicator (fun _ => ENNReal.ofReal M)
  have hP (f : Space d → ℝ) (hf : Measurable f) : Measurable (P f) :=
    (ENNReal.measurable_ofReal.comp
      (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2)).mul
      (kernel_measurable_fixedTime hK t)
  have hPos (f : Space d → ℝ) (hf : Measurable f) : MeasurableSet (D ∩ {x | 0 < f x}) :=
    hD.inter (measurableSet_Ioi.preimage hf)
  have hQ (f : Space d → ℝ) (hf : Measurable f) : Measurable (Q f) :=
    measurable_const.indicator (hPos f hf)
  have hQint (f : Space d → ℝ) (hf : Measurable f) :
      (∫⁻ x, Q f x) = ENNReal.ofReal M * volume (D ∩ {x | 0 < f x}) :=
    lintegral_indicator_const (hPos f hf) _
  have hdiag : ∀ᵐ z ∂(volume : Measure (Space d × Space d)), z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa [diagonal] using volume_diagonal_eq_zero hd
  have hpair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      P v z ≤ liminf (fun n => P (u n) z) atTop := by
    have hc : (fun x => Tendsto (fun n => u n x) atTop (𝓝 (v x))) =ᵐ[volume]
        (fun _ => True) := by
      filter_upwards [hconv] with x hx
      exact propext ⟨fun _ => trivial, fun _ => hx⟩
    rw [space_pair_volume_eq_prod] at hdiag ⊢
    filter_upwards [ae_pair_of_ae hc hc, hdiag] with z hz hxy
    have hx : Tendsto (fun n => u n z.1) atTop (𝓝 (v z.1)) := hz.1.symm ▸ trivial
    have hy : Tendsto (fun n => u n z.2) atTop (𝓝 (v z.2)) := hz.2.symm ▸ trivial
    have hT : Tendsto (fun n => P (u n) z) atTop (𝓝 (P v z)) :=
      ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal ((hx.sub hy).pow 2))
        (Or.inr (kernel_ne_top_offDiagonal hK t hxy)) tendsto_const_nhds
        (Or.inr ENNReal.ofReal_ne_top)
    exact hT.liminf_eq.ge
  have hphase : ∀ᵐ x ∂volume, Q v x ≤ liminf (fun n => Q (u n) x) atTop := by
    filter_upwards [hconv] with x hx
    by_cases hxD : x ∈ D
    · by_cases hvx : 0 < v x
      · have hT : Tendsto (fun n => Q (u n) x) atTop (𝓝 (ENNReal.ofReal M)) := by
          apply tendsto_const_nhds.congr'
          filter_upwards [hx.eventually (lt_mem_nhds hvx)] with n hn
          simp [Q, hxD, hn]
        rw [hT.liminf_eq]
        simp [Q, hxD, hvx]
      · simp [Q, hxD, hvx]
    · simp [Q, hxD]
  have h := onePhase_sum_fatou_bound (volume.restrict A) volume
    (fun n => hP (u n) (hu n)) (fun n => hQ (u n) (hu n)) (hP v hv) (hQ v hv)
    (ae_restrict_of_ae hpair) hphase
    (fun n => by rw [hQint (u n) (hu n)]; exact hBound n)
  rw [← hQint v hv]
  exact h

private theorem onePhase_kernel_phase_congr {A : Set (Space d × Space d)} {D : Set (Space d)}
    (K : Kernel d) (t M : ℝ) {u v : Space d → ℝ} (h : u =ᵐ[volume] v) :
    (∫⁻ z in A, ENNReal.ofReal ((u z.1 - u z.2) ^ 2) * K t z.1 z.2) +
        ENNReal.ofReal M * volume (D ∩ {x | 0 < u x}) =
      (∫⁻ z in A, ENNReal.ofReal ((v z.1 - v z.2) ^ 2) * K t z.1 z.2) +
        ENNReal.ofReal M * volume (D ∩ {x | 0 < v x}) := by
  have hPair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)), u z.1 = v z.1 ∧ u z.2 = v z.2 := by
    rw [space_pair_volume_eq_prod]
    exact ae_pair_of_ae h h
  have hPhase : (D ∩ {x | 0 < u x}) =ᵐ[volume] (D ∩ {x | 0 < v x}) := by
    filter_upwards [h] with x hx
    simp [hx]
  rw [measure_congr hPhase]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hPair] with z hz
  rw [hz.1, hz.2]

theorem onePhase_kernel_phase_bound
    (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (t : ℝ) {A : Set (Space d × Space d)} {D : Set (Space d)} (hD : MeasurableSet D)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) volume) (hv : AEMeasurable v volume)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (M : ℝ) {C : ℝ≥0∞}
    (hBound : ∀ n, (∫⁻ z in A, ENNReal.ofReal ((u n z.1 - u n z.2) ^ 2) * K t z.1 z.2) +
      ENNReal.ofReal M * volume (D ∩ {x | 0 < u n x}) ≤ C) :
    (∫⁻ z in A, ENNReal.ofReal ((v z.1 - v z.2) ^ 2) * K t z.1 z.2) +
      ENNReal.ofReal M * volume (D ∩ {x | 0 < v x}) ≤ C := by
  let U := fun n => (hu n).mk (u n)
  let V := hv.mk v
  have hmodels : ∀ᵐ x ∂volume, ∀ n, u n x = U n x := ae_all_iff.mpr (fun n => (hu n).ae_eq_mk)
  have hUV : ∀ᵐ x ∂volume, Tendsto (fun n => U n x) atTop (𝓝 (V x)) := by
    filter_upwards [hae, hmodels, hv.ae_eq_mk] with x hSeq huEq hvEq
    have heq : V x = v x := hvEq.symm
    rw [heq]
    exact hSeq.congr' (Eventually.of_forall huEq)
  rw [onePhase_kernel_phase_congr (A := A) (D := D) K t M hv.ae_eq_mk]
  apply onePhase_measurable_kernel_phase_bound hd hK t hD U V
    (fun n => (hu n).measurable_mk) hv.measurable_mk hUV M
  intro n
  rw [← onePhase_kernel_phase_congr (A := A) (D := D) K t M (hu n).ae_eq_mk]
  exact hBound n

theorem onePhase_phase_mul_ofReal {D : Set (Space d)} (hD : volume D < ∞)
    (f : Space d → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ENNReal.ofReal M * volume (D ∩ {x | 0 < f x}) =
      ENNReal.ofReal (M * (volume (D ∩ {x | 0 < f x})).toReal) := by
  rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal]
  exact ((measure_mono inter_subset_left).trans_lt hD).ne

/-- A bounded sequence of global `Hˢ` competitors satisfies lower
semicontinuity of the full global energy plus the strict positivity-phase cost.
Only the phase is restricted to `D`; the kernel term here is the full-space
kernel energy. -/
theorem onePhase_globalHs_functional_le_of_ae_and_bound
    (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : MeasurableSet D)
    (hDfin : (volume : Measure (Space d)) D < ⊤)
    (M C : ℝ) (hM : 0 ≤ M) (u : ℕ → Hs d s) (v : Hs d s)
    (hae : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => (Hs.toL2 s (u n) : Space d → ℝ) x) atTop
        (𝓝 ((Hs.toL2 s v : Space d → ℝ) x)))
    (hbudget : ∀ n,
      2 * hsEnergyForm K t (u n) (u n) +
        M * ((volume : Measure (Space d))
          (D ∩ {x | 0 < (Hs.toL2 s (u n) : Space d → ℝ) x})).toReal ≤ C) :
    2 * hsEnergyForm K t v v +
      M * ((volume : Measure (Space d))
        (D ∩ {x | 0 < (Hs.toL2 s v : Space d → ℝ) x})).toReal ≤ C := by
  let rep (w : Hs d s) : Space d → ℝ := Hs.toL2 s w
  have hEnergy (w : Hs d s) : 0 ≤ 2 * hsEnergyForm K t w w := by
    have h := energyForm_lower_bound hd hK hlower hupper t (Hs.toL2 s w : Space d → ℝ)
      (Hs.memHs_rep s w)
    exact mul_nonneg (by norm_num) ((mul_nonneg (half_pos hlower).le ENNReal.toReal_nonneg).trans h)
  have hCostNonneg (w : Hs d s) : 0 ≤ 2 * hsEnergyForm K t w w +
      M * (volume (D ∩ {x | 0 < rep w x})).toReal :=
    add_nonneg (hEnergy w) (mul_nonneg hM ENNReal.toReal_nonneg)
  have hCost (w : Hs d s) :
      (∫⁻ z in (univ : Set (Space d × Space d)),
        ENNReal.ofReal ((rep w z.1 - rep w z.2) ^ 2) * K t z.1 z.2) +
      ENNReal.ofReal M * volume (D ∩ {x | 0 < rep w x}) =
      ENNReal.ofReal (2 * hsEnergyForm K t w w + M * (volume (D ∩ {x | 0 < rep w x})).toReal) := by
    have hEq := onePhase_globalHs_kernelEnergy_eq_ofReal hd hK hlower hupper t w
    change (∫⁻ z : Space d × Space d, ENNReal.ofReal ((rep w z.1 - rep w z.2) ^ 2) * K t z.1 z.2) =
      ENNReal.ofReal (2 * hsEnergyForm K t w w) at hEq
    rw [Measure.restrict_univ, hEq, onePhase_phase_mul_ofReal hDfin (rep w) hM,
      ENNReal.ofReal_add (hEnergy w) (mul_nonneg hM ENNReal.toReal_nonneg)]
  have hBudget (n : ℕ) :
      (∫⁻ z in (univ : Set (Space d × Space d)),
        ENNReal.ofReal ((rep (u n) z.1 - rep (u n) z.2) ^ 2) * K t z.1 z.2) +
      ENNReal.ofReal M * volume (D ∩ {x | 0 < rep (u n) x}) ≤ ENNReal.ofReal C := by
    rw [hCost (u n)]
    exact ENNReal.ofReal_le_ofReal (hbudget n)
  have h := onePhase_kernel_phase_bound hd hK t hD (fun n => rep (u n)) (rep v)
    (fun n => (Hs.memHs_rep s (u n)).1.aestronglyMeasurable.aemeasurable)
    (Hs.memHs_rep s v).1.aestronglyMeasurable.aemeasurable hae M hBudget
  rw [hCost v] at h
  simpa only [ENNReal.toReal_ofReal (hCostNonneg v),
    ENNReal.toReal_ofReal ((hCostNonneg (u 0)).trans (hbudget 0))]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end MathLeanDirichletHeatKernelBounds.Internal

end
