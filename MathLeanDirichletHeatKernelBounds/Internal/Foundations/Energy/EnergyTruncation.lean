/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace

/-! Lipschitz contractions of the concrete fractional energy. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A scalar Lipschitz map contracts each fractional-energy integrand. -/
theorem fractionalEnergyIntegrand_comp_lipschitz (s : ℝ) (v : Space d → ℝ)
    {L : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith L F)
    (z : Space d × Space d) :
    fractionalEnergyIntegrand s (F ∘ v) z ≤
      ENNReal.ofReal ((L : ℝ) ^ 2) * fractionalEnergyIntegrand s v z := by
  unfold fractionalEnergyIntegrand
  have h : |F (v z.1) - F (v z.2)| ≤ (L : ℝ) * |v z.1 - v z.2| := by
    simpa [Real.dist_eq] using hF.dist_le_mul (v z.1) (v z.2)
  have hs : (F (v z.1) - F (v z.2)) ^ 2 ≤
      (L : ℝ) ^ 2 * (v z.1 - v z.2) ^ 2 := by
    have hsum : 0 ≤ |F (v z.1) - F (v z.2)| +
        (L : ℝ) * |v z.1 - v z.2| :=
      add_nonneg (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (abs_nonneg _))
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hsum,
      sq_abs (F (v z.1) - F (v z.2)), sq_abs (v z.1 - v z.2)]
  have hden : 0 ≤ ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    ENNReal.ofReal ((F (v z.1) - F (v z.2)) ^ 2 /
      ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal (((L : ℝ) ^ 2 * (v z.1 - v z.2) ^ 2) /
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hs hden)
    _ = _ := by
      rw [mul_div_assoc, ENNReal.ofReal_mul (sq_nonneg (L : ℝ))]

/-- The global or local energy of a scalar Lipschitz composition. -/
theorem fractionalEnergy_comp_lipschitz (s : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ) {L : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith L F) :
    fractionalEnergy s D U (F ∘ v) ≤
      ENNReal.ofReal ((L : ℝ) ^ 2) * fractionalEnergy s D U v := by
  unfold fractionalEnergy
  change (∫⁻ z in energyInteraction D U, fractionalEnergyIntegrand s (F ∘ v) z
      ∂(volume : Measure (Space d × Space d))) ≤
    ENNReal.ofReal ((L : ℝ) ^ 2) *
      (∫⁻ z in energyInteraction D U, fractionalEnergyIntegrand s v z
        ∂(volume : Measure (Space d × Space d)))
  calc
    _ ≤ ∫⁻ z in energyInteraction D U,
        ENNReal.ofReal ((L : ℝ) ^ 2) * fractionalEnergyIntegrand s v z
        ∂(volume : Measure (Space d × Space d)) :=
      lintegral_mono (fractionalEnergyIntegrand_comp_lipschitz s v hF)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]

/-- Composition by a zero-preserving Lipschitz map preserves concrete Hˢ. -/
theorem MemHs.comp_lipschitz (s : ℝ) {v : Space d → ℝ}
    (hv : MemHs s v) {L : NNReal} {F : ℝ → ℝ}
    (hF : LipschitzWith L F) (h0 : F 0 = 0) : MemHs s (F ∘ v) := by
  refine ⟨hF.comp_memLp h0 hv.1, ?_⟩
  exact lt_of_le_of_lt (fractionalEnergy_comp_lipschitz s univ univ v hF)
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hv.2)

/-- A zero-preserving Lipschitz composition gives a legal zero-exterior graph element. -/
def HsZero.comp_lipschitz (s : ℝ) (D : Set (Space d)) (u : HsZero d s D)
    {L : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith L F) (h0 : F 0 = 0) :
    HsZero d s D :=
  HsZero.ofMemHs s D (F ∘ (Hs.toL2 s (u : Hs d s)))
    ((Hs.memHs_rep s (u : Hs d s)).comp_lipschitz s hF h0)
    (by
      filter_upwards [HsZero.exterior_ae_zero s D u] with x hx
      simpa [Function.comp, h0] using congrArg F hx)

/-- The constructed graph element represents the intended scalar composition. -/
theorem HsZero.comp_lipschitz_ae (s : ℝ) (D : Set (Space d)) (u : HsZero d s D)
    {L : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith L F) (h0 : F 0 = 0) :
    (Hs.toL2 s (HsZero.comp_lipschitz s D u hF h0 : Hs d s) : Space d → ℝ)
      =ᵐ[volume] F ∘ (Hs.toL2 s (u : Hs d s) : Space d → ℝ) :=
  Hs.ofMemHs_ae s _ ((Hs.memHs_rep s (u : Hs d s)).comp_lipschitz s hF h0)

/-- The scalar positive part. -/
def positivePart (a : ℝ) : ℝ := max a 0

/-- Scalar negative part, always nonnegative. -/
def negativePart (a : ℝ) : ℝ := max (-a) 0

/-- The positive part is a contraction fixing zero. -/
theorem positivePart_lipschitz : LipschitzWith 1 positivePart := by
  change LipschitzWith 1 (fun a : ℝ => max a 0)
  exact (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max_const 0

theorem negativePart_lipschitz : LipschitzWith 1 negativePart := by
  change LipschitzWith 1 (fun a : ℝ => max (-a) 0)
  exact (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).neg.max_const 0

theorem MemHs.positivePart (s : ℝ) {v : Space d → ℝ} (hv : MemHs s v) :
    MemHs s (positivePart ∘ v) :=
  hv.comp_lipschitz s positivePart_lipschitz (by
    change max (0 : ℝ) 0 = 0
    simp)

theorem MemHs.negativePart (s : ℝ) {v : Space d → ℝ} (hv : MemHs s v) :
    MemHs s (negativePart ∘ v) :=
  hv.comp_lipschitz s negativePart_lipschitz (by
    change max (-(0 : ℝ)) 0 = 0
    simp)

theorem MemHs.abs (s : ℝ) {v : Space d → ℝ} (hv : MemHs s v) :
    MemHs s (fun x => |v x|) := by
  have hF : LipschitzWith 1 (fun a : ℝ => |a|) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
  exact hv.comp_lipschitz s hF (abs_zero)

theorem fractionalEnergy_positivePart_le (s : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ) :
    fractionalEnergy s D U (positivePart ∘ v) ≤ fractionalEnergy s D U v := by
  simpa using fractionalEnergy_comp_lipschitz s D U v positivePart_lipschitz

theorem fractionalEnergy_negativePart_le (s : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ) :
    fractionalEnergy s D U (negativePart ∘ v) ≤ fractionalEnergy s D U v := by
  simpa using fractionalEnergy_comp_lipschitz s D U v negativePart_lipschitz

theorem fractionalEnergy_abs_le (s : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ) :
    fractionalEnergy s D U (fun x => |v x|) ≤ fractionalEnergy s D U v := by
  have hF : LipschitzWith 1 (fun a : ℝ => |a|) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
  change fractionalEnergy s D U ((fun a : ℝ => |a|) ∘ v) ≤
    fractionalEnergy s D U v
  simpa using fractionalEnergy_comp_lipschitz s D U v hF

/-- Clipping between two bounds that straddle zero. -/
def clip (lo hi a : ℝ) : ℝ := max (min a hi) lo

theorem clip_lipschitz (lo hi : ℝ) : LipschitzWith 1 (clip lo hi) := by
  change LipschitzWith 1 (fun a : ℝ => max (min a hi) lo)
  exact ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min_const hi).max_const lo

theorem MemHs.clip (s : ℝ) {v : Space d → ℝ} (hv : MemHs s v)
    {lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    MemHs s (clip lo hi ∘ v) :=
  hv.comp_lipschitz s (clip_lipschitz lo hi) (by
    change max (min 0 hi) lo = 0
    simp [min_eq_left hhi, max_eq_left hlo])

theorem fractionalEnergy_clip_le (s : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ) (lo hi : ℝ) :
    fractionalEnergy s D U (clip lo hi ∘ v) ≤ fractionalEnergy s D U v := by
  simpa using fractionalEnergy_comp_lipschitz s D U v (clip_lipschitz lo hi)

/-- The shifted positive part fixes zero when the level is nonnegative. -/
def levelPositivePart (k a : ℝ) : ℝ := max (a - k) 0

theorem levelPositivePart_lipschitz (k : ℝ) :
    LipschitzWith 1 (levelPositivePart k) := by
  have hshift : LipschitzWith 1 (fun a : ℝ => a - k) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp [Real.dist_eq]
  change LipschitzWith 1 (fun a : ℝ => max (a - k) 0)
  exact hshift.max_const 0

theorem MemHs.levelPositivePart (s : ℝ) {v : Space d → ℝ} (hv : MemHs s v)
    {k : ℝ} (hk : 0 ≤ k) : MemHs s (levelPositivePart k ∘ v) :=
  hv.comp_lipschitz s (levelPositivePart_lipschitz k) (by
    change max (0 - k) 0 = 0
    simp [max_eq_right (by linarith : -k ≤ 0)])

theorem fractionalEnergy_levelPositivePart_le (s : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ) (k : ℝ) :
    fractionalEnergy s D U (levelPositivePart k ∘ v) ≤ fractionalEnergy s D U v := by
  simpa using fractionalEnergy_comp_lipschitz s D U v (levelPositivePart_lipschitz k)

def HsZero.positivePart (s : ℝ) (D : Set (Space d)) (u : HsZero d s D) :
    HsZero d s D :=
  HsZero.comp_lipschitz s D u positivePart_lipschitz (by
    change max (0 : ℝ) 0 = 0
    simp)

def HsZero.negativePart (s : ℝ) (D : Set (Space d)) (u : HsZero d s D) :
    HsZero d s D :=
  HsZero.comp_lipschitz s D u negativePart_lipschitz (by
    change max (-(0 : ℝ)) 0 = 0
    simp)

/-- The zero-exterior positive part has the expected representative. -/
theorem HsZero.positivePart_ae (s : ℝ) (D : Set (Space d)) (u : HsZero d s D) :
    (Hs.toL2 s (HsZero.positivePart s D u : Hs d s) : Space d → ℝ)
      =ᵐ[volume] Internal.positivePart ∘ (Hs.toL2 s (u : Hs d s) : Space d → ℝ) :=
  HsZero.comp_lipschitz_ae s D u positivePart_lipschitz (by
    simp [Internal.positivePart])

def HsZero.abs (s : ℝ) (D : Set (Space d)) (u : HsZero d s D) :
    HsZero d s D := by
  have hF : LipschitzWith 1 (fun a : ℝ => |a|) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
  exact HsZero.comp_lipschitz s D u hF abs_zero

def HsZero.clip (s : ℝ) (D : Set (Space d)) (u : HsZero d s D)
    {lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) : HsZero d s D :=
  HsZero.comp_lipschitz s D u (clip_lipschitz lo hi) (by
    change max (min 0 hi) lo = 0
    simp [min_eq_left hhi, max_eq_left hlo])

def HsZero.levelPositivePart (s : ℝ) (D : Set (Space d))
    (u : HsZero d s D) {k : ℝ} (hk : 0 ≤ k) : HsZero d s D :=
  HsZero.comp_lipschitz s D u (levelPositivePart_lipschitz k) (by
    change max (0 - k) 0 = 0
    simp [max_eq_right (by linarith : -k ≤ 0)])

/-- The increment inequality for positive-part comparison tests. -/
theorem positivePart_increment (a b : ℝ) :
    (a - b) * (positivePart a - positivePart b) ≥
      (positivePart a - positivePart b) ^ 2 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp only [positivePart, max_eq_left ha, max_eq_left hb]
    nlinarith
  · have hb' : b ≤ 0 := le_of_not_ge hb
    simp only [positivePart, max_eq_left ha, max_eq_right hb']
    nlinarith
  · have ha' : a ≤ 0 := le_of_not_ge ha
    simp only [positivePart, max_eq_right ha', max_eq_left hb]
    nlinarith
  · have ha' : a ≤ 0 := le_of_not_ge ha
    have hb' : b ≤ 0 := le_of_not_ge hb
    simp [positivePart, max_eq_right ha', max_eq_right hb']

/-- With `v₋ = max (-v, 0)`, the mixed increment has the opposite sign. -/
theorem negativePart_increment (a b : ℝ) :
    (a - b) * (negativePart a - negativePart b) ≤
      -(negativePart a - negativePart b) ^ 2 := by
  have h := positivePart_increment (-a) (-b)
  change (-a - -b) * (negativePart a - negativePart b) ≥
    (negativePart a - negativePart b) ^ 2 at h
  nlinarith

theorem levelPositivePart_increment (k a b : ℝ) :
    (a - b) * (levelPositivePart k a - levelPositivePart k b) ≥
      (levelPositivePart k a - levelPositivePart k b) ^ 2 := by
  have h := positivePart_increment (a - k) (b - k)
  change ((a - k) - (b - k)) *
      (levelPositivePart k a - levelPositivePart k b) ≥
      (levelPositivePart k a - levelPositivePart k b) ^ 2 at h
  convert h using 1; ring

/-- Testing an elliptic form by the positive part dominates its own energy. -/
theorem energyForm_positivePart_le (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) :
    energyForm K t (positivePart ∘ v) (positivePart ∘ v) ≤
      energyForm K t v (positivePart ∘ v) := by
  let p := positivePart ∘ v
  have hp : MemHs s p := hv.positivePart s
  have hpp := energyIntegrand_integrable hd hK hlambda hLambda t p p hp hp
  have hvp := energyIntegrand_integrable hd hK hlambda hLambda t v p hv hp
  have hpoint (z : Space d × Space d) :
      energyIntegrand K t p p z ≤ energyIntegrand K t v p z := by
    have hs := positivePart_increment (v z.1) (v z.2)
    have hk : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
    change (p z.1 - p z.2) * (p z.1 - p z.2) * (K t z.1 z.2).toReal ≤
      (v z.1 - v z.2) * (p z.1 - p z.2) * (K t z.1 z.2).toReal
    dsimp [p, Function.comp] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hk]
  have hint : (∫ z : Space d × Space d, energyIntegrand K t p p z) ≤
      ∫ z : Space d × Space d, energyIntegrand K t v p z :=
    integral_mono hpp hvp hpoint
  rw [energyForm_eq_productIntegral hd hK hlambda hLambda t p p hp hp,
    energyForm_eq_productIntegral hd hK hlambda hLambda t v p hv hp]
  exact mul_le_mul_of_nonneg_left hint (by norm_num)

/-- The comparison inequality holds for the actual zero-exterior graph test. -/
theorem hsEnergyForm_positivePart_le {D : Set (Space d)} (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (u : HsZero d s D) :
    hsEnergyForm K t (HsZero.positivePart s D u : Hs d s)
        (HsZero.positivePart s D u : Hs d s) ≤
      hsEnergyForm K t (u : Hs d s) (HsZero.positivePart s D u : Hs d s) := by
  have hp := HsZero.positivePart_ae s D u
  unfold hsEnergyForm
  rw [energyForm_congr_ae K t hp hp,
    energyForm_congr_ae K t Filter.EventuallyEq.rfl hp]
  exact energyForm_positivePart_le hd hK hlambda hLambda t _ (Hs.memHs_rep s _)

end MathLeanDirichletHeatKernelBounds.Internal
