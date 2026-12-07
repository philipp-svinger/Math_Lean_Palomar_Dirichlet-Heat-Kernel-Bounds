/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffNearBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffFarBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalCommutator

/-! The signed integrated spatial cutoff identity and its exact-radius energy
lower bound, assembled from the regional commutator and the reviewed near and
far error estimates. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem energyIntegrand_cutoff_square_difference (K : Kernel d)
    (t : ℝ) (ξ u : Space d → ℝ) (z : Space d × Space d) :
    energyIntegrand K t (fun x => ξ x * u x) (fun x => ξ x * u x) z -
        energyIntegrand K t u (fun x => ξ x ^ 2 * u x) z =
      u z.1 * u z.2 * (ξ z.1 - ξ z.2) ^ 2 *
        (K t z.1 z.2).toReal := by
  simp only [energyIntegrand]
  ring

private theorem cutoff_far_product_integral
    (K : Kernel d) (t : ℝ) (ξ uₜ : Space d → ℝ)
    {E B : Set (Space d)} (hEB : E ⊆ B) (hξ : ∀ x ∉ E, ξ x = 0)
    (hq : IntegrableOn (fun z : Space d × Space d =>
      ξ z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal) (B ×ˢ Bᶜ) volume) :
    (∫ z : Space d × Space d in B ×ˢ Bᶜ,
      ξ z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal) =
      ∫ x in E, (ξ x ^ 2 * uₜ x) * (∫ y in Bᶜ, uₜ y * (K t x y).toReal) := by
  let q : Space d × Space d → ℝ := fun z =>
    ξ z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal
  let g : Space d → ℝ := fun x => ξ x ^ 2 * uₜ x
  have hFarFubini :
      ∫ z in B ×ˢ Bᶜ, q z = ∫ x in B,
        ∫ y in Bᶜ, q (x, y) := by
    have hqprod : Integrable q ((volume.restrict B).prod
        (volume.restrict Bᶜ)) := by
      rwa [← space_pair_restrict_eq_prod]
    rw [space_pair_restrict_eq_prod]
    exact integral_prod q hqprod
  have hFarSection (x : Space d) :
      (∫ y in Bᶜ, q (x, y)) =
        g x * (∫ y in Bᶜ, uₜ y * (K t x y).toReal) := by
    calc
      _ = ∫ y in Bᶜ,
          g x * (uₜ y * (K t x y).toReal) := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [q, g]
        ring
      _ = _ := by rw [integral_const_mul]
  let Q : Space d → ℝ := fun x =>
    g x * (∫ y in Bᶜ, uₜ y * (K t x y).toReal)
  have hQzero : ∀ x ∉ E, Q x = 0 := by
    intro x hx
    simp [Q, g, hξ x hx]
  have hEfull : (∫ x in E, Q x) = ∫ x, Q x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hQzero
  have hBfull : (∫ x in B, Q x) = ∫ x, Q x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact hQzero x (fun hxE => hx (hEB hxE))
  calc
    _ = ∫ x in B, ∫ y in Bᶜ, q (x, y) := hFarFubini
    _ = ∫ x in B, Q x := integral_congr_ae (Filter.Eventually.of_forall hFarSection)
    _ = _ := hBfull.trans hEfull.symm

/-- The exact-radius cutoff identity for original regional data. The two actual
form pairings and both signed error integrands are proved integrable from the
regional energy, the actual weighted tail, and the actual half-radius tail.
The near error retains the form's factor `1/2`; the far error is the single
oriented ball/exterior integral. -/
theorem ballCutoff_signed_energy_identity_exactRadius
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : SpaceTime d → ℝ)
    (hu : MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
      (fun x => u (t, x)))
    (hext : AEMeasurable (fun y : Space d => u (t, y))
      (volume.restrict (Metric.ball x₀ R)ᶜ))
    (hweighted : weightedTailNorm s (fun y : Space d => u (t, y)) < ∞)
    (htail : tail s (R / 2) x₀ u t < ∞) :
    let ξ : Space d → ℝ := ballCutoff x₀ R hR
    let B : Set (Space d) := Metric.ball x₀ R
    Integrable
        (energyIntegrand K t (fun x => ξ x * u (t, x))
          (fun x => ξ x * u (t, x))) volume ∧
    Integrable
        (energyIntegrand K t (fun x => u (t, x))
          (fun x => ξ x ^ 2 * u (t, x))) volume ∧
    IntegrableOn
      (fun z : Space d × Space d =>
        u (t, z.1) * u (t, z.2) * (ξ z.1 - ξ z.2) ^ 2 *
          (K t z.1 z.2).toReal)
      (B ×ˢ B) volume ∧
    IntegrableOn
      (fun z : Space d × Space d =>
        ξ z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
          (K t z.1 z.2).toReal)
      (B ×ˢ Bᶜ) volume ∧
    energyForm K t (fun x => u (t, x)) (fun x => ξ x ^ 2 * u (t, x)) =
      energyForm K t (fun x => ξ x * u (t, x))
          (fun x => ξ x * u (t, x)) -
        (1 / 2 : ℝ) *
          (∫ z : Space d × Space d in B ×ˢ B,
            u (t, z.1) * u (t, z.2) * (ξ z.1 - ξ z.2) ^ 2 *
              (K t z.1 z.2).toReal) -
        (∫ z : Space d × Space d in B ×ˢ Bᶜ,
          ξ z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
            (K t z.1 z.2).toReal) := by
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let B : Set (Space d) := Metric.ball x₀ R
  let E : Set (Space d) := Metric.ball x₀ (7 * R / 8)
  let uₜ : Space d → ℝ := fun x => u (t, x)
  let f : Space d → ℝ := fun x => ξ x * uₜ x
  let g : Space d → ℝ := fun x => ξ x ^ 2 * uₜ x
  let v : Space d × Space d → ℝ := fun z =>
    uₜ z.1 * uₜ z.2 * (ξ z.1 - ξ z.2) ^ 2 * (K t z.1 z.2).toReal
  let q : Space d × Space d → ℝ := fun z =>
    ξ z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal
  let nearError : ℝ := (1 / 2 : ℝ) * ∫ z in B ×ˢ B, v z
  let farError : ℝ := ∫ z in B ×ˢ Bᶜ, q z
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  have hER : E ⊆ Metric.ball x₀ (7 * R / 8) := Subset.rfl
  have hEB : E ⊆ B := by
    intro x hx
    change dist x x₀ < R
    have hx' : dist x x₀ < 7 * R / 8 := hx
    linarith only [hx', hR]
  have hsmallE : Metric.ball x₀ (3 * R / 4) ⊆ E := by
    intro x hx
    change dist x x₀ < 7 * R / 8
    have hx' : dist x x₀ < 3 * R / 4 := hx
    linarith only [hx', hR]
  have hlocalLp : MemLp uₜ 2 (volume.restrict B) := by
    simpa only [uₜ, B] using hu.2.1
  have hcutHs : MemHs s f := by
    simpa only [f, uₜ, ξ] using
      (MemLocalEnergy.mul_cutoff_memHs_exactRadius hd hs0 hs1 x₀ R hR hu)
  have hfsupp : Function.support f ⊆ E := by
    intro x hx
    exact hsmallE ((ballCutoff_mul_support x₀ R hR uₜ hx))
  let w : HsZero d s E :=
    HsZero.ofMemHs_support s E hE f hcutHs hfsupp
  let w₀ : Space d → ℝ := energyTestRep w
  have hrep : w₀ =ᵐ[volume] f := by
    exact (energyTestRep_spec hE w).1.trans (Hs.ofMemHs_ae s f hcutHs)
  have hηv : (fun x => ξ x * w₀ x) =ᵐ[volume] g := by
    filter_upwards [hrep] with x hx
    change ξ x * w₀ x = ξ x ^ 2 * uₜ x
    have hx' : w₀ x = ξ x * uₜ x := by simpa [f] using hx
    rw [hx']
    ring
  have hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2) :=
    kernel_measurable_fixedTime hK t
  have hΛnonneg : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have hKup : ∀ x y, x ≠ y → K t x y ≤
      ENNReal.ofReal (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
    fun x y hxy => (hK.2.2 t x y hxy).2
  obtain ⟨_, _, hnearBound⟩ :=
    ballCutoff_near_error_bound_exactRadius hd hs0 hs1
  have hnear := hnearBound x₀ R hR hΛnonneg t hKm hKup uₜ hlocalLp
  obtain ⟨_, _, hfarBound⟩ :=
    ballCutoff_far_error_bound_exactRadius hd hs0
  have hfar := hfarBound x₀ R hR hΛnonneg t hKm hKup u hlocalLp hext htail
  have hcomm := ballCutoff_energy_commutator_exactRadius
    hd hs0 hs1 hK hlambda hLambda t x₀ R hR E hE hER uₜ hu hext hweighted w
  have hpairCut :
      energyIntegrand K t f w₀ =ᵐ[volume]
        energyIntegrand K t f f := by
    have hp := ae_pair_of_ae hrep hrep
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have hpairRaw :
      energyIntegrand K t uₜ (fun x => ξ x * w₀ x) =ᵐ[volume]
        energyIntegrand K t uₜ g := by
    have hp := ae_pair_of_ae hηv hηv
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have hcutInt : Integrable (energyIntegrand K t f f) volume :=
    hcomm.1.congr hpairCut
  have hrawInt : Integrable (energyIntegrand K t uₜ g) volume :=
    hcomm.2.1.congr hpairRaw
  have hPcut : localInteractionPair K t B B f w₀ =
      (1 / 2 : ℝ) * ∫ z in B ×ˢ B, energyIntegrand K t f f z := by
    rw [localInteractionPair_regional]
    rw [integral_congr_ae (ae_restrict_of_ae hpairCut)]
  have hPraw : localInteractionPair K t B B uₜ (fun x => ξ x * w₀ x) =
      (1 / 2 : ℝ) * ∫ z in B ×ˢ B, energyIntegrand K t uₜ g z := by
    rw [localInteractionPair_regional]
    rw [integral_congr_ae (ae_restrict_of_ae hpairRaw)]
  have hpoint : ∀ z, energyIntegrand K t f f z -
      energyIntegrand K t uₜ g z = v z := by
    intro z
    simpa only [f, g, uₜ, v] using
      energyIntegrand_cutoff_square_difference K t ξ uₜ z
  have hnearPair :
      localInteractionPair K t B B f w₀ -
        localInteractionPair K t B B uₜ (fun x => ξ x * w₀ x) = nearError := by
    rw [hPcut, hPraw]
    calc
      _ = (1 / 2 : ℝ) *
          ((∫ z in B ×ˢ B, energyIntegrand K t f f z) -
            ∫ z in B ×ˢ B, energyIntegrand K t uₜ g z) := by ring
      _ = (1 / 2 : ℝ) *
          ∫ z in B ×ˢ B,
            (energyIntegrand K t f f z - energyIntegrand K t uₜ g z) := by
        rw [← integral_sub hcutInt.integrableOn hrawInt.integrableOn]
      _ = (1 / 2 : ℝ) * ∫ z in B ×ˢ B, v z := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
      _ = nearError := rfl
  have hξzero : ∀ x ∉ E, ξ x = 0 := by
    intro x hx
    apply Function.notMem_support.mp
    intro hxS
    exact hx (hsmallE (by simpa only [ξ, ballCutoff_support x₀ R hR] using hxS))
  have hFarIntegral := cutoff_far_product_integral K t ξ uₜ hEB hξzero hfar.1
  let Q : Space d → ℝ := fun x =>
    g x * (∫ y in Bᶜ, uₜ y * (K t x y).toReal)
  have hFarCommute :
      (∫ x in E, ξ x *
          (∫ y in Bᶜ, uₜ y * (K t x y).toReal) * w₀ x) = farError := by
    have hrepE : w₀ =ᵐ[volume.restrict E] f :=
      hrep.filter_mono (ae_mono Measure.restrict_le_self)
    calc
      _ = ∫ x in E, Q x := by
        apply integral_congr_ae
        filter_upwards [hrepE] with x hx
        dsimp [Q, g]
        have hx' : w₀ x = ξ x * uₜ x := by simpa [f] using hx
        rw [hx']
        ring
      _ = farError := hFarIntegral.symm
  have hformCut : energyForm K t f w₀ = energyForm K t f f :=
    energyForm_congr_ae K t Filter.EventuallyEq.rfl hrep
  have hformRaw : energyForm K t uₜ (fun x => ξ x * w₀ x) =
      energyForm K t uₜ g :=
    energyForm_congr_ae K t Filter.EventuallyEq.rfl hηv
  have hformDifference : energyForm K t f f - energyForm K t uₜ g =
      nearError + farError := by
    calc
      _ = energyForm K t f w₀ -
          energyForm K t uₜ (fun x => ξ x * w₀ x) := by
        rw [hformCut, hformRaw]
      _ = localInteractionPair K t B B f w₀ -
          localInteractionPair K t B B uₜ (fun x => ξ x * w₀ x) +
          ∫ x in E, ξ x *
            (∫ y in Bᶜ, uₜ y * (K t x y).toReal) * w₀ x := hcomm.2.2.2
      _ = nearError + farError := by rw [hnearPair, hFarCommute]
  have hidentity : energyForm K t uₜ g =
      energyForm K t f f - nearError - farError := by
    linarith [hformDifference]
  refine ⟨hcutInt, hrawInt, ?_, ?_, ?_⟩
  · simpa only [v, uₜ, ξ, B] using hnear.1
  · simpa only [q, uₜ, ξ, B] using hfar.1
  · simpa [f, g, v, q, nearError, farError, uₜ, ξ, B] using hidentity

/-- The exact-radius lower bound obtained by absorbing the signed near and far
cutoff errors. Its positive constant is selected from `d,s` alone, before
the radius, center, kernel, upper ellipticity coefficient, or function data. -/
theorem ballCutoff_energy_lower_bound_exactRadius (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
        {lambda Lambda : ℝ} {K : Kernel d}
        (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
        (_hK : IsEllipticKernel s lambda Lambda K)
        (t : ℝ) (u : SpaceTime d → ℝ),
        MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
          (fun x => u (t, x)) →
        AEMeasurable (fun y : Space d => u (t, y))
          (volume.restrict (Metric.ball x₀ R)ᶜ) →
        weightedTailNorm s (fun y : Space d => u (t, y)) < ∞ →
        tail s (R / 2) x₀ u t < ∞ →
        energyForm K t (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x ^ 2 * u (t, x)) ≥
          energyForm K t (fun x => ballCutoff x₀ R hR x * u (t, x))
              (fun x => ballCutoff x₀ R hR x * u (t, x)) -
            C * Lambda * R ^ (-2 * s) *
              ((∫ x in Metric.ball x₀ R, (u (t, x)) ^ 2) +
                R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2) := by
  obtain ⟨Cnear, hCnear, hnearBound⟩ :=
    ballCutoff_near_error_bound_exactRadius hd hs0 hs1
  obtain ⟨Cfar, hCfar, hfarBound⟩ :=
    ballCutoff_far_error_bound_exactRadius hd hs0
  let C : ℝ := Cnear + Cfar
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos hCnear hCfar
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR lambda Lambda K hlambda hLambda hK t u hu hext hweighted htail
  let B : Set (Space d) := Metric.ball x₀ R
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let uₜ : Space d → ℝ := fun x => u (t, x)
  let g : Space d → ℝ := fun x => ξ x ^ 2 * uₜ x
  let mass : ℝ := ∫ x in B, (uₜ x) ^ 2
  let tailMass : ℝ := R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2
  let A : ℝ := Lambda * R ^ (-2 * s)
  let nearError : ℝ := (1 / 2 : ℝ) * ∫ z : Space d × Space d in B ×ˢ B,
    uₜ z.1 * uₜ z.2 * (ξ z.1 - ξ z.2) ^ 2 * (K t z.1 z.2).toReal
  let farError : ℝ := ∫ z : Space d × Space d in B ×ˢ Bᶜ,
    ξ z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal
  have hΛ : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2) :=
    kernel_measurable_fixedTime hK t
  have hKup : ∀ x y, x ≠ y → K t x y ≤
      ENNReal.ofReal (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
    intro x y hxy
    exact (hK.2.2 t x y hxy).2
  have hnear := hnearBound x₀ R hR hΛ t hKm hKup uₜ hu.2.1
  have hfar := hfarBound x₀ R hR hΛ t hKm hKup u hu.2.1 hext htail
  have hidentity := ballCutoff_signed_energy_identity_exactRadius
    hd hs0 hs1 hK hlambda hLambda t x₀ R hR u hu hext hweighted htail
  have hmass : 0 ≤ mass := by
    dsimp [mass]
    exact integral_nonneg (fun x => sq_nonneg (uₜ x))
  have htailMass : 0 ≤ tailMass := by
    dsimp [tailMass]
    exact mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg hΛ (Real.rpow_nonneg hR.le _)
  have hnearAbs : |nearError| ≤ Cnear * A * mass := by
    simpa [nearError, A, mass, B, ξ, uₜ, mul_assoc] using hnear.2
  have hfarAbs : |farError| ≤ Cfar * A * (mass + tailMass) := by
    have htriangle : |farError| ≤ ∫ z in B ×ˢ Bᶜ,
        |ξ z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal| :=
      abs_integral_le_integral_abs
    calc
      _ ≤ ∫ z in B ×ˢ Bᶜ,
          |ξ z.1 ^ 2 * uₜ z.1 * uₜ z.2 * (K t z.1 z.2).toReal| := htriangle
      _ ≤ Cfar * A * (mass + tailMass) := by
        simpa [A, mass, tailMass, B, ξ, uₜ, mul_assoc] using hfar.2
  have hnearToSum : Cnear * A * mass ≤ Cnear * A * (mass + tailMass) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htailMass)
      (mul_nonneg hCnear.le hA)
  have hsumAbs : |nearError| + |farError| ≤ C * A * (mass + tailMass) := by
    calc
      _ ≤ Cnear * A * mass + Cfar * A * (mass + tailMass) :=
        add_le_add hnearAbs hfarAbs
      _ ≤ Cnear * A * (mass + tailMass) + Cfar * A * (mass + tailMass) :=
        add_le_add hnearToSum le_rfl
      _ = C * A * (mass + tailMass) := by
        dsimp [C]
        ring
  have herrors : nearError + farError ≤ |nearError| + |farError| :=
    add_le_add (le_abs_self nearError) (le_abs_self farError)
  have htotal := herrors.trans hsumAbs
  have hcutoffIdentity : energyForm K t uₜ g =
      energyForm K t (fun x => ξ x * uₜ x) (fun x => ξ x * uₜ x) -
        nearError - farError := by
    simpa [g, ξ, uₜ, nearError, farError, B] using
      hidentity.2.2.2.2
  have hlower :
      energyForm K t (fun x => ξ x * uₜ x) (fun x => ξ x * uₜ x) -
          nearError - farError ≥
        energyForm K t (fun x => ξ x * uₜ x) (fun x => ξ x * uₜ x) -
          C * A * (mass + tailMass) := by
    rw [show
      energyForm K t (fun x => ξ x * uₜ x) (fun x => ξ x * uₜ x) -
          nearError - farError =
        energyForm K t (fun x => ξ x * uₜ x) (fun x => ξ x * uₜ x) -
          (nearError + farError) by ring]
    linarith [htotal]
  calc
    energyForm K t uₜ g =
        energyForm K t (fun x => ξ x * uₜ x) (fun x => ξ x * uₜ x) -
          nearError - farError := hcutoffIdentity
    _ ≥ energyForm K t (fun x => ξ x * uₜ x) (fun x => ξ x * uₜ x) -
          C * A * (mass + tailMass) := hlower
    _ = _ := by
      simp [A, mass, tailMass, B, ξ, uₜ, mul_assoc]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
