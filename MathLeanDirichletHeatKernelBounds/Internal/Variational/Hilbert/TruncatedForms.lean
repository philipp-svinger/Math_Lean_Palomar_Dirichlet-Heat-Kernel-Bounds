/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! The short jump part of a time-dependent elliptic kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal

/-- Keep precisely the interactions at distance at most `ρ`. -/
def jumpTruncatedKernel {d : ℕ} (K : Kernel d) (ρ : ℝ) : Kernel d :=
  fun t x y => if ‖x - y‖ ≤ ρ then K t x y else 0

/-- Truncation preserves the joint measurability needed for time-dependent forms. -/
theorem jumpTruncatedKernel_measurable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (ρ : ℝ) :
    Measurable (fun z : ℝ × Space d × Space d =>
      jumpTruncatedKernel K ρ z.1 z.2.1 z.2.2) := by
  apply Measurable.ite
  · exact (isClosed_le (continuous_norm.comp
        ((continuous_snd.fst).sub (continuous_snd.snd))) continuous_const).measurableSet
  · exact hK.1
  · exact measurable_const

/-- Symmetry survives deletion of the long jumps. -/
theorem jumpTruncatedKernel_symmetric {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (ρ : ℝ) (t : ℝ)
    (x y : Space d) :
    jumpTruncatedKernel K ρ t x y = jumpTruncatedKernel K ρ t y x := by
  unfold jumpTruncatedKernel
  rw [show ‖y - x‖ = ‖x - y‖ by rw [← norm_neg, neg_sub]]
  split_ifs <;> [exact hK.2.1 t x y; rfl]

/-- The short jump kernel retains the original off-diagonal upper estimate. -/
theorem jumpTruncatedKernel_upper {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (ρ : ℝ) (t : ℝ)
    {x y : Space d} (hxy : x ≠ y) :
    jumpTruncatedKernel K ρ t x y ≤
      ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
  unfold jumpTruncatedKernel
  split_ifs
  · exact (hK.2.2 t x y hxy).2
  · exact bot_le

/-- The short-jump integrand is absolutely integrable for two Hs inputs. -/
theorem jumpTruncated_integrand_integrable {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ)
    (u v : Hs d s) :
    Integrable (energyIntegrand (jumpTruncatedKernel K ρ) t
      (Hs.toL2 s u) (Hs.toL2 s v)) volume := by
  classical
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s v
  have hbase := energyIntegrand_integrable hd hK hlambda hΛ t f g
    (Hs.memHs_rep s u) (Hs.memHs_rep s v)
  have hmeas : AEStronglyMeasurable
      (energyIntegrand (jumpTruncatedKernel K ρ) t f g) volume := by
    rw [space_pair_volume_eq_prod]
    have hf := (Hs.memHs_rep s u).1.aemeasurable
    have hg := (Hs.memHs_rep s v).1.aemeasurable
    have hk : Measurable (fun z : Space d × Space d =>
        (jumpTruncatedKernel K ρ t z.1 z.2).toReal) := by
      have hset : MeasurableSet {z : Space d × Space d | ‖z.1 - z.2‖ ≤ ρ} :=
        (isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_snd))
          continuous_const).measurableSet
      have hraw : Measurable (fun z : Space d × Space d =>
          if ‖z.1 - z.2‖ ≤ ρ then (K t z.1 z.2).toReal else 0) := by
        exact Measurable.ite hset
          (ENNReal.measurable_toReal.comp (kernel_measurable_fixedTime hK t))
          measurable_const
      have heq : (fun z : Space d × Space d =>
          (jumpTruncatedKernel K ρ t z.1 z.2).toReal) =
          (fun z => if ‖z.1 - z.2‖ ≤ ρ then (K t z.1 z.2).toReal else 0) := by
        funext z
        by_cases hz : ‖z.1 - z.2‖ ≤ ρ <;> simp [jumpTruncatedKernel, hz]
      rw [heq]
      exact hraw
    exact (((hf.comp_fst.sub hf.comp_snd).mul
      (hg.comp_fst.sub hg.comp_snd)).mul hk.aemeasurable).aestronglyMeasurable
  apply Integrable.mono' hbase.abs hmeas
  filter_upwards [] with z
  change ‖(f z.1 - f z.2) * (g z.1 - g z.2) *
      (jumpTruncatedKernel K ρ t z.1 z.2).toReal‖ ≤
    |(f z.1 - f z.2) * (g z.1 - g z.2) * (K t z.1 z.2).toReal|
  by_cases hz : ‖z.1 - z.2‖ ≤ ρ
  · simp [jumpTruncatedKernel, hz]
  · simp only [jumpTruncatedKernel, ite_eq_right hz, ENNReal.toReal_zero, mul_zero, norm_zero]
    exact abs_nonneg _

/-- The concrete half-normalized form associated to short jumps. -/
def jumpTruncatedEnergy {d : ℕ} (K : Kernel d) (ρ : ℝ) (t : ℝ)
    (u v : Hs d s) : ℝ :=
  energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s u) (Hs.toL2 s v)

/-- Fubini for the short-jump form, using its proved absolute integrability. -/
theorem jumpTruncatedEnergy_eq_productIntegral {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ)
    (u v : Hs d s) :
    jumpTruncatedEnergy K ρ t u v = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d,
        energyIntegrand (jumpTruncatedKernel K ρ) t
          (Hs.toL2 s u) (Hs.toL2 s v) z := by
  unfold jumpTruncatedEnergy energyForm
  rw [integral_space_pair_eq_iterated _
    (jumpTruncated_integrand_integrable hd hK hlambda hΛ ρ t u v)]
  rfl

/-- The short-jump pairing is symmetric in its two graph-space arguments. -/
theorem jumpTruncatedEnergy_symm {d : ℕ} (K : Kernel d) (ρ t : ℝ)
    (u v : Hs d s) :
    jumpTruncatedEnergy K ρ t u v = jumpTruncatedEnergy K ρ t v u := by
  exact energyForm_symm (jumpTruncatedKernel K ρ) t _ _

/-- Removing long jumps can only decrease the nonnegative quadratic energy. -/
theorem jumpTruncatedEnergy_le_full {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ) (u : Hs d s) :
    jumpTruncatedEnergy K ρ t u u ≤ hsEnergyForm K t u u := by
  let f : Space d → ℝ := Hs.toL2 s u
  have htrunc := jumpTruncated_integrand_integrable hd hK hlambda hΛ ρ t u u
  have hfull := energyIntegrand_integrable hd hK hlambda hΛ t f f
    (Hs.memHs_rep s u) (Hs.memHs_rep s u)
  have hpoint : ∀ z : Space d × Space d,
      energyIntegrand (jumpTruncatedKernel K ρ) t f f z ≤
        energyIntegrand K t f f z := by
    intro z
    by_cases hz : ‖z.1 - z.2‖ ≤ ρ
    · simp [energyIntegrand, jumpTruncatedKernel, hz]
    · simp only [energyIntegrand, jumpTruncatedKernel, hz, ite_false,
        ENNReal.toReal_zero, mul_zero]
      have h := ENNReal.toReal_nonneg (a := K t z.1 z.2)
      nlinarith [mul_nonneg (sq_nonneg (f z.1 - f z.2)) h]
  have hcomp := integral_mono htrunc hfull hpoint
  change (1 / 2 : ℝ) * (∫ x, ∫ y,
      energyIntegrand (jumpTruncatedKernel K ρ) t f f (x, y)) ≤
    energyForm K t f f
  rw [← integral_space_pair_eq_iterated _ htrunc,
    energyForm_eq_productIntegral hd hK hlambda hΛ t f f
      (Hs.memHs_rep s u) (Hs.memHs_rep s u)]
  exact mul_le_mul_of_nonneg_left hcomp (by norm_num)

/-- Its quadratic energy is nonnegative at each time. -/
theorem jumpTruncatedEnergy_nonnegative {d : ℕ} (K : Kernel d) (ρ t : ℝ)
    (u : Hs d s) : 0 ≤ jumpTruncatedEnergy K ρ t u u := by
  unfold jumpTruncatedEnergy energyForm
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply integral_nonneg
  intro x
  apply integral_nonneg
  intro y
  have h := ENNReal.toReal_nonneg (a := jumpTruncatedKernel K ρ t x y)
  have hh := mul_nonneg (sq_nonneg (Hs.toL2 s u x - Hs.toL2 s u y)) h
  convert hh using 1
  ring

/-- The short-jump energy is scalar measurable for an arbitrary time-dependent
elliptic original kernel. -/
theorem jumpTruncatedEnergy_time_measurable {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ : ℝ)
    (u v : Hs d s) :
    Measurable (fun t : ℝ => jumpTruncatedEnergy K ρ t u v) := by
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s v
  let f' := (Lp.aestronglyMeasurable (Hs.toL2 s u)).mk f
  let g' := (Lp.aestronglyMeasurable (Hs.toL2 s v)).mk g
  have hf : Measurable f' :=
    (Lp.aestronglyMeasurable (Hs.toL2 s u)).measurable_mk
  have hg : Measurable g' :=
    (Lp.aestronglyMeasurable (Hs.toL2 s v)).measurable_mk
  have hfae : f =ᵐ[volume] f' :=
    (Lp.aestronglyMeasurable (Hs.toL2 s u)).ae_eq_mk
  have hgae : g =ᵐ[volume] g' :=
    (Lp.aestronglyMeasurable (Hs.toL2 s v)).ae_eq_mk
  have hI : Measurable (fun z : ℝ × (Space d × Space d) =>
      energyIntegrand (jumpTruncatedKernel K ρ) z.1 f' g' z.2) := by
    unfold energyIntegrand
    have hk := jumpTruncatedKernel_measurable hK ρ
    fun_prop
  have hInt : Measurable (fun t : ℝ =>
      ∫ z : Space d × Space d,
        energyIntegrand (jumpTruncatedKernel K ρ) t f' g' z) :=
    hI.stronglyMeasurable.integral_prod_right'.measurable
  have hInt' (t : ℝ) : Integrable
      (energyIntegrand (jumpTruncatedKernel K ρ) t f' g') volume := by
    have heq : energyIntegrand (jumpTruncatedKernel K ρ) t f g =ᵐ[volume]
        energyIntegrand (jumpTruncatedKernel K ρ) t f' g' := by
      filter_upwards [ae_pair_difference_product hfae hgae] with z hz
      exact congrArg (fun a : ℝ => a * (jumpTruncatedKernel K ρ t z.1 z.2).toReal) hz
    exact (jumpTruncated_integrand_integrable hd hK hlambda hΛ ρ t u v).congr heq
  have heq : (fun t : ℝ => jumpTruncatedEnergy K ρ t u v) =
      fun t : ℝ => (1 / 2 : ℝ) *
        ∫ z : Space d × Space d,
          energyIntegrand (jumpTruncatedKernel K ρ) t f' g' z := by
    funext t
    unfold jumpTruncatedEnergy
    rw [energyForm_congr_ae (jumpTruncatedKernel K ρ) t hfae hgae]
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ (hInt' t)]
    rfl
  rw [heq]
  exact measurable_const.mul hInt

private theorem jumpTruncated_integrand_bound {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ)
    (f g : Space d → ℝ) (z : Space d × Space d) :
    |energyIntegrand (jumpTruncatedKernel K ρ) t f g z| ≤
      Λ * |gagliardoDifference s f z| * |gagliardoDifference s g z| := by
  by_cases hxy : z.1 = z.2
  · rcases z with ⟨x, y⟩
    cases hxy
    simp [energyIntegrand, gagliardoDifference]
  have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hn _
  have hid : (f z.1 - f z.2) * (g z.1 - g z.2) =
      gagliardoDifference s f z * gagliardoDifference s g z *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
    have hhalf : 0 < ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s) :=
      Real.rpow_pos_of_pos hn _
    rw [show ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) =
        (‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn)]
      congr 1
      ring]
    simp only [gagliardoDifference]
    field_simp
  have hk : (jumpTruncatedKernel K ρ t z.1 z.2).toReal *
      ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ≤ Λ := by
    by_cases hz : ‖z.1 - z.2‖ ≤ ρ
    · simp only [jumpTruncatedKernel, hz, ite_true]
      rw [← realKernel_eq_offDiagonal t hxy]
      exact (mul_le_mul_of_nonneg_right
        (realKernel_bounds hK hlambda hΛ t hxy).2 hp.le).trans_eq
          (div_mul_cancel₀ Λ hp.ne')
    · simp [jumpTruncatedKernel, hz, le_trans hlambda.le hΛ]
  have hk0 : 0 ≤ (jumpTruncatedKernel K ρ t z.1 z.2).toReal :=
    ENNReal.toReal_nonneg
  rw [energyIntegrand, hid]
  calc
    |gagliardoDifference s f z * gagliardoDifference s g z *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) *
        (jumpTruncatedKernel K ρ t z.1 z.2).toReal| =
        (|gagliardoDifference s f z| * |gagliardoDifference s g z|) *
          ((jumpTruncatedKernel K ρ t z.1 z.2).toReal *
            ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp.le,
            abs_of_nonneg hk0]
          ring
    _ ≤ (|gagliardoDifference s f z| * |gagliardoDifference s g z|) * Λ :=
      mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

/-- The truncated bilinear energy has the same graph-norm bound as the full form. -/
theorem jumpTruncatedEnergy_norm_bound {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ)
    (u v : Hs d s) :
    |jumpTruncatedEnergy K ρ t u v| ≤ (Λ / 2) * ‖u‖ * ‖v‖ := by
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s v
  let μ : Measure (Space d × Space d) := volume
  have hf : MemHs s f := Hs.memHs_rep s u
  have hg : MemHs s g := Hs.memHs_rep s v
  have hGf := ((memHs_iff_memLp_gagliardo s f).1 hf).2
  have hGg := ((memHs_iff_memLp_gagliardo s g).1 hg).2
  have hprod : Integrable (fun z : Space d × Space d =>
      gagliardoDifference s f z * gagliardoDifference s g z) μ :=
    hGf.integrable_mul hGg
  have hmaj : Integrable (fun z : Space d × Space d =>
      Λ * |gagliardoDifference s f z| * |gagliardoDifference s g z|) μ := by
    convert hprod.abs.const_mul Λ using 1
    ext z
    rw [abs_mul]
    ring
  have hraw := jumpTruncated_integrand_integrable hd hK hlambda hΛ ρ t u v
  have hpoint : ∀ᵐ z ∂μ,
      |energyIntegrand (jumpTruncatedKernel K ρ) t f g z| ≤
        Λ * |gagliardoDifference s f z| * |gagliardoDifference s g z| :=
    Filter.Eventually.of_forall (jumpTruncated_integrand_bound hK hlambda hΛ ρ t f g)
  have hCS : (∫ z : Space d × Space d,
      |gagliardoDifference s f z| * |gagliardoDifference s g z|) ≤
      (fractionalEnergy s Set.univ Set.univ f).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s Set.univ Set.univ g).toReal ^ (1 / 2 : ℝ) := by
    have hGf' : MemLp (gagliardoDifference s f) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hGf
    have hGg' : MemLp (gagliardoDifference s g) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hGg
    have h := integral_mul_norm_le_Lp_mul_Lq
      (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
      (f := gagliardoDifference s f) (g := gagliardoDifference s g)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hGf' hGg'
    simp only [Real.norm_eq_abs, one_div] at h
    simp_rw [Real.rpow_two, sq_abs] at h
    rw [integral_gagliardoDifference_sq s f hf,
      integral_gagliardoDifference_sq s g hg] at h
    simpa only [one_div] using h
  have hfE : (fractionalEnergy s Set.univ Set.univ f).toReal ^ (1 / 2 : ℝ) ≤
      ‖u‖ := by
    have he : 0 ≤ (fractionalEnergy s Set.univ Set.univ f).toReal :=
      ENNReal.toReal_nonneg
    have hle : (fractionalEnergy s Set.univ Set.univ f).toReal ≤ ‖u‖ ^ 2 := by
      rw [Hs.norm_sq_eq_energy]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [← Real.sqrt_eq_rpow]
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (Real.sqrt_le_sqrt hle)
  have hgE : (fractionalEnergy s Set.univ Set.univ g).toReal ^ (1 / 2 : ℝ) ≤
      ‖v‖ := by
    have he : 0 ≤ (fractionalEnergy s Set.univ Set.univ g).toReal :=
      ENNReal.toReal_nonneg
    have hle : (fractionalEnergy s Set.univ Set.univ g).toReal ≤ ‖v‖ ^ 2 := by
      rw [Hs.norm_sq_eq_energy]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [← Real.sqrt_eq_rpow]
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (Real.sqrt_le_sqrt hle)
  have hΛ0 : 0 ≤ Λ := le_trans hlambda.le hΛ
  rw [jumpTruncatedEnergy_eq_productIntegral hd hK hlambda hΛ ρ t u v,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2 : ℝ) * |∫ z : Space d × Space d,
        energyIntegrand (jumpTruncatedKernel K ρ) t f g z| ≤
        (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          |energyIntegrand (jumpTruncatedKernel K ρ) t f g z| :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        Λ * |gagliardoDifference s f z| * |gagliardoDifference s g z| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact integral_mono_ae hraw.abs hmaj hpoint
    _ = (Λ / 2) * ∫ z : Space d × Space d,
        |gagliardoDifference s f z| * |gagliardoDifference s g z| := by
      rw [show (fun z : Space d × Space d =>
          Λ * |gagliardoDifference s f z| * |gagliardoDifference s g z|) =
          (fun z => Λ * (|gagliardoDifference s f z| *
            |gagliardoDifference s g z|)) by ext z; ring, integral_const_mul]
      ring
    _ ≤ (Λ / 2) *
        (fractionalEnergy s Set.univ Set.univ f).toReal ^ (1 / 2 : ℝ) *
        (fractionalEnergy s Set.univ Set.univ g).toReal ^ (1 / 2 : ℝ) := by
      convert mul_le_mul_of_nonneg_left hCS
        (div_nonneg hΛ0 (by norm_num : (0 : ℝ) ≤ 2)) using 1
      ring
    _ ≤ (Λ / 2) * ‖u‖ * ‖v‖ := by
      gcongr

/-- Additivity in the first graph-space argument. -/
theorem jumpTruncatedEnergy_add_left {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ)
    (u v w : Hs d s) :
    jumpTruncatedEnergy K ρ t (u + v) w =
      jumpTruncatedEnergy K ρ t u w + jumpTruncatedEnergy K ρ t v w := by
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s v
  let h : Space d → ℝ := Hs.toL2 s w
  have hsum : (Hs.toL2 s (u + v) : Space d → ℝ) =ᵐ[volume] f + g := by
    rw [Hs.toL2_add]
    exact Lp.coeFn_add _ _
  have heq : energyIntegrand (jumpTruncatedKernel K ρ) t
      (Hs.toL2 s (u + v)) h =ᵐ[volume]
      energyIntegrand (jumpTruncatedKernel K ρ) t f h +
        energyIntegrand (jumpTruncatedKernel K ρ) t g h := by
    filter_upwards [ae_pair_difference_product hsum (Filter.EventuallyEq.rfl :
      h =ᵐ[volume] h)] with z hz
    simp only [Pi.add_apply, energyIntegrand]
    rw [hz]
    simp only [Pi.add_apply]
    ring
  rw [jumpTruncatedEnergy_eq_productIntegral hd hK hlambda hΛ ρ t (u + v) w,
    jumpTruncatedEnergy_eq_productIntegral hd hK hlambda hΛ ρ t u w,
    jumpTruncatedEnergy_eq_productIntegral hd hK hlambda hΛ ρ t v w]
  rw [integral_congr_ae heq]
  change (1 / 2 : ℝ) * (∫ z : Space d × Space d,
      energyIntegrand (jumpTruncatedKernel K ρ) t f h z +
        energyIntegrand (jumpTruncatedKernel K ρ) t g h z) = _
  rw [integral_add (jumpTruncated_integrand_integrable hd hK hlambda hΛ ρ t u w)
      (jumpTruncated_integrand_integrable hd hK hlambda hΛ ρ t v w)]
  ring

/-- Real homogeneity in the first graph-space argument. -/
theorem jumpTruncatedEnergy_smul_left {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t c : ℝ)
    (u v : Hs d s) :
    jumpTruncatedEnergy K ρ t (c • u) v =
      c * jumpTruncatedEnergy K ρ t u v := by
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s v
  have hsmul : (Hs.toL2 s (c • u) : Space d → ℝ) =ᵐ[volume] c • f := by
    rw [Hs.toL2_smul]
    exact Lp.coeFn_smul c _
  have heq : energyIntegrand (jumpTruncatedKernel K ρ) t
      (Hs.toL2 s (c • u)) g =ᵐ[volume]
      c • energyIntegrand (jumpTruncatedKernel K ρ) t f g := by
    filter_upwards [ae_pair_difference_product hsmul (Filter.EventuallyEq.rfl :
      g =ᵐ[volume] g)] with z hz
    simp only [Pi.smul_apply, smul_eq_mul, energyIntegrand]
    rw [hz]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [jumpTruncatedEnergy_eq_productIntegral hd hK hlambda hΛ ρ t (c • u) v,
    jumpTruncatedEnergy_eq_productIntegral hd hK hlambda hΛ ρ t u v]
  rw [integral_congr_ae heq]
  change (1 / 2 : ℝ) * (∫ z : Space d × Space d,
      c • energyIntegrand (jumpTruncatedKernel K ρ) t f g z) = _
  rw [integral_smul]
  simp only [smul_eq_mul]
  ring

/-- Additivity and homogeneity in the second argument follow by symmetry. -/
theorem jumpTruncatedEnergy_add_right {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ)
    (u v w : Hs d s) :
    jumpTruncatedEnergy K ρ t u (v + w) =
      jumpTruncatedEnergy K ρ t u v + jumpTruncatedEnergy K ρ t u w := by
  rw [jumpTruncatedEnergy_symm,
    jumpTruncatedEnergy_add_left hd hK hlambda hΛ,
    jumpTruncatedEnergy_symm K ρ t v u,
    jumpTruncatedEnergy_symm K ρ t w u]

theorem jumpTruncatedEnergy_smul_right {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t c : ℝ)
    (u v : Hs d s) :
    jumpTruncatedEnergy K ρ t u (c • v) =
      c * jumpTruncatedEnergy K ρ t u v := by
  rw [jumpTruncatedEnergy_symm,
    jumpTruncatedEnergy_smul_left hd hK hlambda hΛ,
    jumpTruncatedEnergy_symm K ρ t v u]

/-- The short-jump energy as an actual bounded bilinear form on `Hs`. -/
def jumpTruncatedBilin {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ) :
    Hs d s →L[ℝ] Hs d s →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (jumpTruncatedEnergy K ρ t)
    (jumpTruncatedEnergy_add_left hd hK hlambda hΛ ρ t)
    (fun c u v => by simpa only [smul_eq_mul] using
      jumpTruncatedEnergy_smul_left hd hK hlambda hΛ ρ t c u v)
    (jumpTruncatedEnergy_add_right hd hK hlambda hΛ ρ t)
    (fun c u v => by simpa only [smul_eq_mul] using
      jumpTruncatedEnergy_smul_right hd hK hlambda hΛ ρ t c u v)).mkContinuous₂
        (Λ / 2) (fun u v => by
          simpa only [LinearMap.mk₂_apply, Real.norm_eq_abs] using
            jumpTruncatedEnergy_norm_bound hd hK hlambda hΛ ρ t u v)

@[simp] theorem jumpTruncatedBilin_apply {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (ρ t : ℝ)
    (u v : Hs d s) :
    jumpTruncatedBilin hd hK hlambda hΛ ρ t u v =
      jumpTruncatedEnergy K ρ t u v := by
  simp [jumpTruncatedBilin]

/-- Restriction of the bounded short-jump form to zero-exterior tests. -/
def jumpTruncatedZeroBilin {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (D : Set (Space d)) (ρ t : ℝ) :
    HsZero d s D →L[ℝ] HsZero d s D →L[ℝ] ℝ := by
  letI : NormedSpace ℝ (HsZero d s D) := inferInstance
  let B : HsZero d s D →ₗ[ℝ] HsZero d s D →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => jumpTruncatedEnergy K ρ t (u : Hs d s) (v : Hs d s))
      (fun u v w => jumpTruncatedEnergy_add_left hd hK hlambda hΛ ρ t _ _ _)
      (fun c u v => by simpa only [smul_eq_mul, Submodule.coe_smul] using
        jumpTruncatedEnergy_smul_left hd hK hlambda hΛ ρ t c (u : Hs d s) (v : Hs d s))
      (fun u v w => jumpTruncatedEnergy_add_right hd hK hlambda hΛ ρ t _ _ _)
      (fun c u v => by simpa only [smul_eq_mul, Submodule.coe_smul] using
        jumpTruncatedEnergy_smul_right hd hK hlambda hΛ ρ t c (u : Hs d s) (v : Hs d s))
  refine LinearMap.mkContinuous₂ (E := HsZero d s D) (F := HsZero d s D)
    (G := ℝ) B (Λ / 2) ?_
  intro u v
  simpa only [B, LinearMap.mk₂_apply, Real.norm_eq_abs, Submodule.norm_coe] using
    jumpTruncatedEnergy_norm_bound hd hK hlambda hΛ ρ t (u : Hs d s) (v : Hs d s)

@[simp] theorem jumpTruncatedZeroBilin_apply {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (D : Set (Space d)) (ρ t : ℝ) (u v : HsZero d s D) :
    jumpTruncatedZeroBilin hd hK hlambda hΛ D ρ t u v =
      jumpTruncatedEnergy K ρ t (u : Hs d s) (v : Hs d s) := by
  simp [jumpTruncatedZeroBilin]

/-- The deleted interactions admit an integrable radial majorant.  The
factor two is the elementary estimate `(a-b)² ≤ 2(a²+b²)`. -/
theorem jumpTruncated_removed_integrand_le {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) (f : Space d → ℝ) (z : Space d × Space d) :
    energyIntegrand K t f f z -
        energyIntegrand (jumpTruncatedKernel K ρ) t f f z ≤
      2 * Λ * ((f z.1) ^ 2 + (f z.2) ^ 2) *
        cutoffEnergyRadialMajorant s ρ (z.1 - z.2) := by
  have hΛ0 : 0 ≤ Λ := le_trans hlambda.le hΛ
  have hprofile := cutoffEnergyRadialMajorant_nonneg s ρ (z.1 - z.2)
  by_cases hnear : ‖z.1 - z.2‖ ≤ ρ
  · simp only [energyIntegrand, jumpTruncatedKernel, hnear, ite_true, sub_self]
    positivity
  · have hfar : ρ ≤ ‖z.1 - z.2‖ := le_of_lt (lt_of_not_ge hnear)
    have hxy : z.1 ≠ z.2 := by
      intro heq
      simp [heq] at hnear
      linarith
    have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
    have hradial : cutoffEnergyRadialMajorant s ρ (z.1 - z.2) =
        1 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
      rw [cutoffEnergyRadialMajorant_far s hρ hfar,
        show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
        Real.rpow_neg (le_of_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))]
      ring
    have hk : (K t z.1 z.2).toReal ≤
        Λ * cutoffEnergyRadialMajorant s ρ (z.1 - z.2) := by
      rw [hradial]
      rw [← realKernel_eq_offDiagonal t hxy]
      simpa only [div_eq_mul_inv, one_mul] using
        (realKernel_bounds hK hlambda hΛ t hxy).2
    have hk0 : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
    have hsq : (f z.1 - f z.2) ^ 2 ≤
        2 * ((f z.1) ^ 2 + (f z.2) ^ 2) := by
      nlinarith [sq_nonneg (f z.1 + f z.2)]
    have hsum : 0 ≤ 2 * ((f z.1) ^ 2 + (f z.2) ^ 2) := by positivity
    have hchain : (f z.1 - f z.2) ^ 2 * (K t z.1 z.2).toReal ≤
        (2 * ((f z.1) ^ 2 + (f z.2) ^ 2)) *
          (Λ * cutoffEnergyRadialMajorant s ρ (z.1 - z.2)) :=
      (mul_le_mul_of_nonneg_right hsq hk0).trans
        (mul_le_mul_of_nonneg_left hk hsum)
    simp only [energyIntegrand, jumpTruncatedKernel, hnear, ite_false,
      ENNReal.toReal_zero, mul_zero, sub_zero]
    nlinarith [hchain]

/-- The removed long jumps cost only an L² mass, with the explicit
`ρ⁻²ˢ` scaling inherited from the radial integral. -/
theorem jumpTruncated_removed_energy_le {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) (u : Hs d s) :
    hsEnergyForm K t u u - jumpTruncatedEnergy K ρ t u u ≤
      2 * Λ * ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) *
        ρ ^ (-2 * s) * ‖Hs.toL2 s u‖ ^ 2 := by
  let f : Space d → ℝ := Hs.toL2 s u
  let P : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s ρ (z.1 - z.2)
  let q : Space d × Space d → ℝ := fun z => (f z.2) ^ 2 * P z
  let q' : Space d × Space d → ℝ := fun z => (f z.1) ^ 2 * P z
  have hf : MemLp f 2 volume := (Hs.memHs_rep s u).1
  have hq : Integrable q volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant hd hs hs1 hρ hf
  have hq' : Integrable q' volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs hs1 hρ hf
  have hswap : (∫ z : Space d × Space d, q' z) =
      ∫ z : Space d × Space d, q z := by
    have h := MeasureTheory.integral_prod_swap
      (μ := (volume : Measure (Space d)))
      (ν := (volume : Measure (Space d))) q
    rw [← space_pair_volume_eq_prod] at h
    calc
      (∫ z : Space d × Space d, q' z) =
          ∫ z : Space d × Space d, q z.swap := by
            congr 1
            funext z
            dsimp [q, q', P]
            rw [show z.2 - z.1 = -(z.1 - z.2) by abel,
              cutoffEnergyRadialMajorant_neg]
      _ = _ := h
  have hfull := energyIntegrand_integrable hd hK hlambda hΛ t f f
    (Hs.memHs_rep s u) (Hs.memHs_rep s u)
  have hshort := jumpTruncated_integrand_integrable hd hK hlambda hΛ ρ t u u
  have hbound : Integrable (fun z : Space d × Space d =>
      2 * Λ * ((f z.1) ^ 2 + (f z.2) ^ 2) * P z) volume := by
    convert (hq'.add hq).const_mul (2 * Λ) using 1
    funext z
    dsimp [q, q', P]
    ring
  have hcomp := integral_mono (hfull.sub hshort) hbound
    (jumpTruncated_removed_integrand_le hK hlambda hΛ hρ t f)
  simp only [Pi.sub_apply] at hcomp
  rw [integral_sub hfull hshort] at hcomp
  have hboundEq :
      (∫ z : Space d × Space d,
        2 * Λ * ((f z.1) ^ 2 + (f z.2) ^ 2) * P z) =
        4 * Λ * (∫ y : Space d, (f y) ^ 2) *
          (∫ z : Space d, cutoffEnergyRadialMajorant s ρ z) := by
    have heq : (fun z : Space d × Space d =>
        2 * Λ * ((f z.1) ^ 2 + (f z.2) ^ 2) * P z) =
        fun z => 2 * Λ * (q' z + q z) := by
      funext z
      dsimp [q, q', P]
      ring
    rw [heq, integral_const_mul, integral_add hq' hq, hswap,
      integral_sq_mul_cutoffEnergyRadialMajorant hd hs hs1 hρ hf]
    ring
  rw [hboundEq, integral_cutoffEnergyRadialMajorant hd hs hs1 hρ,
    hs_l2_integral_sq u] at hcomp
  change energyForm K t f f - jumpTruncatedEnergy K ρ t u u ≤ _
  rw [energyForm_eq_productIntegral hd hK hlambda hΛ t f f
    (Hs.memHs_rep s u) (Hs.memHs_rep s u),
    jumpTruncatedEnergy_eq_productIntegral hd hK hlambda hΛ ρ t u u]
  nlinarith [hcomp]

/-- The explicit L² loss from deletion of jumps longer than `ρ`. -/
def jumpTruncatedLoss (d : ℕ) (s Λ ρ : ℝ) : ℝ :=
  2 * Λ * ((d : ℝ) * (volume : Measure (Space d)).real
    (Metric.ball (0 : Space d) 1) *
      ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * ρ ^ (-2 * s)

theorem jumpTruncatedLoss_nonneg {d : ℕ} {s Λ ρ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hΛ : 0 ≤ Λ) (hρ : 0 < ρ) :
    0 ≤ jumpTruncatedLoss d s Λ ρ := by
  unfold jumpTruncatedLoss
  have hball : 0 ≤ (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) := ENNReal.toReal_nonneg
  have h1 : 0 < 2 - 2 * s := by linarith
  positivity

/-- The concrete short-jump energy controls the fractional graph norm up
to its explicitly bounded L² loss. -/
theorem jumpTruncatedEnergy_garding {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) (u : Hs d s) :
    min («λ» / 2) 1 * ‖u‖ ^ 2 -
      (min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ) *
        ‖Hs.toL2 s u‖ ^ 2 ≤ jumpTruncatedEnergy K ρ t u u := by
  have hfull := hsEnergyForm_lower_bound hd hK hlambda hΛ t u
  have hloss := jumpTruncated_removed_energy_le hd hs hs1 hK hlambda hΛ hρ t u
  change hsEnergyForm K t u u - jumpTruncatedEnergy K ρ t u u ≤
    jumpTruncatedLoss d s Λ ρ * ‖Hs.toL2 s u‖ ^ 2 at hloss
  have hnorm := Hs.norm_sq_eq_energy s u
  have hαle : min («λ» / 2) 1 ≤ «λ» / 2 := min_le_left _ _
  have he : 0 ≤ (fractionalEnergy s Set.univ Set.univ
    (Hs.toL2 s u : Space d → ℝ)).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_nonneg (sub_nonneg.mpr hαle) he, hfull, hloss]

/-- The time-dependent short-jump form on the whole fractional graph space. -/
def jumpTruncatedForm {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs hs1) where
  form := fun t => jumpTruncatedBilin hd hK hlambda hΛ ρ t
  M := Λ / 2
  α := min («λ» / 2) 1
  ω := min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ
  M_nonneg := div_nonneg (le_trans hlambda.le hΛ) (by norm_num)
  α_pos := lt_min (div_pos hlambda (by norm_num)) (by norm_num)
  ω_nonneg := add_nonneg
    (le_of_lt (lt_min (div_pos hlambda (by norm_num)) (by norm_num)))
    (jumpTruncatedLoss_nonneg hs hs1 (le_trans hlambda.le hΛ) hρ)
  bound := by
    intro t u v
    simpa only [jumpTruncatedBilin_apply] using
      jumpTruncatedEnergy_norm_bound hd hK hlambda hΛ ρ t u v
  measurable := by
    intro u v
    simpa only [jumpTruncatedBilin_apply] using
      jumpTruncatedEnergy_time_measurable hd hK hlambda hΛ ρ u v
  garding := by
    intro t u
    change min («λ» / 2) 1 * ‖u‖ ^ 2 -
      (min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ) *
        ‖Hs.toL2 s u‖ ^ 2 ≤ jumpTruncatedBilin hd hK hlambda hΛ ρ t u u
    simpa only [jumpTruncatedBilin_apply] using
      jumpTruncatedEnergy_garding hd hs hs1 hK hlambda hΛ hρ t u

/-- The same time-dependent form on zero-exterior graph elements. -/
def jumpTruncatedZeroForm {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasurableEnergyForm (energyTriple hd s hs hs1 D hD) where
  form := fun t => jumpTruncatedZeroBilin hd hK hlambda hΛ D ρ t
  M := Λ / 2
  α := min («λ» / 2) 1
  ω := min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ
  M_nonneg := div_nonneg (le_trans hlambda.le hΛ) (by norm_num)
  α_pos := lt_min (div_pos hlambda (by norm_num)) (by norm_num)
  ω_nonneg := add_nonneg
    (le_of_lt (lt_min (div_pos hlambda (by norm_num)) (by norm_num)))
    (jumpTruncatedLoss_nonneg hs hs1 (le_trans hlambda.le hΛ) hρ)
  bound := by
    intro t u v
    simpa only [jumpTruncatedZeroBilin_apply, Submodule.norm_coe] using
      jumpTruncatedEnergy_norm_bound hd hK hlambda hΛ ρ t (u : Hs d s) (v : Hs d s)
  measurable := by
    intro u v
    simpa only [jumpTruncatedZeroBilin_apply] using
      jumpTruncatedEnergy_time_measurable hd hK hlambda hΛ ρ
        (u : Hs d s) (v : Hs d s)
  garding := by
    intro t u
    have hg := jumpTruncatedEnergy_garding hd hs hs1 hK hlambda hΛ hρ t
      (u : Hs d s)
    rw [HsZero.norm_toL2_eq_norm_toL2Domain s D hD.measurableSet] at hg
    change min («λ» / 2) 1 * ‖u‖ ^ 2 -
      (min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ) *
        ‖HsZero.toL2Domain s D u‖ ^ 2 ≤
          jumpTruncatedZeroBilin hd hK hlambda hΛ D ρ t u u
    simpa only [jumpTruncatedZeroBilin_apply, Submodule.norm_coe] using hg

theorem jumpTruncatedForm_nonnegative {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (u : Hs d s) :
    0 ≤ (jumpTruncatedForm hd hs hs1 hK hlambda hΛ hρ).form t u u := by
  exact jumpTruncatedEnergy_nonnegative K ρ t u

theorem jumpTruncatedZeroForm_nonnegative {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (u : HsZero d s D) :
    0 ≤ (jumpTruncatedZeroForm hd hs hs1 D hD hK hlambda hΛ hρ).form t u u := by
  exact jumpTruncatedEnergy_nonnegative K ρ t (u : Hs d s)

@[simp] theorem jumpTruncatedForm_apply {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) (u v : Hs d s) :
    (jumpTruncatedForm hd hs hs1 hK hlambda hΛ hρ).form t u v =
      energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s u) (Hs.toL2 s v) := by
  exact jumpTruncatedBilin_apply hd hK hlambda hΛ ρ t u v

@[simp] theorem jumpTruncatedZeroForm_apply {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) (u v : HsZero d s D) :
    (jumpTruncatedZeroForm hd hs hs1 D hD hK hlambda hΛ hρ).form t u v =
      energyForm (jumpTruncatedKernel K ρ) t
        (Hs.toL2 s (u : Hs d s)) (Hs.toL2 s (v : Hs d s)) := by
  exact jumpTruncatedZeroBilin_apply hd hK hlambda hΛ D ρ t u v

theorem jumpTruncatedForm_garding {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) (u : Hs d s) :
    min («λ» / 2) 1 * ‖u‖ ^ 2 -
      (min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ) *
        ‖Hs.toL2 s u‖ ^ 2 ≤
      (jumpTruncatedForm hd hs hs1 hK hlambda hΛ hρ).form t u u := by
  simpa only [jumpTruncatedForm_apply, jumpTruncatedEnergy] using
    jumpTruncatedEnergy_garding hd hs hs1 hK hlambda hΛ hρ t u

theorem jumpTruncatedZeroForm_garding {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) (u : HsZero d s D) :
    min («λ» / 2) 1 * ‖u‖ ^ 2 -
      (min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ) *
        ‖HsZero.toL2Domain s D u‖ ^ 2 ≤
      (jumpTruncatedZeroForm hd hs hs1 D hD hK hlambda hΛ hρ).form t u u := by
  have hg := jumpTruncatedEnergy_garding hd hs hs1 hK hlambda hΛ hρ t
    (u : Hs d s)
  rw [HsZero.norm_toL2_eq_norm_toL2Domain s D hD.measurableSet] at hg
  simpa only [jumpTruncatedZeroForm_apply, Submodule.norm_coe,
    jumpTruncatedEnergy] using hg

/-- Adding precisely the computed L² loss and graph-space mass is coercive. -/
theorem jumpTruncatedForm_massShift_coercive {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    IsCoercive ((jumpTruncatedForm hd hs hs1 hK hlambda hΛ hρ).shiftedForm
      (min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ) t) :=
  (jumpTruncatedForm hd hs hs1 hK hlambda hΛ hρ).shiftedForm_coercive
    _ (le_refl _) t

theorem jumpTruncatedZeroForm_massShift_coercive {d : ℕ} {s «λ» Λ : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : HsZero d s D,
      c * ‖u‖ * ‖u‖ ≤
        (jumpTruncatedZeroForm hd hs hs1 D hD hK hlambda hΛ hρ).shiftedForm
          (min («λ» / 2) 1 + jumpTruncatedLoss d s Λ ρ) t u u := by
  exact (jumpTruncatedZeroForm hd hs hs1 D hD hK hlambda hΛ hρ).shiftedForm_coercive
    _ (le_refl _) t

end MathLeanDirichletHeatKernelBounds.Internal.Variational
