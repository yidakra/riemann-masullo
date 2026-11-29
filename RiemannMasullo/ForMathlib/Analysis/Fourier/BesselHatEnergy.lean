module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselInterpolation

/-!
# The envelope and the fractional hat energy (chunks A5 and A6)

* `norm_sub_sq_le_mul_lintegral`: `|h t - h u|² ≤ |t - u| ∫_{[u,t]} |h'|²` (fundamental theorem
  of calculus and Cauchy–Schwarz).
* `lintegral_kernel_mul_norm_sub_sq_le` (Tonelli): the step-3 bound
  `∫∫ k̃_γ(t) k̃_γ(u) |h t - h u|² J(t - u)` is at most `∫ |h'(v)|² L(v - γ)`, where
  `L = besselEnvelopeLIntegral σ` is the `∫⁻` form of `2 · 2π · besselEnvelope σ`.
* `besselEnvelope_nonneg`, and `integrable_pow_mul_besselEnvelope` for every `N`, from
  `∫ x² J < ∞` and the exponential decay of `k_σ`.
* `fractionalHatEnergy`: the analogue of `lineHatEnergy` for `1/2 < σ < 1`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter
open scoped ENNReal

namespace RiemannMasullo

variable {σ : ℝ}

/-- A5. The envelope of the bound. -/
noncomputable def besselEnvelope (σ v : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (2⁻¹ * ∫ t, ∫ u, (uIcc u t).indicator (fun _ ↦ (1 : ℝ)) v *
    (besselKernel σ t / besselKernel σ 0) * (besselKernel σ u / besselKernel σ 0) *
      jumpKernel σ (t - u) * |t - u|)

/-! ## Cauchy–Schwarz on an interval -/

/-- `(∫_u^t f)² ≤ (t - u) ∫_u^t f²` for continuous `f` and `u ≤ t`. -/
theorem sq_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {u t : ℝ} (hut : u ≤ t) :
    (∫ v in u..t, f v) ^ 2 ≤ (t - u) * ∫ v in u..t, f v ^ 2 := by
  rcases hut.lt_or_eq with hlt | heq
  · set d := t - u with hd
    have hd0 : 0 < d := sub_pos.mpr hlt
    set I := ∫ v in u..t, f v
    set J := ∫ v in u..t, f v ^ 2
    set m := I / d with hm
    have hmd : I = m * d := by rw [hm, div_mul_cancel₀ _ hd0.ne']
    have h0' : 0 ≤ ∫ v in u..t, (f v - m) ^ 2 :=
      intervalIntegral.integral_nonneg hut fun v _ ↦ sq_nonneg _
    have hexp : ∫ v in u..t, (f v - m) ^ 2 = J - 2 * m * I + m ^ 2 * d := by
      have e : (fun v ↦ (f v - m) ^ 2) = fun v ↦ (f v ^ 2 - 2 * m * f v) + m ^ 2 := by
        funext v; ring
      have i1 : IntervalIntegrable (fun v ↦ f v ^ 2 - 2 * m * f v) volume u t :=
        (by fun_prop : Continuous fun v ↦ f v ^ 2 - 2 * m * f v).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun v ↦ f v ^ 2) volume u t :=
        (by fun_prop : Continuous fun v ↦ f v ^ 2).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun v ↦ 2 * m * f v) volume u t :=
        (by fun_prop : Continuous fun v ↦ 2 * m * f v).intervalIntegrable _ _
      rw [e, intervalIntegral.integral_add i1 intervalIntegrable_const,
        intervalIntegral.integral_sub i2 i3, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      show _ = (∫ v in u..t, f v ^ 2) - 2 * m * (∫ v in u..t, f v) + m ^ 2 * (t - u)
      ring
    rw [hexp, hmd] at h0'
    rw [hmd]
    nlinarith [mul_nonneg hd0.le h0']
  · subst heq
    simp

/-- **A5.** `|h t - h u|² ≤ |t - u| ∫_{[u,t]} |h'|²`. -/
theorem norm_sub_sq_le_mul_lintegral {h h' : ℝ → ℂ} (hd : ∀ x, HasDerivAt h (h' x) x)
    (hc : Continuous h') (t u : ℝ) :
    ‖h t - h u‖ₑ ^ 2 ≤ ENNReal.ofReal |t - u| * ∫⁻ v in uIcc u t, ‖h' v‖ₑ ^ 2 := by
  wlog hut : u ≤ t generalizing t u
  · have := this u t (le_of_not_ge hut)
    rwa [show ‖h u - h t‖ₑ = ‖h t - h u‖ₑ by rw [← eNorm_neg, neg_sub], abs_sub_comm,
      uIcc_comm] at this
  have hftc : h t - h u = ∫ v in u..t, h' v :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (hc.intervalIntegrable _ _)).symm
  have hn : ‖h t - h u‖ ≤ ∫ v in u..t, ‖h' v‖ := by
    rw [hftc]; exact intervalIntegral.norm_integral_le_integral_norm hut
  have hcs := sq_intervalIntegral_le hc.norm hut
  have hsq : ‖h t - h u‖ ^ 2 ≤ (t - u) * ∫ v in u..t, ‖h' v‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs
  have hint : IntegrableOn (fun v ↦ ‖h' v‖ ^ 2) (Icc u t) := (hc.norm.pow 2).integrableOn_Icc
  have hlin : ENNReal.ofReal (∫ v in u..t, ‖h' v‖ ^ 2) = ∫⁻ v in uIcc u t, ‖h' v‖ₑ ^ 2 := by
    rw [intervalIntegral.integral_of_le hut, uIcc_of_le hut, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    simp only [enorm_sq_eq_ofReal]
  rw [enorm_sq_eq_ofReal, abs_of_nonneg (sub_nonneg.mpr hut), ← hlin,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hut)]
  exact ENNReal.ofReal_le_ofReal hsq

/-! ## The envelope as a lower integral -/

/-- The integrand of `besselEnvelope`. -/
noncomputable def besselEnvelopeIntegrand (σ v t u : ℝ) : ℝ :=
  (uIcc u t).indicator (fun _ ↦ (1 : ℝ)) v *
    (besselKernel σ t / besselKernel σ 0) * (besselKernel σ u / besselKernel σ 0) *
      jumpKernel σ (t - u) * |t - u|

/-- The envelope as an iterated lower integral, `2 · 2π · besselEnvelope` where it is finite. -/
noncomputable def besselEnvelopeLIntegral (σ v : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ v t u)

/-- `besselEnvelope` in terms of `besselEnvelopeIntegrand`. -/
theorem besselEnvelope_eq (σ v : ℝ) : besselEnvelope σ v =
    (2 * Real.pi)⁻¹ * (2⁻¹ * ∫ t, ∫ u, besselEnvelopeIntegrand σ v t u) := rfl

/-- The integrand of the envelope is nonnegative. -/
theorem besselEnvelopeIntegrand_nonneg (h0 : 1 / 2 < σ) (h1 : σ < 1) (v t u : ℝ) :
    0 ≤ besselEnvelopeIntegrand σ v t u := by
  have hk0 := besselKernel_pos h0 0
  have hkt := besselKernel_pos h0 t
  have hku := besselKernel_pos h0 u
  have hJ := jumpKernel_nonneg (by linarith : (0 : ℝ) ≤ σ) h1 (t - u)
  unfold besselEnvelopeIntegrand
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ (by positivity)) (by positivity)) hJ)
    (abs_nonneg _)
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- The envelope is nonnegative. -/
theorem besselEnvelope_nonneg {σ : ℝ} (h0 : 1 / 2 < σ) (h1 : σ < 1) (v : ℝ) :
    0 ≤ besselEnvelope σ v := by
  rw [besselEnvelope_eq]
  refine mul_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)
  exact integral_nonneg fun t ↦ integral_nonneg fun u ↦ besselEnvelopeIntegrand_nonneg h0 h1 v t u

/-- The indicator of `h x ∈ [f x, g x]` is measurable. -/
theorem measurable_indicator_uIcc {X : Type*} [MeasurableSpace X] {f g k : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    Measurable fun x ↦ (uIcc (f x) (g x)).indicator (fun _ ↦ (1 : ℝ)) (k x) := by
  have hS : MeasurableSet {x | k x ∈ uIcc (f x) (g x)} := by
    simp only [uIcc, mem_Icc, ofPred_and]
    exact (measurableSet_le (hf.inf hg) hk).inter (measurableSet_le hk (hf.sup hg))
  have e : (fun x ↦ (uIcc (f x) (g x)).indicator (fun _ ↦ (1 : ℝ)) (k x)) =
      {x | k x ∈ uIcc (f x) (g x)}.indicator fun _ ↦ 1 := by
    funext x
    by_cases hx : k x ∈ uIcc (f x) (g x) <;> simp [hx]
  rw [e]
  exact measurable_const.indicator hS

/-- The integrand of the envelope is jointly measurable. -/
theorem measurable_besselEnvelopeIntegrand (h0 : 1 / 2 < σ) {X : Type*} [MeasurableSpace X]
    {fv ft fu : X → ℝ} (hv : Measurable fv) (ht : Measurable ft) (hu : Measurable fu) :
    Measurable fun x ↦ besselEnvelopeIntegrand σ (fv x) (ft x) (fu x) := by
  have hk := (continuous_besselKernel h0).measurable
  have hJ := measurable_jumpKernel σ
  unfold besselEnvelopeIntegrand
  exact ((((measurable_indicator_uIcc hu ht hv).mul ((hk.comp ht).div_const _)).mul
    ((hk.comp hu).div_const _)).mul (hJ.comp (ht.sub hu))).mul
    (continuous_abs.measurable.comp (ht.sub hu))

/-- The lower-integral envelope is measurable. -/
theorem measurable_besselEnvelopeLIntegral (h0 : 1 / 2 < σ) :
    Measurable (besselEnvelopeLIntegral σ) := by
  unfold besselEnvelopeLIntegral
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦
    ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ p.1 p.2 u)) ?_
  refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ ↦
    ENNReal.ofReal (besselEnvelopeIntegrand σ q.1.1 q.1.2 q.2)) ?_
  exact (measurable_besselEnvelopeIntegrand h0 (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd).ennreal_ofReal

/-- Where `besselEnvelopeLIntegral` is finite, the envelope is `(2π)⁻¹ ½` of it. -/
theorem besselEnvelope_eq_toReal (h0 : 1 / 2 < σ) (h1 : σ < 1) {v : ℝ}
    (hv : besselEnvelopeLIntegral σ v < ∞) :
    besselEnvelope σ v = (2 * Real.pi)⁻¹ * (2⁻¹ * (besselEnvelopeLIntegral σ v).toReal) := by
  rw [besselEnvelope_eq]
  congr 2
  have hm (t : ℝ) : Measurable fun u ↦ besselEnvelopeIntegrand σ v t u :=
    measurable_besselEnvelopeIntegrand h0 measurable_const measurable_const measurable_id
  have hI (t : ℝ) : ∫ u, besselEnvelopeIntegrand σ v t u =
      (∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ v t u)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u ↦ besselEnvelopeIntegrand_nonneg h0 h1 _ _ _) (hm t).aestronglyMeasurable
  have hIm : Measurable fun t ↦ ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ v t u) :=
    Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ ↦
      ENNReal.ofReal (besselEnvelopeIntegrand σ v q.1 q.2))
      (measurable_besselEnvelopeIntegrand h0 measurable_const measurable_fst
        measurable_snd).ennreal_ofReal
  simp_rw [hI]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t ↦ ENNReal.toReal_nonneg)
    hIm.ennreal_toReal.aestronglyMeasurable, besselEnvelopeLIntegral]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hIm hv.ne] with t ht
  exact ENNReal.ofReal_toReal ht.ne

/-! ## Tonelli -/

/-- Exchange of three iterated lower integrals. -/
theorem lintegral_lintegral_lintegral_swap {F : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) :
    ∫⁻ t, ∫⁻ u, ∫⁻ v, F v t u = ∫⁻ v, ∫⁻ t, ∫⁻ u, F v t u := by
  have h1 (t : ℝ) : ∫⁻ u, ∫⁻ v, F v t u = ∫⁻ v, ∫⁻ u, F v t u :=
    lintegral_lintegral_swap (hF.comp (by fun_prop : Measurable fun q : ℝ × ℝ ↦
      (q.2, t, q.1))).aemeasurable
  simp_rw [h1]
  refine lintegral_lintegral_swap ?_
  exact (Measurable.lintegral_prod_right' (f := fun r : (ℝ × ℝ) × ℝ ↦ F r.1.2 r.1.1 r.2)
    (hF.comp (by fun_prop : Measurable fun r : (ℝ × ℝ) × ℝ ↦ (r.1.2, r.1.1, r.2)))).aemeasurable

private theorem mem_uIcc_sub_iff {v t u γ : ℝ} :
    v - γ ∈ uIcc (u - γ) (t - γ) ↔ v ∈ uIcc u t := by
  simp only [mem_uIcc]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- The shifted integrand is an indicator in `v`. -/
theorem besselEnvelopeIntegrand_sub (γ v t u : ℝ) :
    besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ) = (uIcc u t).indicator (fun _ ↦ (1 : ℝ)) v *
      (besselKernel σ (t - γ) / besselKernel σ 0 * (besselKernel σ (u - γ) / besselKernel σ 0) *
        jumpKernel σ (t - u) * |t - u|) := by
  unfold besselEnvelopeIntegrand
  rw [show t - γ - (u - γ) = t - u by ring]
  by_cases hv : v ∈ uIcc u t
  · rw [indicator_of_mem (mem_uIcc_sub_iff.mpr hv), indicator_of_mem hv]
    ring
  · rw [indicator_of_notMem (fun h ↦ hv (mem_uIcc_sub_iff.mp h)), indicator_of_notMem hv]
    ring

/-- Integrating the shifted integrand against `g` in `v` gives an integral over `[u, t]`. -/
theorem lintegral_ofReal_besselEnvelopeIntegrand_mul (γ t u : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ v, ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ)) * g v =
      ENNReal.ofReal (besselKernel σ (t - γ) / besselKernel σ 0 *
        (besselKernel σ (u - γ) / besselKernel σ 0) * jumpKernel σ (t - u) * |t - u|) *
          ∫⁻ v in uIcc u t, g v := by
  set C := besselKernel σ (t - γ) / besselKernel σ 0 *
    (besselKernel σ (u - γ) / besselKernel σ 0) * jumpKernel σ (t - u) * |t - u|
  have hpt (v : ℝ) : ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ)) * g v =
      (uIcc u t).indicator (fun v ↦ ENNReal.ofReal C * g v) v := by
    rw [besselEnvelopeIntegrand_sub]
    by_cases hv : v ∈ uIcc u t
    · rw [indicator_of_mem hv, indicator_of_mem hv, one_mul]
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_mul, ENNReal.ofReal_zero,
        zero_mul]
  rw [lintegral_congr hpt, lintegral_indicator measurableSet_uIcc,
    lintegral_const_mul _ hg]

/-- **A5, Tonelli.** The step-3 bound is at most `∫ |h'(v)|² L(v - γ)`. -/
theorem lintegral_kernel_mul_norm_sub_sq_le (h0 : 1 / 2 < σ) (h1 : σ < 1) (γ : ℝ)
    {h h' : ℝ → ℂ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
    ∫⁻ p, ENNReal.ofReal (besselKernel σ (p.1 - γ) / besselKernel σ 0 *
        (besselKernel σ (p.2 - γ) / besselKernel σ 0)) * ‖h p.1 - h p.2‖ₑ ^ 2
          ∂jumpMeasure σ ≤
      ∫⁻ v, ‖h' v‖ₑ ^ 2 * besselEnvelopeLIntegral σ (v - γ) := by
  have hk := (continuous_besselKernel h0).measurable
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hhm := hh.measurable
  have hcm := hc.measurable
  have hk0 := besselKernel_pos h0 0
  have hg : Measurable fun v ↦ ‖h' v‖ₑ ^ 2 := by fun_prop
  have hFm : Measurable fun p : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (besselEnvelopeIntegrand σ (p.1 - γ) (p.2.1 - γ) (p.2.2 - γ)) *
        ‖h' p.1‖ₑ ^ 2 :=
    (measurable_besselEnvelopeIntegrand h0 (measurable_fst.sub_const _)
      ((measurable_fst.comp measurable_snd).sub_const _)
      ((measurable_snd.comp measurable_snd).sub_const _)).ennreal_ofReal.mul
        (hg.comp measurable_fst)
  have hpt (t u : ℝ) : ENNReal.ofReal (besselKernel σ (t - γ) / besselKernel σ 0 *
      (besselKernel σ (u - γ) / besselKernel σ 0)) * ‖h t - h u‖ₑ ^ 2 *
        ENNReal.ofReal (jumpKernel σ (t - u)) ≤
      ∫⁻ v, ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ)) *
        ‖h' v‖ₑ ^ 2 := by
    have hkt : 0 ≤ besselKernel σ (t - γ) / besselKernel σ 0 :=
      (div_pos (besselKernel_pos h0 _) hk0).le
    have hku : 0 ≤ besselKernel σ (u - γ) / besselKernel σ 0 :=
      (div_pos (besselKernel_pos h0 _) hk0).le
    have hJ := jumpKernel_nonneg (by linarith : (0 : ℝ) ≤ σ) h1 (t - u)
    rw [lintegral_ofReal_besselEnvelopeIntegrand_mul γ t u hg]
    calc ENNReal.ofReal (besselKernel σ (t - γ) / besselKernel σ 0 *
          (besselKernel σ (u - γ) / besselKernel σ 0)) * ‖h t - h u‖ₑ ^ 2 *
            ENNReal.ofReal (jumpKernel σ (t - u)) ≤
          ENNReal.ofReal (besselKernel σ (t - γ) / besselKernel σ 0 *
            (besselKernel σ (u - γ) / besselKernel σ 0)) *
            (ENNReal.ofReal |t - u| * ∫⁻ v in uIcc u t, ‖h' v‖ₑ ^ 2) *
              ENNReal.ofReal (jumpKernel σ (t - u)) := by
          gcongr
          exact norm_sub_sq_le_mul_lintegral hd hc t u
      _ = _ := by
          rw [ENNReal.ofReal_mul (p := besselKernel σ (t - γ) / besselKernel σ 0 *
              (besselKernel σ (u - γ) / besselKernel σ 0) * jumpKernel σ (t - u))
              (by positivity),
            ENNReal.ofReal_mul (p := besselKernel σ (t - γ) / besselKernel σ 0 *
              (besselKernel σ (u - γ) / besselKernel σ 0)) (by positivity)]
          ring
  have hJm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (besselKernel σ (p.1 - γ) /
      besselKernel σ 0 * (besselKernel σ (p.2 - γ) / besselKernel σ 0)) *
        ‖h p.1 - h p.2‖ₑ ^ 2 :=
    ((((hk.comp (measurable_fst.sub_const γ)).div_const _).mul
      ((hk.comp (measurable_snd.sub_const γ)).div_const _)).ennreal_ofReal).mul (by fun_prop)
  rw [lintegral_jumpMeasure σ hJm]
  refine (lintegral_mono fun t ↦ lintegral_mono fun u ↦ hpt t u).trans_eq ?_
  rw [lintegral_lintegral_lintegral_swap (F := fun v t u ↦
    ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ)) * ‖h' v‖ₑ ^ 2) hFm]
  refine lintegral_congr fun v ↦ ?_
  have hm1 (t : ℝ) : Measurable fun u ↦
      ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ)) :=
    (measurable_besselEnvelopeIntegrand h0 measurable_const measurable_const
      (measurable_id.sub_const _)).ennreal_ofReal
  have hm2 : Measurable fun t ↦ ∫⁻ u,
      ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ)) :=
    Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ ↦
      ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (q.1 - γ) (q.2 - γ)))
      (measurable_besselEnvelopeIntegrand h0 measurable_const
        (measurable_fst.sub_const _) (measurable_snd.sub_const _)).ennreal_ofReal
  have e1 (t : ℝ) : ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ)) *
      ‖h' v‖ₑ ^ 2 = (∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ))) *
        ‖h' v‖ₑ ^ 2 := lintegral_mul_const _ (hm1 t)
  rw [lintegral_congr e1, lintegral_mul_const _ hm2, mul_comm]
  refine congrArg (fun z ↦ ‖h' v‖ₑ ^ 2 * z) ?_
  calc ∫⁻ t, ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) (u - γ)) =
        ∫⁻ t, ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) u) :=
      lintegral_congr fun t ↦ lintegral_sub_right_eq_self
        (fun u ↦ ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) (t - γ) u)) γ
    _ = ∫⁻ t, ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) t u) :=
      lintegral_sub_right_eq_self
        (fun t ↦ ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ (v - γ) t u)) γ

/-! ## Moments of the envelope -/

/-- `(1 + |x|)^n e^{-|x|/2} ≤ C (1 + x²)⁻¹`. -/
theorem exists_one_add_abs_pow_mul_exp_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ n * Real.exp (-|x| / 2) ≤ C * (1 + x ^ 2)⁻¹ := by
  refine ⟨2 ^ (n + 2) * ((n + 2).factorial : ℝ) * Real.exp (1 / 2), by positivity, fun x ↦ ?_⟩
  have hy := abs_nonneg x
  have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 := Real.pow_div_factorial_le_exp ((1 + |x|) / 2) (by positivity) (n + 2)
  rw [div_le_iff₀ hf, div_pow] at h1
  have h2 : (1 + |x|) ^ (n + 2) ≤
      2 ^ (n + 2) * ((n + 2).factorial : ℝ) * Real.exp (1 / 2) * Real.exp (|x| / 2) := by
    have e : Real.exp ((1 + |x|) / 2) = Real.exp (1 / 2) * Real.exp (|x| / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, div_le_iff₀ (by positivity)] at h1
    linarith
  have h3 : (1 + |x|) ^ n * (1 + x ^ 2) ≤ (1 + |x|) ^ (n + 2) := by
    rw [pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_abs x]
  rw [le_mul_inv_iff₀ (by positivity)]
  calc (1 + |x|) ^ n * Real.exp (-|x| / 2) * (1 + x ^ 2) =
        (1 + |x|) ^ n * (1 + x ^ 2) * Real.exp (-|x| / 2) := by ring
    _ ≤ (2 ^ (n + 2) * ((n + 2).factorial : ℝ) * Real.exp (1 / 2) * Real.exp (|x| / 2)) *
        Real.exp (-|x| / 2) :=
      mul_le_mul_of_nonneg_right (h3.trans h2) (Real.exp_pos _).le
    _ = 2 ^ (n + 2) * ((n + 2).factorial : ℝ) * Real.exp (1 / 2) := by
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add, show |x| / 2 + -|x| / 2 = (0 : ℝ) by ring,
        Real.exp_zero, mul_one]

/-- `k̃ (1 + |x|)^n` is integrable. -/
theorem integrable_besselKernel_div_mul_pow (h0 : 1 / 2 < σ) (n : ℕ) :
    Integrable fun x : ℝ ↦ besselKernel σ x / besselKernel σ 0 * (1 + |x|) ^ n := by
  obtain ⟨C, hC0, hC⟩ := exists_besselKernel_le_exp h0
  obtain ⟨D, hD0, hD⟩ := exists_one_add_abs_pow_mul_exp_le n
  have hk0 := besselKernel_pos h0 0
  refine (integrable_inv_one_add_sq.const_mul (C / besselKernel σ 0 * D)).mono'
    (((continuous_besselKernel h0).div_const _).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (div_pos (besselKernel_pos h0 x) hk0).le (by positivity))]
  calc besselKernel σ x / besselKernel σ 0 * (1 + |x|) ^ n ≤
        C * Real.exp (-|x| / 2) / besselKernel σ 0 * (1 + |x|) ^ n := by
        gcongr; exact hC x
    _ = C / besselKernel σ 0 * ((1 + |x|) ^ n * Real.exp (-|x| / 2)) := by ring
    _ ≤ C / besselKernel σ 0 * (D * (1 + x ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (hD x) (div_nonneg hC0.le hk0.le)
    _ = C / besselKernel σ 0 * D * (1 + x ^ 2)⁻¹ := by ring

private theorem pow_le_add_of_mem_uIcc (N : ℕ) {w t u : ℝ} (hw : w ∈ uIcc u t) :
    (1 + |w|) ^ (2 * N) ≤ (1 + |t|) ^ (2 * N) + (1 + |u|) ^ (2 * N) := by
  have hmax : |w| ≤ max |u| |t| := by
    rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le_max_abs_abs h1 h2
    · rw [max_comm]; exact abs_le_max_abs_abs h1 h2
  rcases le_total |u| |t| with h | h
  · rw [max_eq_right h] at hmax
    have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + |w| ≤ 1 + |t|) (2 * N)
    have : 0 ≤ (1 + |u|) ^ (2 * N) := by positivity
    linarith
  · rw [max_eq_left h] at hmax
    have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + |w| ≤ 1 + |u|) (2 * N)
    have : 0 ≤ (1 + |t|) ^ (2 * N) := by positivity
    linarith

/-- Polynomial moments of the envelope, in `ℝ≥0∞`. -/
theorem lintegral_pow_mul_besselEnvelopeLIntegral_lt_top (h0 : 1 / 2 < σ) (h1 : σ < 1)
    (N : ℕ) : ∫⁻ w, ENNReal.ofReal ((1 + |w|) ^ (2 * N)) * besselEnvelopeLIntegral σ w < ∞ := by
  have hk0 := besselKernel_pos h0 0
  have hJm := measurable_jumpKernel σ
  set P : ℝ → ℝ := fun x ↦ (1 + |x|) ^ (2 * N) with hP
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (besselKernel σ x / besselKernel σ 0 * P x)
    with hg
  have hPm : Measurable fun x ↦ ENNReal.ofReal (P x) := by
    simp only [hP]; fun_prop
  have hgm : Measurable g := by
    simp only [hg, hP]
    exact (((continuous_besselKernel h0).div_const _).mul (by fun_prop)).measurable.ennreal_ofReal
  have hFm : Measurable fun p : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (besselEnvelopeIntegrand σ (p.1 - 0) (p.2.1 - 0) (p.2.2 - 0)) *
        ENNReal.ofReal (P p.1) :=
    (measurable_besselEnvelopeIntegrand h0 (measurable_fst.sub_const _)
      ((measurable_fst.comp measurable_snd).sub_const _)
      ((measurable_snd.comp measurable_snd).sub_const _)).ennreal_ofReal.mul
        (hPm.comp measurable_fst)
  -- Pull the weight inside and exchange the order.
  have hstep1 : ∫⁻ w, ENNReal.ofReal (P w) * besselEnvelopeLIntegral σ w =
      ∫⁻ w, ∫⁻ t, ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ (w - 0) (t - 0) (u - 0)) *
        ENNReal.ofReal (P w) := by
    refine lintegral_congr fun w ↦ ?_
    have hm1 (t : ℝ) : Measurable fun u ↦ ENNReal.ofReal (besselEnvelopeIntegrand σ w t u) :=
      (measurable_besselEnvelopeIntegrand h0 measurable_const measurable_const
        measurable_id).ennreal_ofReal
    have hm2 : Measurable fun t ↦ ∫⁻ u, ENNReal.ofReal (besselEnvelopeIntegrand σ w t u) :=
      Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ ↦
        ENNReal.ofReal (besselEnvelopeIntegrand σ w q.1 q.2))
        (measurable_besselEnvelopeIntegrand h0 measurable_const measurable_fst
          measurable_snd).ennreal_ofReal
    simp only [sub_zero]
    rw [besselEnvelopeLIntegral, mul_comm, ← lintegral_mul_const _ hm2]
    exact lintegral_congr fun t ↦ (lintegral_mul_const _ (hm1 t)).symm
  rw [hstep1, ← lintegral_lintegral_lintegral_swap (F := fun w t u ↦
    ENNReal.ofReal (besselEnvelopeIntegrand σ (w - 0) (t - 0) (u - 0)) *
      ENNReal.ofReal (P w)) hFm]
  -- The pointwise bound in `(t, u)`.
  have hpt (t u : ℝ) : ∫⁻ w, ENNReal.ofReal (besselEnvelopeIntegrand σ (w - 0) (t - 0) (u - 0)) *
      ENNReal.ofReal (P w) ≤
      (g t * ENNReal.ofReal ((t - u) ^ 2) + g u * ENNReal.ofReal ((t - u) ^ 2)) *
        ENNReal.ofReal (jumpKernel σ (t - u)) := by
    rw [lintegral_ofReal_besselEnvelopeIntegrand_mul 0 t u hPm]
    simp only [sub_zero]
    have hkt := div_pos (besselKernel_pos h0 t) hk0
    have hku := div_pos (besselKernel_pos h0 u) hk0
    have hkt1 : besselKernel σ t / besselKernel σ 0 ≤ 1 :=
      (div_le_one hk0).mpr (besselKernel_le_besselKernel_zero h0 t)
    have hku1 : besselKernel σ u / besselKernel σ 0 ≤ 1 :=
      (div_le_one hk0).mpr (besselKernel_le_besselKernel_zero h0 u)
    have hJ := jumpKernel_nonneg (by linarith : (0 : ℝ) ≤ σ) h1 (t - u)
    have hPt : 0 ≤ P t := by positivity
    have hPu : 0 ≤ P u := by positivity
    have hset : ∫⁻ w in uIcc u t, ENNReal.ofReal (P w) ≤
        ENNReal.ofReal (P t + P u) * ENNReal.ofReal |t - u| := by
      calc ∫⁻ w in uIcc u t, ENNReal.ofReal (P w) ≤
            ∫⁻ w in uIcc u t, ENNReal.ofReal (P t + P u) :=
          setLIntegral_mono measurable_const fun w hw ↦
            ENNReal.ofReal_le_ofReal (pow_le_add_of_mem_uIcc N hw)
        _ = _ := by rw [setLIntegral_const, Real.volume_interval]
    set a := besselKernel σ t / besselKernel σ 0
    set b := besselKernel σ u / besselKernel σ 0
    calc ENNReal.ofReal (a * b * jumpKernel σ (t - u) * |t - u|) *
          ∫⁻ w in uIcc u t, ENNReal.ofReal (P w) ≤
        ENNReal.ofReal (a * b * jumpKernel σ (t - u) * |t - u|) *
          (ENNReal.ofReal (P t + P u) * ENNReal.ofReal |t - u|) := by gcongr
      _ = ENNReal.ofReal (a * b * (P t + P u) * (t - u) ^ 2 * jumpKernel σ (t - u)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← sq_abs (t - u)]
        ring
      _ ≤ ENNReal.ofReal ((a * P t + b * P u) * (t - u) ^ 2 * jumpKernel σ (t - u)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hJ
        have e1 : a * b * P t ≤ a * P t := by
          calc a * b * P t = a * P t * b := by ring
            _ ≤ a * P t * 1 := mul_le_mul_of_nonneg_left hku1 (by positivity)
            _ = a * P t := mul_one _
        have e2 : a * b * P u ≤ b * P u := by
          calc a * b * P u = b * P u * a := by ring
            _ ≤ b * P u * 1 := mul_le_mul_of_nonneg_left hkt1 (by positivity)
            _ = b * P u := mul_one _
        nlinarith
      _ = _ := by
        simp only [hg]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hfm : Measurable fun p : ℝ × ℝ ↦
      g p.1 * ENNReal.ofReal ((p.1 - p.2) ^ 2) + g p.2 * ENNReal.ofReal ((p.1 - p.2) ^ 2) := by
    fun_prop
  refine (lintegral_mono fun t ↦ lintegral_mono fun u ↦ hpt t u).trans_lt ?_
  rw [← lintegral_jumpMeasure σ hfm, lintegral_add_left (by fun_prop),
    lintegral_mul_sq_jumpMeasure_fst σ hgm, lintegral_mul_sq_jumpMeasure_snd σ hgm]
  have hgi : ∫⁻ x, g x < ∞ := by
    simp only [hg, hP]
    exact (integrable_besselKernel_div_mul_pow h0 (2 * N)).lintegral_lt_top
  have hC := (integrable_sq_mul_jumpKernel (by linarith : (0 : ℝ) < σ) h1).lintegral_lt_top
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hgi hC, ENNReal.mul_lt_top hgi hC⟩

/-- Polynomial moments of the envelope: `(1 + |v|)^{2N} besselEnvelope σ v` is integrable for
every `N`. -/
theorem integrable_pow_mul_besselEnvelope {σ : ℝ} (h0 : 1 / 2 < σ) (h1 : σ < 1) (N : ℕ) :
    Integrable fun v : ℝ ↦ (1 + |v|) ^ (2 * N) * besselEnvelope σ v := by
  have hLm := measurable_besselEnvelopeLIntegral h0
  have hfin0 : ∫⁻ w, besselEnvelopeLIntegral σ w < ∞ := by
    simpa using lintegral_pow_mul_besselEnvelopeLIntegral_lt_top h0 h1 0
  have hae : ∀ᵐ v, besselEnvelope σ v =
      (2 * Real.pi)⁻¹ * (2⁻¹ * (besselEnvelopeLIntegral σ v).toReal) :=
    (ae_lt_top hLm hfin0.ne).mono fun v hv ↦ besselEnvelope_eq_toReal h0 h1 hv
  have hint : Integrable fun v : ℝ ↦ (1 + |v|) ^ (2 * N) *
      ((2 * Real.pi)⁻¹ * (2⁻¹ * (besselEnvelopeLIntegral σ v).toReal)) := by
    refine ⟨((by fun_prop : Measurable fun v : ℝ ↦ (1 + |v|) ^ (2 * N)).mul
      ((hLm.ennreal_toReal.const_mul _).const_mul _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v ↦ by positivity)]
    calc ∫⁻ v, ENNReal.ofReal ((1 + |v|) ^ (2 * N) *
          ((2 * Real.pi)⁻¹ * (2⁻¹ * (besselEnvelopeLIntegral σ v).toReal))) ≤
        ∫⁻ v, ENNReal.ofReal ((2 * Real.pi)⁻¹ * 2⁻¹) *
          (ENNReal.ofReal ((1 + |v|) ^ (2 * N)) * besselEnvelopeLIntegral σ v) := by
          refine lintegral_mono fun v ↦ ?_
          rw [show (1 + |v|) ^ (2 * N) * ((2 * Real.pi)⁻¹ * (2⁻¹ *
              (besselEnvelopeLIntegral σ v).toReal)) = ((2 * Real.pi)⁻¹ * 2⁻¹) *
                ((1 + |v|) ^ (2 * N) * (besselEnvelopeLIntegral σ v).toReal) by ring,
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (p := (1 + |v|) ^ (2 * N)) (by positivity)]
          gcongr
          exact ENNReal.ofReal_toReal_le
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * 2⁻¹) *
          ∫⁻ v, ENNReal.ofReal ((1 + |v|) ^ (2 * N)) * besselEnvelopeLIntegral σ v :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_pow_mul_besselEnvelopeLIntegral_lt_top h0 h1 N)
  exact hint.congr (hae.mono fun v hv ↦ congrArg (fun z ↦ (1 + |v|) ^ (2 * N) * z) hv.symm)

/-! ## The fractional hat energy -/

/-- **A6. The fractional hat energy**: the analogue of `lineHatEnergy` for `1/2 < σ < 1`, with
the minimum-norm interpolant of the finite node set `T` in place of the hat. -/
theorem fractionalHatEnergy {σ : ℝ} (h0 : 1 / 2 < σ) (h1 : σ < 1) {T : Finset ℝ} {γ : ℝ}
    (hγ : γ ∈ T) (c : ℝ → ℂ)
    (hc : ∀ u ∈ T, ∑ t ∈ T, c t * (besselKernel σ (u - t) : ℂ) = if u = γ then 1 else 0)
    {M : ℝ → ℂ} (hM : Differentiable ℝ M) (hM' : Continuous (deriv M))
    (hMb : ∃ B, ∀ ξ, ‖M ξ‖ ≤ B) (hM'b : ∃ B, ∀ ξ, ‖deriv M ξ‖ ≤ B)
    {V : ℝ → ℂ} (hVc : Continuous V) (hVi : Integrable V)
    (hV : ∀ ξ : ℝ, ∫ τ, V τ * Complex.exp (↑(ξ * τ) * Complex.I) =
      (M ξ - M γ) * ∑ t ∈ T, c t * (besselKernel σ (ξ - t) : ℂ)) :
    ∫ τ, ‖V τ‖ ^ 2 * (1 + τ ^ 2) ^ σ ≤ ∫ ξ, ‖deriv M ξ‖ ^ 2 * besselEnvelope σ (ξ - γ) := by
  obtain ⟨BM, hBM⟩ := hMb
  obtain ⟨B', hB'⟩ := hM'b
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0)
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  -- The multiplier `h = M - M γ`.
  set h : ℝ → ℂ := fun ξ ↦ M ξ - M γ with hhdef
  have hhc : Continuous h := hM.continuous.sub continuous_const
  have hhH (ξ : ℝ) : ‖h ξ‖ ≤ 2 * BM :=
    (norm_sub_le _ _).trans (by linarith [hBM ξ, hBM γ])
  have hlip (t u : ℝ) : ‖h t - h u‖ ≤ B' * |t - u| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := M) (s := univ) (fun x _ ↦ hM x)
      (fun x _ ↦ hB' x) convex_univ (mem_univ u) (mem_univ t)
    simpa [hhdef, Real.norm_eq_abs] using this
  have hγ0 : h γ = 0 := sub_self _
  have hd (x : ℝ) : HasDerivAt h (deriv M x) x := (hM x).hasDerivAt.sub_const _
  -- The frequency profile `G = h x̂`.
  set G : ℝ → ℂ := fun ξ ↦ h ξ * besselInterp σ T c ξ with hG
  have hGi : Integrable G :=
    (integrable_besselInterp h0).bdd_mul hhc.aestronglyMeasurable (ae_of_all _ hhH)
  have hG2 : MemLp G 2 := by
    refine memLp_two_of_integrable_of_bound hGi
      (C := 2 * BM * ((∑ t ∈ T, ‖c t‖) * besselKernel σ 0)) fun ξ ↦ ?_
    rw [hG, norm_mul]
    exact mul_le_mul (hhH ξ) (norm_besselInterp_le_sum h0 ξ) (norm_nonneg _)
      ((norm_nonneg _).trans (hhH ξ))
  have hV' (ξ : ℝ) : ∫ τ, V τ * Complex.exp (↑(ξ * τ) * Complex.I) = G ξ := hV ξ
  -- Fourier inversion: `U_G = V`.
  have hUG (τ : ℝ) : angularInvFourier G τ = V τ := by
    have hinv := fourierInv_angular hVi hVc (by simp_rw [hV']; exact hGi) τ
    simp_rw [hV'] at hinv
    rw [angularInvFourier, hinv, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  have hkey := lintegral_weight_angularInvFourier h0 h1 hGi hG2
  simp_rw [hUG] at hkey
  -- Steps 3 and 4.
  have hstep3 := besselEnergy_mul_besselInterp_le h0 h1 hγ hc hhc hhH hlip hγ0
  have hstep4 := lintegral_kernel_mul_norm_sub_sq_le h0 h1 γ hd hM'
  -- The envelope.
  have hLm := measurable_besselEnvelopeLIntegral h0
  have hfin0 : ∫⁻ w, besselEnvelopeLIntegral σ w < ∞ := by
    simpa using lintegral_pow_mul_besselEnvelopeLIntegral_lt_top h0 h1 0
  have hfinγ : ∫⁻ v, besselEnvelopeLIntegral σ (v - γ) < ∞ := by
    rw [lintegral_sub_right_eq_self (besselEnvelopeLIntegral σ) γ]
    exact hfin0
  have haeγ : ∀ᵐ v, besselEnvelopeLIntegral σ (v - γ) < ∞ :=
    ae_lt_top (hLm.comp (measurable_id.sub_const γ)) hfinγ.ne
  have henv : ∀ᵐ v, ENNReal.ofReal (besselEnvelope σ (v - γ)) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * (2⁻¹ * besselEnvelopeLIntegral σ (v - γ)) := by
    filter_upwards [haeγ] with v hv
    rw [besselEnvelope_eq_toReal h0 h1 hv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hv.ne,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hEi : Integrable fun ξ ↦ besselEnvelope σ (ξ - γ) := by
    have := integrable_pow_mul_besselEnvelope h0 h1 0
    simp only [mul_zero, pow_zero, one_mul] at this
    exact this.comp_sub_right γ
  have hE0 (ξ : ℝ) : 0 ≤ besselEnvelope σ (ξ - γ) := besselEnvelope_nonneg h0 h1 _
  -- The chain in `ℝ≥0∞`.
  have hchain : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖V τ‖ₑ ^ 2 ≤
      ∫⁻ ξ, ‖deriv M ξ‖ₑ ^ 2 * ENNReal.ofReal (besselEnvelope σ (ξ - γ)) := by
    rw [hkey]
    calc ENNReal.ofReal (2 * Real.pi)⁻¹ * besselEnergy σ G ≤
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (2⁻¹ * ∫⁻ v, ‖deriv M v‖ₑ ^ 2 * besselEnvelopeLIntegral σ (v - γ)) := by
          gcongr
          exact hstep3.trans (by gcongr)
      _ = ∫⁻ v, ‖deriv M v‖ₑ ^ 2 *
          (ENNReal.ofReal (2 * Real.pi)⁻¹ * (2⁻¹ * besselEnvelopeLIntegral σ (v - γ))) := by
          rw [← lintegral_const_mul' _ _ (by simp),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun v ↦ ?_
          ring
      _ = _ := lintegral_congr_ae (henv.mono fun v hv ↦ by rw [hv])
  have hR : ∫⁻ ξ, ‖deriv M ξ‖ₑ ^ 2 * ENNReal.ofReal (besselEnvelope σ (ξ - γ)) ≠ ∞ := by
    have hle : ∫⁻ ξ, ‖deriv M ξ‖ₑ ^ 2 * ENNReal.ofReal (besselEnvelope σ (ξ - γ)) ≤
        ∫⁻ ξ, ENNReal.ofReal (B' ^ 2) * ENNReal.ofReal (besselEnvelope σ (ξ - γ)) := by
      refine lintegral_mono fun ξ ↦ ?_
      gcongr
      rw [enorm_sq_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hB' ξ) 2)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEi.lintegral_lt_top)).ne
  -- Back to Bochner integrals.
  have hLeq : ∫ τ, ‖V τ‖ ^ 2 * (1 + τ ^ 2) ^ σ =
      (∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖V τ‖ₑ ^ 2).toReal := by
    have hcont : Continuous fun τ : ℝ ↦ ‖V τ‖ ^ 2 * (1 + τ ^ 2) ^ σ :=
      (hVc.norm.pow 2).mul (continuous_one_add_sq_rpow σ)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun τ ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)) hcont.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun τ ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), enorm_sq_eq_ofReal, mul_comm]
  have hReq : ∫ ξ, ‖deriv M ξ‖ ^ 2 * besselEnvelope σ (ξ - γ) =
      (∫⁻ ξ, ‖deriv M ξ‖ₑ ^ 2 * ENNReal.ofReal (besselEnvelope σ (ξ - γ))).toReal := by
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ ‖deriv M ξ‖ ^ 2 *
        besselEnvelope σ (ξ - γ)) volume :=
      (hM'.norm.pow 2).aestronglyMeasurable.mul hEi.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ξ ↦ mul_nonneg (sq_nonneg _) (hE0 ξ))
      hmeas]
    congr 1
    refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), enorm_sq_eq_ofReal]
  rw [hLeq, hReq]
  exact ENNReal.toReal_mono hR hchain

end RiemannMasullo
