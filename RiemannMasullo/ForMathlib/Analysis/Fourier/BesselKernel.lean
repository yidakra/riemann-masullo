module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.HatEnergy
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The Bessel kernel and the jump kernel of the Bessel form on the line

For `0 < σ < 1` the function `(1 + λ) ^ σ` is a Bernstein function, and its Lévy–Khintchine
formula expresses the Bessel weight `(1 + τ²) ^ σ` as a mixture of the Gaussians `e^{-r τ²}`.
On the Fourier side these Gaussians become heat kernels, and the weight becomes a jump kernel.

* `heatKernel r x = √(π / r) e^{-x² / 4r}` is the angular Fourier transform of `e^{-r τ²}`
  (`integral_gaussian_mul_cexp`); `∫ q_r = 2π` and `∫ x² q_r = 4π r`.
* `inv_one_add_rpow_eq_integral`: `(1 + λ)^{-σ} = Γ(σ)⁻¹ ∫ r^{σ-1} e^{-r} e^{-λ r} dr`.
* `one_add_rpow_sub_one_eq` (Bernstein):
  `(1 + λ)^σ - 1 = σ/Γ(1-σ) ∫ (1 - e^{-λ r}) e^{-r} r^{-1-σ} dr`.
* `besselKernel σ x = ∫ (1 + τ²)^{-σ} cos (x τ) dτ`, its complex forms `besselKernel_fourier`,
  the subordination `besselKernel_eq_integral_heatKernel`, positivity, the bound by `k 0`,
  exponential decay, continuity and integrability.
* `jumpKernel σ x = σ / (2π Γ(1-σ)) ∫ e^{-r} r^{-1-σ} q_r(x) dr`: measurable, nonnegative, its
  `ℝ≥0∞` form off the diagonal, and `∫ x² J = 2σ`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set
open scoped ENNReal

namespace RiemannMasullo

/-! ## Definitions -/

/-- A1. `k_σ x = ∫ (1 + τ²)^{-σ} e^{ixτ} dτ`, real because the weight is even. -/
def besselKernel (σ x : ℝ) : ℝ :=
  ∫ τ : ℝ, ((1 + τ ^ 2) ^ σ)⁻¹ * Real.cos (x * τ)

/-- A1. The angular Fourier transform of `e^{-r τ²}`. -/
def heatKernel (r x : ℝ) : ℝ :=
  Real.sqrt (Real.pi / r) * Real.exp (-x ^ 2 / (4 * r))

/-- A1. The jump kernel of the Bessel form, a mixture of heat kernels. -/
def jumpKernel (σ x : ℝ) : ℝ :=
  σ / (2 * Real.pi * Real.Gamma (1 - σ)) *
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (-1 - σ) * heatKernel r x

/-! ## The heat kernel -/

/-- The heat kernel is nonnegative. -/
theorem heatKernel_nonneg (r x : ℝ) : 0 ≤ heatKernel r x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

/-- The heat kernel is positive for positive time. -/
theorem heatKernel_pos {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 < heatKernel r x :=
  mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hr)) (Real.exp_pos _)

/-- The value of the heat kernel at the origin. -/
theorem heatKernel_zero_right (r : ℝ) : heatKernel r 0 = Real.sqrt (Real.pi / r) := by
  simp [heatKernel]

/-- The heat kernel is maximal at the origin. -/
theorem heatKernel_le {r : ℝ} (hr : 0 < r) (x : ℝ) : heatKernel r x ≤ Real.sqrt (Real.pi / r) := by
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  have : 0 ≤ x ^ 2 / (4 * r) := by positivity
  rw [neg_div]
  linarith

/-- The heat kernel is even. -/
theorem heatKernel_neg (r x : ℝ) : heatKernel r (-x) = heatKernel r x := by
  simp only [heatKernel, neg_sq]

/-- The heat kernel of a difference is symmetric. -/
theorem heatKernel_sub_comm (r t u : ℝ) : heatKernel r (t - u) = heatKernel r (u - t) := by
  rw [← neg_sub, heatKernel_neg]

/-- The heat kernel is jointly measurable in time and space. -/
theorem measurable_heatKernel : Measurable fun p : ℝ × ℝ ↦ heatKernel p.1 p.2 := by
  unfold heatKernel
  fun_prop

/-- The heat kernel is continuous in space. -/
theorem continuous_heatKernel (r : ℝ) : Continuous (heatKernel r) := by
  unfold heatKernel
  fun_prop

private theorem heatKernel_eq_gaussian (r x : ℝ) :
    heatKernel r x = Real.sqrt (Real.pi / r) * Real.exp (-(1 / (4 * r)) * x ^ 2) := by
  unfold heatKernel
  congr 2
  ring

/-- The heat kernel is integrable in space. -/
theorem integrable_heatKernel {r : ℝ} (hr : 0 < r) : Integrable (heatKernel r) := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / (4 * r)) (by positivity)).const_mul
    (Real.sqrt (Real.pi / r))
  exact h.congr (ae_of_all _ fun x ↦ (heatKernel_eq_gaussian r x).symm)

/-- `∫ q_r = 2π`. -/
theorem integral_heatKernel {r : ℝ} (hr : 0 < r) : ∫ x, heatKernel r x = 2 * Real.pi := by
  simp_rw [heatKernel_eq_gaussian]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have : Real.pi / r * (Real.pi / (1 / (4 * r))) = (2 * Real.pi) ^ 2 := by
    field_simp
    ring
  rw [this, Real.sqrt_sq (by positivity)]

/-- `∫ x² q_r = 4π r`, with integrability. -/
theorem integrable_sq_mul_heatKernel {r : ℝ} (hr : 0 < r) :
    Integrable fun x : ℝ ↦ x ^ 2 * heatKernel r x := by
  have hb : (0 : ℝ) < 1 / (4 * r) := by positivity
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul
    (Real.sqrt (Real.pi / r))
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [heatKernel_eq_gaussian, Real.rpow_two]
  ring

/-- `∫ x² q_r = 4π r`. -/
theorem integral_sq_mul_heatKernel {r : ℝ} (hr : 0 < r) :
    ∫ x, x ^ 2 * heatKernel r x = 4 * Real.pi * r := by
  set b : ℝ := 1 / (4 * r) with hbdef
  have hb : 0 < b := by positivity
  -- `(x e^{-bx²})' = e^{-bx²} - 2b x² e^{-bx²}` integrates to zero
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x ↦ x * Real.exp (-b * x ^ 2))
      (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 := ((hasDerivAt_pow 2 x).const_mul (-b)).exp
    have h2 := (hasDerivAt_id' x).fun_mul h1
    convert h2 using 1
    push_cast
    ring
  have hi0 := integrable_exp_neg_mul_sq hb
  have hi2 : Integrable fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2) := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hi0.sub (hi2.const_mul (2 * b))) (integrable_mul_exp_neg_mul_sq hb)
  rw [integral_sub hi0 (hi2.const_mul _), integral_const_mul, integral_gaussian] at hzero
  have hmom : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have hfun : (fun x : ℝ ↦ x ^ 2 * heatKernel r x) =
      fun x ↦ Real.sqrt (Real.pi / r) * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
    funext x
    rw [heatKernel_eq_gaussian]
    ring
  rw [hfun, integral_const_mul, hmom, mul_div_assoc', ← Real.sqrt_mul (by positivity)]
  have : Real.pi / r * (Real.pi / b) = (2 * Real.pi) ^ 2 := by
    rw [hbdef]
    field_simp
    ring
  rw [this, Real.sqrt_sq (by positivity), hbdef]
  field_simp

/-! ## The Gaussian transform -/

private theorem integrable_gaussian_mul_cexp {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Integrable fun τ : ℝ ↦ (Real.exp (-r * τ ^ 2) : ℂ) * Complex.exp (↑(x * τ) * Complex.I) := by
  refine (integrable_exp_neg_mul_sq hr).ofReal.mul_bdd (c := 1) (by fun_prop)
    (ae_of_all _ fun τ ↦ ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

/-- A1. The angular Fourier transform of the Gaussian `e^{-r τ²}` is the heat kernel. -/
theorem integral_gaussian_mul_cexp {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ τ : ℝ, (Real.exp (-r * τ ^ 2) : ℂ) * Complex.exp (↑(x * τ) * Complex.I) =
      (heatKernel r x : ℂ) := by
  have h := fourierIntegral_gaussian (b := (r : ℂ)) (by simpa using hr) (x : ℂ)
  have hl : ∀ τ : ℝ, (Real.exp (-r * τ ^ 2) : ℂ) * Complex.exp (↑(x * τ) * Complex.I) =
      Complex.exp (Complex.I * x * τ) * Complex.exp (-(r : ℂ) * τ ^ 2) := by
    intro τ
    rw [mul_comm, Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [hl, h]
  unfold heatKernel
  rw [Complex.ofReal_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The angular Fourier transform of the Gaussian with the opposite sign. -/
theorem integral_gaussian_mul_cexp_neg {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ τ : ℝ, (Real.exp (-r * τ ^ 2) : ℂ) * Complex.exp (↑(-(x * τ)) * Complex.I) =
      (heatKernel r x : ℂ) := by
  simp_rw [← neg_mul]
  rw [integral_gaussian_mul_cexp hr, heatKernel_neg]

/-- The cosine transform of the Gaussian `e^{-r τ²}` is the heat kernel. -/
theorem integral_gaussian_mul_cos {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ τ : ℝ, Real.exp (-r * τ ^ 2) * Real.cos (x * τ) = heatKernel r x := by
  have h := congrArg Complex.re (integral_gaussian_mul_cexp hr x)
  have h2 := integral_re (integrable_gaussian_mul_cexp hr x)
  simp only [RCLike.re_to_complex] at h2
  rw [← h2] at h
  simpa only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using h

/-! ## Gamma integrals -/

/-- `r ^ s e^{-b r}` is integrable on `(0, ∞)` for `s > -1` and `b > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_mul {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ r ^ s * Real.exp (-(b * r))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs one_pos hb
  simpa only [Real.rpow_one, neg_mul] using this

/-- `r ^ a √(π / r) = √π r ^ (a - 1/2)` for `r > 0`. -/
theorem rpow_mul_sqrt_pi_div {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r ^ a * Real.sqrt (Real.pi / r) = Real.sqrt Real.pi * r ^ (a - 1 / 2) := by
  rw [Real.sqrt_div' _ hr.le, Real.sqrt_eq_rpow r, Real.rpow_sub hr]
  ring

/-- The subordination formula `(1 + λ)^{-σ} = Γ(σ)⁻¹ ∫₀^∞ r^{σ-1} e^{-r} e^{-λ r} dr`. -/
theorem inv_one_add_rpow_eq_integral {σ : ℝ} (hσ : 0 < σ) {l : ℝ} (hl : 0 ≤ l) :
    ((1 + l) ^ σ)⁻¹ = (Real.Gamma σ)⁻¹ *
      ∫ r in Ioi (0 : ℝ), r ^ (σ - 1) * Real.exp (-r) * Real.exp (-(l * r)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hσ (by linarith : (0 : ℝ) < 1 + l)
  have hfun : ∀ r : ℝ, r ^ (σ - 1) * Real.exp (-r) * Real.exp (-(l * r)) =
      r ^ (σ - 1) * Real.exp (-((1 + l) * r)) := by
    intro r
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  simp_rw [hfun]
  rw [h, one_div, Real.inv_rpow (by linarith)]
  have := (Real.Gamma_pos_of_pos hσ).ne'
  field_simp

/-! ## The Bernstein formula -/

private theorem bernstein_inner {σ r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) :
    ∫ u in Ioc 1 (1 + l), r ^ (-σ) * Real.exp (-(u * r)) =
      (1 - Real.exp (-(l * r))) * Real.exp (-r) * r ^ (-1 - σ) := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ u ∈ uIcc 1 (1 + l), HasDerivAt (fun u ↦ -(r ^ (-σ) / r) * Real.exp (-(u * r)))
      (r ^ (-σ) * Real.exp (-(u * r))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u * r)) (-r) u := by
      convert ((hasDerivAt_id' u).mul_const r).fun_neg using 1
      ring
    have := h1.exp.const_mul (-(r ^ (-σ) / r))
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ r ^ (-σ) * Real.exp (-(u * r))).intervalIntegrable _ _)]
  rw [show (-1 - σ) = -σ - 1 by ring, Real.rpow_sub_one hr.ne']
  have : Real.exp (-((1 + l) * r)) = Real.exp (-r) * Real.exp (-(l * r)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [this, one_mul]
  ring

/-- The Bernstein formula in `ℝ≥0∞`:
`∫₀^∞ (1 - e^{-λ r}) e^{-r} r^{-1-σ} dr = Γ(1-σ)/σ · ((1 + λ)^σ - 1)` for `0 < σ < 1`. -/
theorem lintegral_bernstein {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-(l * r))) * Real.exp (-r) * r ^ (-1 - σ)) =
      ENNReal.ofReal (Real.Gamma (1 - σ) / σ * ((1 + l) ^ σ - 1)) := by
  have hstep1 : EqOn (fun r : ℝ ↦
      ENNReal.ofReal ((1 - Real.exp (-(l * r))) * Real.exp (-r) * r ^ (-1 - σ)))
      (fun r ↦ ∫⁻ u in Ioc 1 (1 + l), ENNReal.ofReal (r ^ (-σ) * Real.exp (-(u * r)))) (Ioi 0) := by
    intro r hr
    simp only
    rw [← bernstein_inner hr hl, ofReal_integral_eq_lintegral_ofReal]
    · exact (by fun_prop : Continuous fun u : ℝ ↦ r ^ (-σ) * Real.exp (-(u * r))).integrableOn_Ioc
    · exact ae_of_all _ fun u ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep1]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  have hstep3 : EqOn (fun u : ℝ ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-σ) * Real.exp (-(u * r))))
      (fun u ↦ ENNReal.ofReal (Real.Gamma (1 - σ) * u ^ (σ - 1))) (Ioc 1 (1 + l)) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - σ) (by linarith) hu0
    rw [show (1 - σ - 1) = -σ by ring] at hval
    have hΓ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - σ)
    simp only
    rw [← ofReal_integral_eq_lintegral_ofReal, hval]
    · congr 1
      rw [one_div, Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le]
      ring_nf
    · exact Integrable.of_integral_ne_zero (by rw [hval]; positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  rw [setLIntegral_congr_fun measurableSet_Ioc hstep3]
  have hint : IntegrableOn (fun u : ℝ ↦ Real.Gamma (1 - σ) * u ^ (σ - 1)) (Ioc 1 (1 + l)) := by
    refine Integrable.const_mul ?_ _
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
      integral_rpow (Or.inl (by linarith))]
    rw [show σ - 1 + 1 = σ by ring, Real.one_rpow]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hΓ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - σ)
    positivity

/-- A1. `(1+λ)^σ - 1` as a Lévy–Khintchine integral, `0 < σ < 1`. -/
theorem one_add_rpow_sub_one_eq {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {l : ℝ} (hl : 0 ≤ l) :
    (1 + l) ^ σ - 1 = σ / Real.Gamma (1 - σ) *
      ∫ r in Ioi (0 : ℝ), (1 - Real.exp (-(l * r))) * Real.exp (-r) * r ^ (-1 - σ) := by
  have hΓ : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos (by linarith)
  have hle : 1 ≤ (1 + l) ^ σ := Real.one_le_rpow (by linarith) h0.le
  have hnn : 0 ≤ Real.Gamma (1 - σ) / σ * ((1 + l) ^ σ - 1) :=
    mul_nonneg (div_nonneg hΓ.le h0.le) (by linarith)
  rw [integral_eq_lintegral_of_nonneg_ae, lintegral_bernstein h0 h1 hl, ENNReal.toReal_ofReal hnn]
  · field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have : Real.exp (-(l * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [le_of_lt hr])
    exact mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
      (Real.rpow_nonneg (le_of_lt hr) _)
  · exact (Measurable.aestronglyMeasurable (by fun_prop))

/-! ## The Bessel kernel -/

/-- `(1 + τ²)^{-σ}` is integrable for `σ > 1/2`. -/
theorem integrable_inv_one_add_sq_rpow {σ : ℝ} (hσ : 1 / 2 < σ) :
    Integrable fun τ : ℝ ↦ ((1 + τ ^ 2) ^ σ)⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * σ)
    (by simp; linarith)
  refine h.congr (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, show -(2 * σ) / 2 = -σ by ring, Real.rpow_neg (by positivity)]

/-- The Bessel kernel is even. -/
theorem besselKernel_neg (σ x : ℝ) : besselKernel σ (-x) = besselKernel σ x := by
  simp only [besselKernel, neg_mul, Real.cos_neg]

private theorem integrable_bessel_mul_cexp {σ : ℝ} (hσ : 1 / 2 < σ) (x : ℝ) :
    Integrable fun τ : ℝ ↦
      ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(x * τ) * Complex.I) :=
  (integrable_inv_one_add_sq_rpow hσ).ofReal.mul_bdd (c := 1) (by fun_prop)
    (ae_of_all _ fun τ ↦ by rw [Complex.norm_exp_ofReal_mul_I])

/-- A1. The complex form of the Bessel kernel: `∫ (1 + τ²)^{-σ} e^{ixτ} dτ = k_σ x`. -/
theorem besselKernel_fourier {σ : ℝ} (hσ : 1 / 2 < σ) (x : ℝ) :
    ∫ τ : ℝ, ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(x * τ) * Complex.I) =
      (besselKernel σ x : ℂ) := by
  have hint := integrable_bessel_mul_cexp hσ x
  have hre := integral_re hint
  have him := integral_im hint
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  apply Complex.ext
  · rw [← hre, Complex.ofReal_re]
    rfl
  · rw [← him, Complex.ofReal_im]
    have h := integral_neg_eq_self (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ σ)⁻¹ * Real.sin (x * τ)) volume
    simp only [neg_sq, mul_neg, Real.sin_neg, integral_neg] at h
    linarith

/-- A1. The complex form of the Bessel kernel with the opposite sign. -/
theorem besselKernel_fourier_neg {σ : ℝ} (hσ : 1 / 2 < σ) (x : ℝ) :
    ∫ τ : ℝ, ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(-(x * τ)) * Complex.I) =
      (besselKernel σ x : ℂ) := by
  have h := besselKernel_fourier hσ (-x)
  rw [besselKernel_neg] at h
  simpa only [neg_mul] using h

/-- The heat kernel is measurable in time. -/
theorem measurable_heatKernel_left (x : ℝ) : Measurable fun r : ℝ ↦ heatKernel r x :=
  measurable_heatKernel.comp (measurable_id.prodMk measurable_const)

private theorem integrableOn_rpow_mul_exp_mul_sqrt {σ : ℝ} (hσ : 1 / 2 < σ) {b : ℝ}
    (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ r ^ (σ - 1) * Real.exp (-(b * r)) * Real.sqrt (Real.pi / r))
      (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul (s := σ - 1 - 1 / 2) (by linarith) hb).const_mul
    (Real.sqrt Real.pi)
  refine IntegrableOn.congr_fun h (fun r hr ↦ ?_) measurableSet_Ioi
  rw [mul_right_comm, rpow_mul_sqrt_pi_div hr]
  ring

/-- The subordination integrand of the Bessel kernel is integrable for `σ > 1/2`. -/
theorem integrableOn_besselKernel_integrand {σ : ℝ} (hσ : 1 / 2 < σ) (x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (σ - 1) * Real.exp (-r) * heatKernel r x) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_mul_sqrt hσ one_pos
  refine h.mono' (Measurable.aestronglyMeasurable ?_) ?_
  · exact (by fun_prop : Measurable fun r : ℝ ↦ r ^ (σ - 1) * Real.exp (-r)).mul
      (measurable_heatKernel_left x)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_nonneg _ _)), one_mul]
  exact mul_le_mul_of_nonneg_left (heatKernel_le hr' x) (by positivity)

/-- A1. Subordination: `k_σ x = Γ(σ)⁻¹ ∫₀^∞ r^{σ-1} e^{-r} q_r(x) dr`. -/
theorem besselKernel_eq_integral_heatKernel {σ : ℝ} (hσ : 1 / 2 < σ) (x : ℝ) :
    besselKernel σ x = (Real.Gamma σ)⁻¹ *
      ∫ r in Ioi (0 : ℝ), r ^ (σ - 1) * Real.exp (-r) * heatKernel r x := by
  have hσ0 : 0 < σ := by linarith
  set G : ℝ → ℝ → ℝ := fun r τ ↦
    r ^ (σ - 1) * Real.exp (-r) * (Real.exp (-r * τ ^ 2) * Real.cos (x * τ)) with hG
  have h1 : ∀ τ : ℝ, ((1 + τ ^ 2) ^ σ)⁻¹ * Real.cos (x * τ) =
      (Real.Gamma σ)⁻¹ * ∫ r in Ioi (0 : ℝ), G r τ := by
    intro τ
    rw [inv_one_add_rpow_eq_integral hσ0 (sq_nonneg τ), mul_assoc, ← integral_mul_const]
    congr 2
    funext r
    simp only [hG]
    rw [show -(τ ^ 2 * r) = -r * τ ^ 2 by ring]
    ring
  have hGint : ∀ r ∈ Ioi (0 : ℝ), Integrable (G r) := by
    intro r hr
    refine ((integrable_exp_neg_mul_sq hr).mul_bdd (c := 1) (by fun_prop)
      (ae_of_all _ fun τ ↦ ?_)).const_mul _
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hmeas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 ^ (σ - 1) * Real.exp (-p.1) *
      (Real.exp (-p.1 * p.2 ^ 2) * Real.cos (x * p.2))).aestronglyMeasurable
  have hint : Integrable (Function.uncurry G) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hGint r hr
    · refine (integrableOn_rpow_mul_exp_mul_sqrt hσ one_pos).mono'
        hmeas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr' : 0 < r := hr
      rw [Real.norm_of_nonneg (integral_nonneg fun τ ↦ norm_nonneg _)]
      calc ∫ τ, ‖Function.uncurry G (r, τ)‖
          ≤ ∫ τ : ℝ, r ^ (σ - 1) * Real.exp (-r) * Real.exp (-r * τ ^ 2) := by
            refine integral_mono (hGint r hr).norm
              ((integrable_exp_neg_mul_sq hr').const_mul _) (fun τ ↦ ?_)
            simp only [Function.uncurry_apply_pair, hG, norm_mul, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg hr'.le _), abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
              (by positivity)
        _ = r ^ (σ - 1) * Real.exp (-(1 * r)) * Real.sqrt (Real.pi / r) := by
            rw [integral_const_mul, integral_gaussian, one_mul]
  unfold besselKernel
  simp_rw [h1]
  rw [integral_const_mul, ← integral_integral_swap hint]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ ?_)
  simp only [hG]
  rw [integral_const_mul, integral_gaussian_mul_cos hr]

/-- A1. The Bessel kernel is positive. -/
theorem besselKernel_pos {σ : ℝ} (hσ : 1 / 2 < σ) (x : ℝ) : 0 < besselKernel σ x := by
  rw [besselKernel_eq_integral_heatKernel hσ x]
  refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))) ?_
  have hint := integrableOn_besselKernel_integrand hσ x
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < r ^ (σ - 1) * Real.exp (-r) * heatKernel r x :=
    fun r hr ↦ mul_pos (mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)) (heatKernel_pos hr x)
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hint]
  · have hsub : Ioi (0 : ℝ) ⊆
        Function.support (fun r ↦ r ^ (σ - 1) * Real.exp (-r) * heatKernel r x) ∩ Ioi 0 :=
      fun r hr ↦ ⟨Function.mem_support.mpr (hpos r hr).ne', hr⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hpos r hr).le

/-- A1. The Bessel kernel is maximal at the origin. -/
theorem besselKernel_le_besselKernel_zero {σ : ℝ} (hσ : 1 / 2 < σ) (x : ℝ) :
    besselKernel σ x ≤ besselKernel σ 0 := by
  rw [besselKernel_eq_integral_heatKernel hσ x, besselKernel_eq_integral_heatKernel hσ 0]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  refine setIntegral_mono_on (integrableOn_besselKernel_integrand hσ x)
    (integrableOn_besselKernel_integrand hσ 0) measurableSet_Ioi (fun r hr ↦ ?_)
  have hr' : 0 < r := hr
  rw [heatKernel_zero_right]
  exact mul_le_mul_of_nonneg_left (heatKernel_le hr' x) (by positivity)

private theorem exp_neg_add_le {r x : ℝ} (hr : 0 < r) :
    Real.exp (-r) * Real.exp (-x ^ 2 / (4 * r)) ≤
      Real.exp (-(1 / 2 * r)) * Real.exp (-|x| / 2) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h : |x| / 2 - r / 2 ≤ x ^ 2 / (4 * r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs x, sq_nonneg (|x| - r), sq_nonneg r]
  have : -x ^ 2 / (4 * r) = -(x ^ 2 / (4 * r)) := neg_div _ _
  linarith

/-- A1. Exponential decay of the Bessel kernel: `k_σ x ≤ C e^{-|x|/2}`. -/
theorem exists_besselKernel_le_exp {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C, 0 < C ∧ ∀ x, besselKernel σ x ≤ C * Real.exp (-|x| / 2) := by
  set C := (Real.Gamma σ)⁻¹ * ∫ r in Ioi (0 : ℝ),
    r ^ (σ - 1) * Real.exp (-(1 / 2 * r)) * Real.sqrt (Real.pi / r) with hCdef
  have hC : ∀ x, besselKernel σ x ≤ C * Real.exp (-|x| / 2) := by
    intro x
    rw [besselKernel_eq_integral_heatKernel hσ x, hCdef, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
    rw [← integral_mul_const]
    refine setIntegral_mono_on (integrableOn_besselKernel_integrand hσ x)
      ((integrableOn_rpow_mul_exp_mul_sqrt hσ (by norm_num)).mul_const _) measurableSet_Ioi
      (fun r hr ↦ ?_)
    have hr' : 0 < r := hr
    unfold heatKernel
    calc r ^ (σ - 1) * Real.exp (-r) * (Real.sqrt (Real.pi / r) * Real.exp (-x ^ 2 / (4 * r)))
        = r ^ (σ - 1) * Real.sqrt (Real.pi / r) *
            (Real.exp (-r) * Real.exp (-x ^ 2 / (4 * r))) := by ring
      _ ≤ r ^ (σ - 1) * Real.sqrt (Real.pi / r) *
            (Real.exp (-(1 / 2 * r)) * Real.exp (-|x| / 2)) :=
          mul_le_mul_of_nonneg_left (exp_neg_add_le hr') (by positivity)
      _ = _ := by ring
  refine ⟨C, ?_, hC⟩
  have := (besselKernel_pos hσ 0).trans_le (hC 0)
  simpa using this

/-- A1. The Bessel kernel is continuous. -/
theorem continuous_besselKernel {σ : ℝ} (hσ : 1 / 2 < σ) : Continuous (besselKernel σ) := by
  unfold besselKernel
  refine continuous_of_dominated (bound := fun τ ↦ ((1 + τ ^ 2) ^ σ)⁻¹)
    (fun x ↦ (by fun_prop : Measurable fun τ : ℝ ↦
      ((1 + τ ^ 2) ^ σ)⁻¹ * Real.cos (x * τ)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun τ ↦ ?_) (integrable_inv_one_add_sq_rpow hσ)
    (ae_of_all _ fun τ ↦ by fun_prop)
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- `e^{-|x|/2} ≤ 8 (1 + x²)⁻¹`. -/
theorem exp_neg_abs_div_two_le (x : ℝ) : Real.exp (-|x| / 2) ≤ 8 * (1 + x ^ 2)⁻¹ := by
  have h1 : (1 + x ^ 2) / 8 ≤ Real.exp (|x| / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ |x| / 2)
    nlinarith [sq_abs x, abs_nonneg x]
  have hexp : Real.exp (-|x| / 2) * ((1 + x ^ 2) / 8) ≤ 1 := by
    calc Real.exp (-|x| / 2) * ((1 + x ^ 2) / 8)
        ≤ Real.exp (-|x| / 2) * Real.exp (|x| / 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- A1. The Bessel kernel is integrable. -/
theorem integrable_besselKernel {σ : ℝ} (hσ : 1 / 2 < σ) : Integrable (besselKernel σ) := by
  obtain ⟨C, hC0, hC⟩ := exists_besselKernel_le_exp hσ
  refine (integrable_inv_one_add_sq.const_mul (8 * C)).mono'
    (continuous_besselKernel hσ).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (besselKernel_pos hσ x).le]
  calc besselKernel σ x ≤ C * Real.exp (-|x| / 2) := hC x
    _ ≤ C * (8 * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (exp_neg_abs_div_two_le x) hC0.le
    _ = 8 * C * (1 + x ^ 2)⁻¹ := by ring

/-! ## The jump kernel -/

/-- A1. The jump kernel is nonnegative. -/
theorem jumpKernel_nonneg {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) (x : ℝ) : 0 ≤ jumpKernel σ x := by
  unfold jumpKernel
  have hΓ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - σ)
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_)
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _))
    (heatKernel_nonneg _ _)

private theorem measurable_jumpKernel_integrand (σ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ Real.exp (-p.2) * p.2 ^ (-1 - σ) * heatKernel p.2 p.1 :=
  (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-p.2) * p.2 ^ (-1 - σ)).mul
    (measurable_heatKernel.comp measurable_swap)

/-- A1. The jump kernel is measurable. -/
theorem measurable_jumpKernel (σ : ℝ) : Measurable (jumpKernel σ) := by
  unfold jumpKernel
  exact ((measurable_jumpKernel_integrand σ).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable.const_mul _

/-- Off the origin the mixture defining the jump kernel converges, for `σ < 3/2`. -/
theorem integrableOn_jumpKernel_integrand {σ : ℝ} (h1 : σ < 3 / 2) {x : ℝ} (hx : x ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * r ^ (-1 - σ) * heatKernel r x) (Ioi 0) := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hx4 : 0 < x ^ 4 := by positivity
  have h := (integrableOn_rpow_mul_exp_neg_mul (s := 1 / 2 - σ) (by linarith) one_pos).const_mul
    (32 * Real.sqrt Real.pi / x ^ 4)
  refine h.mono' ((by fun_prop : Measurable fun r : ℝ ↦ Real.exp (-r) * r ^ (-1 - σ)).mul
    (measurable_heatKernel_left x)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_nonneg _ _))]
  have hy : 0 < x ^ 2 / (4 * r) := by positivity
  have h2 : (x ^ 2 / (4 * r)) ^ 2 / 2 ≤ Real.exp (x ^ 2 / (4 * r)) := by
    simpa using Real.pow_div_factorial_le_exp _ hy.le 2
  have h4 : Real.exp (-x ^ 2 / (4 * r)) * ((x ^ 2 / (4 * r)) ^ 2 / 2) ≤ 1 := by
    calc Real.exp (-x ^ 2 / (4 * r)) * ((x ^ 2 / (4 * r)) ^ 2 / 2)
        ≤ Real.exp (-x ^ 2 / (4 * r)) * Real.exp (x ^ 2 / (4 * r)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_div]; simp
  have hexp : Real.exp (-x ^ 2 / (4 * r)) ≤ 32 * r ^ 2 / x ^ 4 := by
    rw [le_div_iff₀ hx4]
    calc Real.exp (-x ^ 2 / (4 * r)) * x ^ 4
        = (Real.exp (-x ^ 2 / (4 * r)) * ((x ^ 2 / (4 * r)) ^ 2 / 2)) * (32 * r ^ 2) := by
          field_simp
          ring
      _ ≤ 1 * (32 * r ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 32 * r ^ 2 := one_mul _
  have hpow : r ^ (-1 - σ - 1 / 2) * r ^ 2 = r ^ (1 / 2 - σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr']
    norm_num
    ring_nf
  calc Real.exp (-r) * r ^ (-1 - σ) * heatKernel r x
      = Real.exp (-r) * Real.sqrt Real.pi * r ^ (-1 - σ - 1 / 2) *
          Real.exp (-x ^ 2 / (4 * r)) := by
        unfold heatKernel
        rw [show Real.exp (-r) * r ^ (-1 - σ) * (Real.sqrt (Real.pi / r) *
          Real.exp (-x ^ 2 / (4 * r))) = Real.exp (-r) * (r ^ (-1 - σ) *
          Real.sqrt (Real.pi / r)) * Real.exp (-x ^ 2 / (4 * r)) by ring,
          rpow_mul_sqrt_pi_div hr']
        ring
    _ ≤ Real.exp (-r) * Real.sqrt Real.pi * r ^ (-1 - σ - 1 / 2) * (32 * r ^ 2 / x ^ 4) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 32 * Real.sqrt Real.pi / x ^ 4 * ((r ^ (-1 - σ - 1 / 2) * r ^ 2) *
          Real.exp (-(1 * r))) := by
        rw [one_mul]
        ring
    _ = 32 * Real.sqrt Real.pi / x ^ 4 * (r ^ (1 / 2 - σ) * Real.exp (-(1 * r))) := by
        rw [hpow]

/-- A1. Off the origin, the jump kernel in `ℝ≥0∞` is the `∫⁻` of the heat-kernel mixture. -/
theorem ofReal_jumpKernel_eq {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {x : ℝ} (hx : x ≠ 0) :
    ENNReal.ofReal (jumpKernel σ x) = ENNReal.ofReal (σ / (2 * Real.pi * Real.Gamma (1 - σ))) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ) * heatKernel r x) := by
  have hΓ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - σ)
  unfold jumpKernel
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
    (integrableOn_jumpKernel_integrand (by linarith) hx)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _))
    (heatKernel_nonneg _ _)

/-- A1. The second moment of the jump kernel: `∫ x² J = 2σ`, in `ℝ≥0∞`. -/
theorem lintegral_sq_mul_jumpKernel {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (jumpKernel σ x) = ENNReal.ofReal (2 * σ) := by
  have hΓ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - σ)
  set c := σ / (2 * Real.pi * Real.Gamma (1 - σ)) with hc
  set f : ℝ → ℝ → ℝ≥0∞ := fun x r ↦
    ENNReal.ofReal (Real.exp (-r) * r ^ (-1 - σ) * (x ^ 2 * heatKernel r x)) with hf
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (jumpKernel σ x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal c * ∫⁻ r in Ioi (0 : ℝ), f x r := by
    filter_upwards [Measure.ae_ne volume 0] with x hx
    rw [ofReal_jumpKernel_eq h0 h1 hx, ← mul_assoc, mul_comm (ENNReal.ofReal (x ^ 2)), mul_assoc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun r ↦ ?_
    rw [hf, ← ENNReal.ofReal_mul (sq_nonneg _)]
    ring_nf
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hfm : Measurable (Function.uncurry f) := by
    have hq : Measurable fun p : ℝ × ℝ ↦ heatKernel p.2 p.1 :=
      measurable_heatKernel.comp measurable_swap
    exact ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-p.2) * p.2 ^ (-1 - σ)).mul
      ((measurable_fst.pow_const 2).mul hq)).ennreal_ofReal
  rw [lintegral_lintegral_swap hfm.aemeasurable]
  have hinner : EqOn (fun r ↦ ∫⁻ x, f x r)
      (fun r ↦ ENNReal.ofReal (4 * Real.pi * (r ^ (1 - σ - 1) * Real.exp (-(1 * r))))) (Ioi 0) := by
    intro r hr
    have hr' : 0 < r := hr
    simp only [hf]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_sq_mul_heatKernel hr').const_mul _)
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (heatKernel_nonneg _ _))),
      integral_const_mul, integral_sq_mul_heatKernel hr']
    congr 1
    rw [show 1 - σ - 1 = (-1 - σ) + 1 by ring, Real.rpow_add_one hr'.ne', one_mul]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hΓint : IntegrableOn (fun r : ℝ ↦ r ^ (1 - σ - 1) * Real.exp (-(1 * r))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul (by linarith) one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal (hΓint.const_mul _), integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) one_pos, ← ENNReal.ofReal_mul
    (by positivity)]
  · congr 1
    rw [div_one, Real.one_rpow, one_mul, hc]
    field_simp
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    positivity

/-- A1. `x² J` is integrable. -/
theorem integrable_sq_mul_jumpKernel {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Integrable fun x : ℝ ↦ x ^ 2 * jumpKernel σ x := by
  refine ⟨((measurable_id.pow_const 2).mul (measurable_jumpKernel σ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
    mul_nonneg (sq_nonneg x) (jumpKernel_nonneg h0.le h1 x))]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_sq_mul_jumpKernel h0 h1]
  exact ENNReal.ofReal_lt_top

/-- A1. `∫ x² J = 2σ`. -/
theorem integral_sq_mul_jumpKernel {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    ∫ x : ℝ, x ^ 2 * jumpKernel σ x = 2 * σ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦
    mul_nonneg (sq_nonneg x) (jumpKernel_nonneg h0.le h1 x))
    (integrable_sq_mul_jumpKernel h0 h1).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_sq_mul_jumpKernel h0 h1, ENNReal.toReal_ofReal (by linarith)]

end RiemannMasullo
