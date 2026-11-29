module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselEnergyAlgebra

/-!
# Minimum-energy interpolation for the Bessel energy (chunk A4)

Fix `1/2 < σ < 1`, a finite node set `T`, a node `γ ∈ T` and coefficients `c` that solve the Gram
system `Σ_{t ∈ T} c_t k_σ(u - t) = δ_{uγ}` on `T`. The interpolant is
`x̂ = besselInterp σ T c = Σ_t c_t k_σ(· - t)`; its angular inverse transform is the Riesz profile
`Σ_t c_t e^{-itτ} (1 + τ²)^{-σ}` (`angularInvFourier_besselInterp`).

* `besselEnergy_besselInterp_add` (Pythagoras): for `D` continuous, integrable, of finite energy
  and vanishing on `T`, `𝓔(x̂ + D) = 𝓔 x̂ + 𝓔 D`. It follows from the key identity, because the
  cross term is `Re Σ_t c_t conj (D t) = 0`. Equivalently `besselForm σ x̂ D = 0`
  (`besselForm_besselInterp_eq_zero`).
* Minimality and uniqueness: `besselEnergy_besselInterp_le` and `eq_besselInterp_of_le`.
* `besselInterp_eq_norm`: `x̂` is real and nonnegative, since `|x̂|` is feasible and
  `𝓔 |x̂| ≤ 𝓔 x̂`.
* `norm_besselInterp_le`: `x̂ ≤ k̃_γ = k_σ(· - γ) / k_σ 0`, by the lattice inequality applied to
  `min (x̂, k̃_γ)` (feasible for `T`) and `max (x̂, k̃_γ)` (feasible for `{γ}`).
* `besselEnergy_mul_besselInterp_le` (step 3): for `h` bounded and Lipschitz with `h γ = 0`,
  `𝓔(h x̂) ≤ ½ ∫∫ k̃_γ(t) k̃_γ(u) |h t - h u|² J(t - u)`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter
open scoped ENNReal

namespace RiemannMasullo

variable {σ : ℝ}

/-! ## The angular inverse transform -/

/-- The angular inverse Fourier transform `U_G τ = (2π)⁻¹ ∫ G ξ e^{-iξτ} dξ`. -/
noncomputable def angularInvFourier (G : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)

private theorem two_pi_ne_zero : (2 * Real.pi : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'

/-- The angular inverse transform of a measurable function is measurable. -/
theorem measurable_angularInvFourier {G : ℝ → ℂ} (hG : Measurable G) :
    Measurable (angularInvFourier G) := by
  have h : StronglyMeasurable (Function.uncurry fun τ ξ : ℝ ↦
      G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)) := by
    refine Measurable.stronglyMeasurable ?_
    unfold Function.uncurry
    fun_prop
  exact (h.integral_prod_right (ν := volume)).measurable.const_mul _

/-- The key identity in terms of `angularInvFourier`. -/
theorem lintegral_weight_angularInvFourier (h0 : 1 / 2 < σ) (h1 : σ < 1) {G : ℝ → ℂ}
    (hG₁ : Integrable G) (hG₂ : MemLp G 2) :
    ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖angularInvFourier G τ‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * besselEnergy σ G :=
  lintegral_weight_eq_besselEnergy (by linarith) h1 hG₁ hG₂

private theorem le_mul_sq_add_inv {a w : ℝ} (hw : 0 < w) : a ≤ w * a ^ 2 + w⁻¹ := by
  have h2 : w * a ≤ w * (w * a ^ 2 + w⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hw.ne']
    nlinarith [sq_nonneg (w * a - 1 / 2)]
  exact le_of_mul_le_mul_left h2 hw

/-- A function that is square-integrable against `(1 + τ²)^σ`, `σ > 1/2`, is integrable. -/
theorem integrable_of_lintegral_weight_lt_top (h0 : 1 / 2 < σ) {U : ℝ → ℂ} (hU : Measurable U)
    (hw : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖U τ‖ₑ ^ 2 < ∞) : Integrable U := by
  refine ⟨hU.aestronglyMeasurable, ?_⟩
  have hpt (τ : ℝ) : ‖U τ‖ₑ ≤ ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖U τ‖ₑ ^ 2 +
      ENNReal.ofReal ((1 + τ ^ 2) ^ σ)⁻¹ := by
    have hwpos : 0 < (1 + τ ^ 2) ^ σ := Real.rpow_pos_of_pos (by positivity) _
    rw [enorm_sq_eq_ofReal, ← ofReal_norm, ← ENNReal.ofReal_mul hwpos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_mul_sq_add_inv hwpos)
  show ∫⁻ τ, ‖U τ‖ₑ < ∞
  calc ∫⁻ τ, ‖U τ‖ₑ ≤ ∫⁻ τ, (ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖U τ‖ₑ ^ 2 +
        ENNReal.ofReal ((1 + τ ^ 2) ^ σ)⁻¹) := lintegral_mono hpt
    _ = (∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖U τ‖ₑ ^ 2) +
        ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ)⁻¹ := lintegral_add_left (by fun_prop) _
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hw, (integrable_inv_one_add_sq_rpow h0).lintegral_lt_top⟩

/-- Fourier inversion, the direction "transform of the inverse transform", in the angular
convention: `∫ U_D τ e^{itτ} dτ = D t`. -/
theorem integral_angularInvFourier_mul_cexp {D : ℝ → ℂ} (hDi : Integrable D)
    (hDc : Continuous D) (hU : Integrable (angularInvFourier D)) (t : ℝ) :
    ∫ τ, angularInvFourier D τ * Complex.exp (↑(t * τ) * Complex.I) = D t := by
  set g : ℝ → ℂ := fun ξ ↦ D (-ξ) with hg
  have hĝ (τ : ℝ) : ∫ ξ, g ξ * Complex.exp (↑(τ * ξ) * Complex.I) =
      2 * Real.pi * angularInvFourier D τ := by
    rw [angularInvFourier, ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero, one_mul,
      ← integral_neg_eq_self (fun ξ ↦ D ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [hg, neg_mul, neg_neg, mul_comm τ ξ]
  have hgi : Integrable fun τ ↦ ∫ ξ, g ξ * Complex.exp (↑(τ * ξ) * Complex.I) := by
    simp_rw [hĝ]
    exact hU.const_mul _
  have h := fourierInv_angular (g := g) hDi.comp_neg (hDc.comp continuous_neg) hgi (-t)
  simp_rw [hĝ] at h
  simp only [hg, neg_neg, mul_neg] at h
  have h' : ∫ τ, (2 * Real.pi : ℂ) * (angularInvFourier D τ *
      Complex.exp (↑(t * τ) * Complex.I)) = 2 * Real.pi * D t := by
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    simp only [mul_comm t τ]
    ring
  rw [integral_const_mul] at h'
  exact mul_left_cancel₀ two_pi_ne_zero h'

/-! ## Admissible functions -/

/-- A measurable function of finite energy is square-integrable. -/
theorem memLp_two_of_besselEnergy_lt_top {D : ℝ → ℂ} (hD : Measurable D)
    (hE : besselEnergy σ D < ∞) : MemLp D 2 :=
  (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mpr
    (integrable_norm_sq_of_lintegral_lt_top hD.aestronglyMeasurable
      ((besselEnergy_lt_top_iff σ hD).mp hE).1)

/-- An integrable bounded function is square-integrable. -/
theorem memLp_two_of_integrable_of_bound {f : ℝ → ℂ} (hf : Integrable f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf.1]
  refine (hf.norm.const_mul C).mono' (hf.1.norm.pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- For an admissible `D`, the weighted norm of `U_D` is finite. -/
theorem lintegral_weight_angularInvFourier_lt_top (h0 : 1 / 2 < σ) (h1 : σ < 1) {D : ℝ → ℂ}
    (hDc : Continuous D) (hDi : Integrable D) (hDE : besselEnergy σ D < ∞) :
    ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖angularInvFourier D τ‖ₑ ^ 2 < ∞ := by
  rw [lintegral_weight_angularInvFourier h0 h1 hDi
    (memLp_two_of_besselEnergy_lt_top hDc.measurable hDE)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDE

/-- For an admissible `D`, the inverse transform `U_D` is integrable. -/
theorem integrable_angularInvFourier (h0 : 1 / 2 < σ) (h1 : σ < 1) {D : ℝ → ℂ}
    (hDc : Continuous D) (hDi : Integrable D) (hDE : besselEnergy σ D < ∞) :
    Integrable (angularInvFourier D) :=
  integrable_of_lintegral_weight_lt_top h0 (measurable_angularInvFourier hDc.measurable)
    (lintegral_weight_angularInvFourier_lt_top h0 h1 hDc hDi hDE)

/-! ## The interpolant and its profile -/

/-- The interpolant `x̂ = Σ_{t ∈ T} c_t k_σ(· - t)`. -/
noncomputable def besselInterp (σ : ℝ) (T : Finset ℝ) (c : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ t ∈ T, c t * (besselKernel σ (ξ - t) : ℂ)

/-- The Riesz profile `Σ_{t ∈ T} c_t e^{-itτ} (1 + τ²)^{-σ}` of the interpolant. -/
noncomputable def besselInterpProfile (σ : ℝ) (T : Finset ℝ) (c : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∑ t ∈ T, c t * Complex.exp (↑(-(t * τ)) * Complex.I) * ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ)

section Interp

variable {T : Finset ℝ} {c : ℝ → ℂ}

/-- The interpolant is continuous. -/
theorem continuous_besselInterp (h0 : 1 / 2 < σ) : Continuous (besselInterp σ T c) :=
  continuous_finsetSum _ fun t _ ↦ continuous_const.mul
    (Complex.continuous_ofReal.comp ((continuous_besselKernel h0).comp (continuous_sub_right t)))

/-- The interpolant is integrable. -/
theorem integrable_besselInterp (h0 : 1 / 2 < σ) : Integrable (besselInterp σ T c) :=
  integrable_finsetSum _ fun t _ ↦
    (((integrable_besselKernel h0).comp_sub_right t).ofReal (𝕜 := ℂ)).const_mul _

/-- `|k_σ x| ≤ k_σ 0`. -/
theorem abs_besselKernel_le (h0 : 1 / 2 < σ) (x : ℝ) : |besselKernel σ x| ≤ besselKernel σ 0 := by
  rw [abs_of_pos (besselKernel_pos h0 x)]
  exact besselKernel_le_besselKernel_zero h0 x

/-- The interpolant is bounded by `(Σ_t |c_t|) k_σ 0`. -/
theorem norm_besselInterp_le_sum (h0 : 1 / 2 < σ) (ξ : ℝ) :
    ‖besselInterp σ T c ξ‖ ≤ (∑ t ∈ T, ‖c t‖) * besselKernel σ 0 := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_besselKernel_le h0 _) (norm_nonneg _)

/-- The interpolant is square-integrable. -/
theorem memLp_two_besselInterp (h0 : 1 / 2 < σ) : MemLp (besselInterp σ T c) 2 :=
  memLp_two_of_integrable_of_bound (integrable_besselInterp h0) (norm_besselInterp_le_sum h0)

/-- The profile is bounded by `(Σ_t |c_t|) (1 + τ²)^{-σ}`. -/
theorem norm_besselInterpProfile_le (τ : ℝ) :
    ‖besselInterpProfile σ T c τ‖ ≤ (∑ t ∈ T, ‖c t‖) * ((1 + τ ^ 2) ^ σ)⁻¹ := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The profile is continuous. -/
theorem continuous_besselInterpProfile : Continuous (besselInterpProfile σ T c) :=
  continuous_finsetSum _ fun t _ ↦ (continuous_const.mul (by fun_prop)).mul
    (Complex.continuous_ofReal.comp (continuous_inv_one_add_sq_rpow σ))

/-- The profile is integrable. -/
theorem integrable_besselInterpProfile (h0 : 1 / 2 < σ) :
    Integrable (besselInterpProfile σ T c) :=
  ((integrable_inv_one_add_sq_rpow h0).const_mul (∑ t ∈ T, ‖c t‖)).mono'
    continuous_besselInterpProfile.aestronglyMeasurable
    (ae_of_all _ norm_besselInterpProfile_le)

/-- The angular transform of the profile is the interpolant. -/
theorem integral_besselInterpProfile_mul_cexp (h0 : 1 / 2 < σ) (ξ : ℝ) :
    ∫ τ, besselInterpProfile σ T c τ * Complex.exp (↑(ξ * τ) * Complex.I) =
      besselInterp σ T c ξ := by
  have hterm (t : ℝ) (τ : ℝ) : c t * Complex.exp (↑(-(t * τ)) * Complex.I) *
      ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(ξ * τ) * Complex.I) =
      c t * (((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) * Complex.exp (↑((ξ - t) * τ) * Complex.I)) := by
    rw [mul_assoc, mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  have hint (t : ℝ) : Integrable fun τ : ℝ ↦ c t * (((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (↑((ξ - t) * τ) * Complex.I)) :=
    (((integrable_inv_one_add_sq_rpow h0).ofReal (𝕜 := ℂ)).mul_bdd (c := 1) (by fun_prop)
      (ae_of_all _ fun τ ↦ by rw [Complex.norm_exp_ofReal_mul_I])).const_mul _
  simp only [besselInterpProfile, Finset.sum_mul, hterm]
  rw [integral_finsetSum _ fun t _ ↦ hint t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul, besselKernel_fourier h0]

/-- The angular inverse transform of the interpolant is its profile. -/
theorem angularInvFourier_besselInterp (h0 : 1 / 2 < σ) :
    angularInvFourier (besselInterp σ T c) = besselInterpProfile σ T c := by
  funext τ
  have h := fourierInv_angular (g := besselInterpProfile σ T c)
    (integrable_besselInterpProfile h0) continuous_besselInterpProfile
    (by simp_rw [integral_besselInterpProfile_mul_cexp h0]; exact integrable_besselInterp h0) τ
  simp_rw [integral_besselInterpProfile_mul_cexp h0] at h
  rw [angularInvFourier, h, ← mul_assoc, inv_mul_cancel₀ two_pi_ne_zero, one_mul]

/-- The interpolant has finite energy. -/
theorem besselEnergy_besselInterp_lt_top (h0 : 1 / 2 < σ) (h1 : σ < 1) :
    besselEnergy σ (besselInterp σ T c) < ∞ := by
  have hk := lintegral_weight_angularInvFourier h0 h1 (integrable_besselInterp (T := T) (c := c) h0)
    (memLp_two_besselInterp h0)
  rw [angularInvFourier_besselInterp h0] at hk
  set S := ∑ t ∈ T, ‖c t‖
  have hfin : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖besselInterpProfile σ T c τ‖ₑ ^ 2 < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun τ ↦ ?_)
      ((integrable_inv_one_add_sq_rpow h0).const_mul (S ^ 2)).lintegral_lt_top
    have hwpos : 0 < (1 + τ ^ 2) ^ σ := Real.rpow_pos_of_pos (by positivity) _
    rw [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul hwpos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := pow_le_pow_left₀ (norm_nonneg _)
      (norm_besselInterpProfile_le (σ := σ) (T := T) (c := c) τ) 2
    calc (1 + τ ^ 2) ^ σ * ‖besselInterpProfile σ T c τ‖ ^ 2 ≤
        (1 + τ ^ 2) ^ σ * (S * ((1 + τ ^ 2) ^ σ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hb hwpos.le
      _ = S ^ 2 * ((1 + τ ^ 2) ^ σ)⁻¹ := by field_simp
  rw [hk] at hfin
  exact ENNReal.lt_top_of_mul_ne_top_right hfin.ne (by simp [Real.pi_pos])

/-! ## Pythagoras, minimality and uniqueness -/

private theorem conj_cexp_ofReal_mul_I (x : ℝ) :
    starRingEnd ℂ (Complex.exp (↑x * Complex.I)) = Complex.exp (↑(-x) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

private theorem integrable_mul_cexp_neg {G : ℝ → ℂ} (hG : Integrable G) (τ : ℝ) :
    Integrable fun ξ ↦ G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) :=
  hG.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun ξ ↦ by rw [Complex.norm_exp_ofReal_mul_I])

/-- `τ ↦ (1 + τ²)^σ` is continuous. -/
theorem continuous_one_add_sq_rpow (σ : ℝ) : Continuous fun τ : ℝ ↦ (1 + τ ^ 2) ^ σ :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun τ ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + τ ^ 2).ne'

/-- **Pythagoras.** If `D` is continuous, integrable, of finite energy and vanishes on `T`, then
`𝓔(x̂ + D) = 𝓔 x̂ + 𝓔 D`. The cross term of the key identity is `Re Σ_t c_t conj (D t) = 0`. -/
theorem besselEnergy_besselInterp_add (h0 : 1 / 2 < σ) (h1 : σ < 1) {D : ℝ → ℂ}
    (hDc : Continuous D) (hDi : Integrable D) (hDE : besselEnergy σ D < ∞)
    (hDT : ∀ t ∈ T, D t = 0) :
    besselEnergy σ (fun ξ ↦ besselInterp σ T c ξ + D ξ) =
      besselEnergy σ (besselInterp σ T c) + besselEnergy σ D := by
  have hxi : Integrable (besselInterp σ T c) := integrable_besselInterp h0
  have hD2 : MemLp D 2 := memLp_two_of_besselEnergy_lt_top hDc.measurable hDE
  have hUi : Integrable (angularInvFourier D) := integrable_angularInvFourier h0 h1 hDc hDi hDE
  have hUm : Measurable (angularInvFourier D) := measurable_angularInvFourier hDc.measurable
  have hRm : Measurable (besselInterpProfile σ T c) := continuous_besselInterpProfile.measurable
  have hsum : angularInvFourier (fun ξ ↦ besselInterp σ T c ξ + D ξ) =
      fun τ ↦ besselInterpProfile σ T c τ + angularInvFourier D τ := by
    funext τ
    rw [← angularInvFourier_besselInterp h0]
    simp only [angularInvFourier, add_mul]
    rw [integral_add (integrable_mul_cexp_neg hxi τ) (integrable_mul_cexp_neg hDi τ), mul_add]
  have kS := lintegral_weight_angularInvFourier h0 h1 (G := fun ξ ↦ besselInterp σ T c ξ + D ξ)
    (hxi.add hDi) ((memLp_two_besselInterp h0).add hD2)
  have kx := lintegral_weight_angularInvFourier h0 h1 hxi (memLp_two_besselInterp h0)
  have kD := lintegral_weight_angularInvFourier h0 h1 hDi hD2
  rw [hsum] at kS
  rw [angularInvFourier_besselInterp h0] at kx
  -- The weighted measure.
  set μw : Measure ℝ := volume.withDensity fun τ ↦ ENNReal.ofReal ((1 + τ ^ 2) ^ σ) with hμw
  have hwm : Measurable fun τ : ℝ ↦ ENNReal.ofReal ((1 + τ ^ 2) ^ σ) :=
    (continuous_one_add_sq_rpow σ).measurable.ennreal_ofReal
  have hconv (f : ℝ → ℂ) (hf : Measurable f) : ∫⁻ τ, ‖f τ‖ₑ ^ 2 ∂μw =
      ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) * ‖f τ‖ₑ ^ 2 := by
    rw [hμw, lintegral_withDensity_eq_lintegral_mul _ hwm (by fun_prop)]
    rfl
  set κ : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi)⁻¹ with hκ
  have hκ0 : κ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hκt : κ ≠ ∞ := ENNReal.ofReal_ne_top
  have hxE := besselEnergy_besselInterp_lt_top (T := T) (c := c) h0 h1
  have fR : ∫⁻ τ, ‖besselInterpProfile σ T c τ‖ₑ ^ 2 ∂μw < ∞ := by
    rw [hconv _ hRm, kx]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxE
  have fU : ∫⁻ τ, ‖angularInvFourier D τ‖ₑ ^ 2 ∂μw < ∞ := by
    rw [hconv _ hUm, kD]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDE
  obtain ⟨-, hfin, heq⟩ := lintegral_enorm_add_sq_toReal hRm.aestronglyMeasurable
    hUm.aestronglyMeasurable fR fU
  -- The cross term vanishes.
  have hpt (τ : ℝ) : (ENNReal.ofReal ((1 + τ ^ 2) ^ σ)).toReal •
      (besselInterpProfile σ T c τ * starRingEnd ℂ (angularInvFourier D τ)).re =
      (∑ t ∈ T, c t * starRingEnd ℂ (angularInvFourier D τ *
        Complex.exp (↑(t * τ) * Complex.I))).re := by
    have hwpos : 0 < (1 + τ ^ 2) ^ σ := Real.rpow_pos_of_pos (by positivity) _
    rw [ENNReal.toReal_ofReal hwpos.le, smul_eq_mul, ← Complex.re_ofReal_mul]
    congr 1
    simp only [besselInterpProfile, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hw1 : (((1 + τ ^ 2) ^ σ : ℝ) : ℂ) * ((((1 + τ ^ 2) ^ σ)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hwpos.ne', Complex.ofReal_one]
    rw [map_mul, conj_cexp_ofReal_mul_I]
    linear_combination (c t * Complex.exp (↑(-(t * τ)) * Complex.I) *
      starRingEnd ℂ (angularInvFourier D τ)) * hw1
  have hint (t : ℝ) : Integrable fun τ ↦ c t * starRingEnd ℂ (angularInvFourier D τ *
      Complex.exp (↑(t * τ) * Complex.I)) := by
    refine (hUi.norm.const_mul ‖c t‖).mono' ?_ (ae_of_all _ fun τ ↦ le_of_eq ?_)
    · exact ((Complex.continuous_conj.measurable.comp (hUm.mul (by fun_prop))).const_mul
        _).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcross : ∫ τ, (besselInterpProfile σ T c τ *
      starRingEnd ℂ (angularInvFourier D τ)).re ∂μw = 0 := by
    have hI : Integrable (fun τ : ℝ ↦ ∑ t ∈ T, c t * starRingEnd ℂ (angularInvFourier D τ *
        Complex.exp (↑(t * τ) * Complex.I))) := integrable_finsetSum T fun t _ ↦ hint t
    have hre : ∫ τ : ℝ, (∑ t ∈ T, c t * starRingEnd ℂ (angularInvFourier D τ *
        Complex.exp (↑(t * τ) * Complex.I))).re = (∫ τ : ℝ, ∑ t ∈ T, c t *
          starRingEnd ℂ (angularInvFourier D τ * Complex.exp (↑(t * τ) * Complex.I))).re := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hI
    rw [hμw, integral_withDensity_eq_integral_toReal_smul hwm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integral_congr_ae (ae_of_all _ hpt), hre,
      integral_finsetSum _ fun t _ ↦ hint t]
    simp_rw [integral_const_mul, integral_conj, integral_angularInvFourier_mul_cexp hDi hDc hUi]
    rw [Finset.sum_eq_zero fun t ht ↦ by rw [hDT t ht, map_zero, mul_zero]]
    rfl
  have kS' : ∫⁻ τ, ENNReal.ofReal ((1 + τ ^ 2) ^ σ) *
      ‖besselInterpProfile σ T c τ + angularInvFourier D τ‖ₑ ^ 2 =
      κ * besselEnergy σ (fun ξ ↦ besselInterp σ T c ξ + D ξ) := kS
  have hcS := hconv (fun τ ↦ besselInterpProfile σ T c τ + angularInvFourier D τ) (hRm.add hUm)
  rw [hcross, mul_zero, add_zero, hcS, hconv _ hRm, hconv _ hUm, kS', kx, kD] at heq
  rw [hcS, kS'] at hfin
  have hsumE : κ * besselEnergy σ (fun ξ ↦ besselInterp σ T c ξ + D ξ) =
      κ * (besselEnergy σ (besselInterp σ T c) + besselEnergy σ D) := by
    rw [mul_add]
    refine (ENNReal.toReal_eq_toReal_iff' hfin.ne (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hκt hxE.ne, ENNReal.mul_ne_top hκt hDE.ne⟩)).mp ?_
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hκt hxE.ne) (ENNReal.mul_ne_top hκt hDE.ne)]
    exact heq
  exact (ENNReal.mul_right_inj hκ0 hκt).mp hsumE

/-- The bilinear form vanishes between the interpolant and an admissible function vanishing on
`T`. -/
theorem besselForm_besselInterp_eq_zero (h0 : 1 / 2 < σ) (h1 : σ < 1) {D : ℝ → ℂ}
    (hDc : Continuous D) (hDi : Integrable D) (hDE : besselEnergy σ D < ∞)
    (hDT : ∀ t ∈ T, D t = 0) : besselForm σ (besselInterp σ T c) D = 0 := by
  have hxE := besselEnergy_besselInterp_lt_top (T := T) (c := c) h0 h1
  obtain ⟨-, h⟩ := besselEnergy_add_toReal σ (continuous_besselInterp h0).measurable
    hDc.measurable hxE hDE
  rw [besselEnergy_besselInterp_add h0 h1 hDc hDi hDE hDT, ENNReal.toReal_add hxE.ne hDE.ne] at h
  linarith

private theorem besselEnergy_eq_add_sub (h0 : 1 / 2 < σ) (h1 : σ < 1) {G : ℝ → ℂ}
    (hGc : Continuous G) (hGi : Integrable G) (hGE : besselEnergy σ G < ∞)
    (hGT : ∀ u ∈ T, G u = besselInterp σ T c u) :
    besselEnergy σ G = besselEnergy σ (besselInterp σ T c) +
      besselEnergy σ (fun ξ ↦ G ξ - besselInterp σ T c ξ) := by
  have hxc := continuous_besselInterp (T := T) (c := c) h0
  have hxE := besselEnergy_besselInterp_lt_top (T := T) (c := c) h0 h1
  have hDE : besselEnergy σ (fun ξ ↦ G ξ - besselInterp σ T c ξ) < ∞ := by
    have e : (fun ξ ↦ G ξ - besselInterp σ T c ξ) =
        fun ξ ↦ G ξ + (-1) * besselInterp σ T c ξ := by
      funext ξ; ring
    rw [e]
    refine lt_of_le_of_lt (besselEnergy_add_le σ hGc.measurable
      (measurable_const.mul hxc.measurable)) ?_
    rw [besselEnergy_const_mul]
    simp only [eNorm_neg, eNorm_one, one_pow, one_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hGE,
      ENNReal.mul_lt_top (by simp) hxE⟩
  have h := besselEnergy_besselInterp_add (T := T) (c := c) h0 h1
    (D := fun ξ ↦ G ξ - besselInterp σ T c ξ)
    (hGc.sub hxc) (hGi.sub (integrable_besselInterp h0))
    hDE (fun t ht ↦ by rw [hGT t ht, sub_self])
  have e : (fun ξ ↦ besselInterp σ T c ξ + (G ξ - besselInterp σ T c ξ)) = G := by
    funext ξ; ring
  rwa [e] at h

/-- **Minimality.** The interpolant has the least energy among admissible functions that agree
with it on `T`. -/
theorem besselEnergy_besselInterp_le (h0 : 1 / 2 < σ) (h1 : σ < 1) {G : ℝ → ℂ}
    (hGc : Continuous G) (hGi : Integrable G) (hGE : besselEnergy σ G < ∞)
    (hGT : ∀ u ∈ T, G u = besselInterp σ T c u) :
    besselEnergy σ (besselInterp σ T c) ≤ besselEnergy σ G := by
  rw [besselEnergy_eq_add_sub h0 h1 hGc hGi hGE hGT]
  exact le_self_add

/-- **Uniqueness.** An admissible function that agrees with the interpolant on `T` and has no
more energy is the interpolant. -/
theorem eq_besselInterp_of_le (h0 : 1 / 2 < σ) (h1 : σ < 1) {G : ℝ → ℂ}
    (hGc : Continuous G) (hGi : Integrable G) (hGE : besselEnergy σ G < ∞)
    (hGT : ∀ u ∈ T, G u = besselInterp σ T c u)
    (hle : besselEnergy σ G ≤ besselEnergy σ (besselInterp σ T c)) :
    G = besselInterp σ T c := by
  have hxE := besselEnergy_besselInterp_lt_top (T := T) (c := c) h0 h1
  rw [besselEnergy_eq_add_sub h0 h1 hGc hGi hGE hGT] at hle
  have h0' : besselEnergy σ (fun ξ ↦ G ξ - besselInterp σ T c ξ) = 0 :=
    nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left hxE.ne (by simpa using hle))
  have hD := eq_zero_of_besselEnergy_eq_zero σ (hGc.sub (continuous_besselInterp h0)) h0'
  funext ξ
  exact sub_eq_zero.mp (congrFun hD ξ)

/-! ## The interpolant is real, nonnegative and below `k̃_γ` -/

/-- On the nodes the interpolant takes the values `δ_{uγ}`. -/
theorem besselInterp_of_mem {γ : ℝ}
    (hc : ∀ u ∈ T, ∑ t ∈ T, c t * (besselKernel σ (u - t) : ℂ) = if u = γ then 1 else 0)
    {u : ℝ} (hu : u ∈ T) : besselInterp σ T c u = if u = γ then 1 else 0 :=
  hc u hu

/-- **`x̂ = |x̂|`.** The interpolant is real and nonnegative: `|x̂|` is feasible and
`𝓔 |x̂| ≤ 𝓔 x̂`, so it is the interpolant by uniqueness. -/
theorem besselInterp_eq_norm (h0 : 1 / 2 < σ) (h1 : σ < 1) {γ : ℝ}
    (hc : ∀ u ∈ T, ∑ t ∈ T, c t * (besselKernel σ (u - t) : ℂ) = if u = γ then 1 else 0)
    (ξ : ℝ) : besselInterp σ T c ξ = (‖besselInterp σ T c ξ‖ : ℂ) := by
  have hG := eq_besselInterp_of_le h0 h1 (G := fun ξ ↦ (‖besselInterp σ T c ξ‖ : ℂ))
    (Complex.continuous_ofReal.comp (continuous_besselInterp h0).norm)
    ((integrable_besselInterp h0).norm.ofReal (𝕜 := ℂ))
    ((besselEnergy_norm_le σ _).trans_lt (besselEnergy_besselInterp_lt_top h0 h1))
    (fun u hu ↦ by
      rw [besselInterp_of_mem hc hu]
      split_ifs <;> simp)
    (besselEnergy_norm_le σ _)
  exact (congrFun hG ξ).symm

/-- **`x̂ ≤ k̃_γ`.** `min (x̂, k̃_γ)` is feasible for `T`, `max (x̂, k̃_γ)` is feasible for `{γ}`,
and the lattice inequality forces `𝓔 (min (x̂, k̃_γ)) = 𝓔 x̂`. -/
theorem norm_besselInterp_le (h0 : 1 / 2 < σ) (h1 : σ < 1) {γ : ℝ} (hγ : γ ∈ T)
    (hc : ∀ u ∈ T, ∑ t ∈ T, c t * (besselKernel σ (u - t) : ℂ) = if u = γ then 1 else 0)
    (ξ : ℝ) : ‖besselInterp σ T c ξ‖ ≤ besselKernel σ (ξ - γ) / besselKernel σ 0 := by
  have hk0 : 0 < besselKernel σ 0 := besselKernel_pos h0 0
  set c₁ : ℝ → ℂ := fun _ ↦ (((besselKernel σ 0)⁻¹ : ℝ) : ℂ) with hc₁def
  have hc₁ : ∀ u ∈ ({γ} : Finset ℝ), ∑ t ∈ {γ}, c₁ t * (besselKernel σ (u - t) : ℂ) =
      if u = γ then 1 else 0 := by
    intro u hu
    rw [Finset.mem_singleton.mp hu, Finset.sum_singleton, sub_self, hc₁def,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hk0.ne', Complex.ofReal_one]
    simp
  set xr : ℝ → ℝ := fun ξ ↦ ‖besselInterp σ T c ξ‖ with hxr
  set kt : ℝ → ℝ := fun ξ ↦ besselKernel σ (ξ - γ) / besselKernel σ 0 with hkt
  have hkt_pos (ξ : ℝ) : 0 < kt ξ := div_pos (besselKernel_pos h0 _) hk0
  have hxrc : Continuous xr := (continuous_besselInterp h0).norm
  have hktc : Continuous kt :=
    ((continuous_besselKernel h0).comp (continuous_sub_right γ)).div_const _
  have hx_eq : besselInterp σ T c = fun ξ ↦ (xr ξ : ℂ) :=
    funext (besselInterp_eq_norm h0 h1 hc)
  have hx1_eq : besselInterp σ {γ} c₁ = fun ξ ↦ (kt ξ : ℂ) := by
    funext ξ
    rw [besselInterp, Finset.sum_singleton, hc₁def, ← Complex.ofReal_mul]
    simp only [hkt, div_eq_inv_mul]
  have hxT (u : ℝ) (hu : u ∈ T) : xr u = if u = γ then 1 else 0 := by
    simp only [hxr]
    rw [besselInterp_of_mem hc hu]
    split_ifs <;> simp
  have hktγ : kt γ = 1 := by simp only [hkt, sub_self]; exact div_self hk0.ne'
  have hEx := besselEnergy_besselInterp_lt_top (T := T) (c := c) h0 h1
  have hE1 := besselEnergy_besselInterp_lt_top (T := {γ}) (c := c₁) h0 h1
  rw [hx_eq] at hEx
  rw [hx1_eq] at hE1
  have hlat := besselEnergy_min_add_max_le σ hxrc.measurable hktc.measurable
  have hsumE := ENNReal.add_lt_top.mpr ⟨hEx, hE1⟩
  have hAE := lt_of_le_of_lt (le_self_add.trans hlat) hsumE
  have hBE := lt_of_le_of_lt (le_add_self.trans hlat) hsumE
  have hxri : Integrable xr := (integrable_besselInterp h0).norm
  have hxr0 (ξ : ℝ) : 0 ≤ xr ξ := norm_nonneg _
  have hkti : Integrable kt := ((integrable_besselKernel h0).comp_sub_right γ).div_const _
  have hAc : Continuous fun ξ ↦ ((min (xr ξ) (kt ξ) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hxrc.min hktc)
  have hBc : Continuous fun ξ ↦ ((max (xr ξ) (kt ξ) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hxrc.max hktc)
  have hAi : Integrable fun ξ ↦ ((min (xr ξ) (kt ξ) : ℝ) : ℂ) := by
    refine hxri.mono' hAc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min (norm_nonneg _) (hkt_pos ξ).le)]
    exact min_le_left _ _
  have hBi : Integrable fun ξ ↦ ((max (xr ξ) (kt ξ) : ℝ) : ℂ) := by
    have hsi : Integrable fun ξ ↦ xr ξ + kt ξ := hxri.add hkti
    refine hsi.mono' hBc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := le_max_left (xr ξ) (kt ξ)
    have h2 := hxr0 ξ
    have h3 := (hkt_pos ξ).le
    exact abs_le.mpr ⟨by linarith, max_le (by linarith) (by linarith)⟩
  have hAT : ∀ u ∈ T, ((min (xr u) (kt u) : ℝ) : ℂ) = besselInterp σ T c u := by
    intro u hu
    simp only [hx_eq]
    congr 1
    rw [hxT u hu]
    split_ifs with h
    · rw [h, hktγ, min_self]
    · exact min_eq_left (hkt_pos u).le
  have hBT : ∀ u ∈ ({γ} : Finset ℝ), ((max (xr u) (kt u) : ℝ) : ℂ) =
      besselInterp σ {γ} c₁ u := by
    intro u hu
    simp only [hx1_eq, Finset.mem_singleton.mp hu]
    congr 1
    rw [hxT γ hγ, hktγ]
    simp
  have m1 := besselEnergy_besselInterp_le h0 h1 hAc hAi hAE hAT
  have m2 := besselEnergy_besselInterp_le h0 h1 hBc hBi hBE hBT
  rw [hx1_eq] at m2
  have hle : besselEnergy σ (fun ξ ↦ ((min (xr ξ) (kt ξ) : ℝ) : ℂ)) ≤
      besselEnergy σ (besselInterp σ T c) := by
    rw [hx_eq]
    exact ENNReal.le_of_add_le_add_right hE1.ne ((add_le_add le_rfl m2).trans hlat)
  have hAeq := congrFun (eq_besselInterp_of_le h0 h1 hAc hAi hAE hAT hle) ξ
  rw [hx_eq] at hAeq
  exact min_eq_left_iff.mp (Complex.ofReal_injective hAeq)

/-! ## Step 3: the energy of `h x̂` -/

/-- The pointwise identity of step 3: for complex `a`, `b` and real `x`, `y`,
`|a x - b y|² = x y |a - b|² + (|a|² x - |b|² y)(x - y)`, in polarised form. -/
theorem norm_mul_ofReal_sub_sq_identity (a b : ℂ) (x y : ℝ) :
    4 * ‖a * x - b * y‖ ^ 2 + ((x - ‖a‖ ^ 2 * x) - (y - ‖b‖ ^ 2 * y)) ^ 2 =
      4 * (x * y * ‖a - b‖ ^ 2) + ((x + ‖a‖ ^ 2 * x) - (y + ‖b‖ ^ 2 * y)) ^ 2 := by
  have e : (a * ↑x * starRingEnd ℂ (b * ↑y)).re = x * y * (a * starRingEnd ℂ b).re := by
    rw [map_mul, Complex.conj_ofReal,
      show a * ↑x * (starRingEnd ℂ b * ↑y) = a * starRingEnd ℂ b * ((x * y : ℝ) : ℂ) by
        push_cast; ring,
      Complex.re_mul_ofReal]
    ring
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal, e]
  ring

/-- **Step 3.** For `h` continuous, bounded and Lipschitz with `h γ = 0`,
`𝓔(h x̂) ≤ ½ ∫∫ k̃_γ(t) k̃_γ(u) |h t - h u|² J(t - u)`. The proof applies Pythagoras to
`D = ± |h|² x̂`, which vanishes on `T`. -/
theorem besselEnergy_mul_besselInterp_le (h0 : 1 / 2 < σ) (h1 : σ < 1) {γ : ℝ} (hγ : γ ∈ T)
    (hc : ∀ u ∈ T, ∑ t ∈ T, c t * (besselKernel σ (u - t) : ℂ) = if u = γ then 1 else 0)
    {h : ℝ → ℂ} (hh : Continuous h) {H L : ℝ} (hhH : ∀ ξ, ‖h ξ‖ ≤ H)
    (hhL : ∀ t u, ‖h t - h u‖ ≤ L * |t - u|) (hγ0 : h γ = 0) :
    besselEnergy σ (fun ξ ↦ h ξ * besselInterp σ T c ξ) ≤
      2⁻¹ * ∫⁻ p, ENNReal.ofReal (besselKernel σ (p.1 - γ) / besselKernel σ 0 *
        (besselKernel σ (p.2 - γ) / besselKernel σ 0)) * ‖h p.1 - h p.2‖ₑ ^ 2
          ∂jumpMeasure σ := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hhH 0)
  set xr : ℝ → ℝ := fun ξ ↦ ‖besselInterp σ T c ξ‖ with hxr
  have hxr0 (ξ : ℝ) : 0 ≤ xr ξ := norm_nonneg _
  have hxrc : Continuous xr := (continuous_besselInterp h0).norm
  have hxri : Integrable xr := (integrable_besselInterp h0).norm
  have hx_eq : besselInterp σ T c = fun ξ ↦ (xr ξ : ℂ) :=
    funext (besselInterp_eq_norm h0 h1 hc)
  have hxE := besselEnergy_besselInterp_lt_top (T := T) (c := c) h0 h1
  -- The test function `h̃ = |h|² x̂`.
  set ht : ℝ → ℂ := fun ξ ↦ ((‖h ξ‖ ^ 2 * xr ξ : ℝ) : ℂ) with hht
  have hhtc : Continuous ht := Complex.continuous_ofReal.comp ((hh.norm.pow 2).mul hxrc)
  have hhti : Integrable ht := by
    refine (hxri.const_mul (H ^ 2)).mono' hhtc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hxr0 ξ))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hhH ξ) 2) (hxr0 ξ)
  have hhtE : besselEnergy σ ht < ∞ := by
    have e : ht = fun ξ ↦ ((‖h ξ‖ ^ 2 : ℝ) : ℂ) * besselInterp σ T c ξ := by
      funext ξ
      simp only [hx_eq, hht, Complex.ofReal_mul]
    rw [e]
    refine besselEnergy_mul_lt_top (by linarith) h1 (continuous_besselInterp h0).measurable
      (Complex.continuous_ofReal.comp (hh.norm.pow 2)).measurable hxE (H := H ^ 2)
      (L := 2 * H * L) (fun ξ ↦ ?_) (fun t u ↦ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hhH ξ) 2
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hd := (abs_norm_sub_norm_le (h t) (h u)).trans (hhL t u)
      calc (‖h t‖ + ‖h u‖) * |‖h t‖ - ‖h u‖| ≤ (2 * H) * (L * |t - u|) :=
            mul_le_mul (by linarith [hhH t, hhH u]) hd (abs_nonneg _) (by positivity)
        _ = 2 * H * L * |t - u| := by ring
  have hhtT : ∀ t ∈ T, ht t = 0 := by
    intro t ht'
    simp only [hht]
    by_cases htγ : t = γ
    · rw [htγ, hγ0, norm_zero]
      simp
    · have : xr t = 0 := by
        simp only [hxr]
        rw [besselInterp_of_mem hc ht']
        simp [htγ]
      rw [this]
      simp
  have P1 := besselEnergy_besselInterp_add (T := T) (c := c) h0 h1 hhtc hhti hhtE hhtT
  have P2 := besselEnergy_besselInterp_add (T := T) (c := c) h0 h1
    (D := fun ξ ↦ (-1 : ℂ) * ht ξ)
    (continuous_const.mul hhtc) (hhti.const_mul _)
    (by rw [besselEnergy_const_mul]; simpa using hhtE) (fun t ht' ↦ by rw [hhtT t ht', mul_zero])
  rw [besselEnergy_const_mul] at P2
  simp only [eNorm_neg, eNorm_one, one_pow, one_mul] at P2
  set Xp : ℝ → ℂ := fun ξ ↦ ((xr ξ + ‖h ξ‖ ^ 2 * xr ξ : ℝ) : ℂ) with hXp
  set Xm : ℝ → ℂ := fun ξ ↦ ((xr ξ - ‖h ξ‖ ^ 2 * xr ξ : ℝ) : ℂ) with hXm
  have eP : (fun ξ ↦ besselInterp σ T c ξ + ht ξ) = Xp := by
    funext ξ
    simp only [hx_eq, hht, hXp]
    push_cast
    ring
  have eM : (fun ξ ↦ besselInterp σ T c ξ + (-1 : ℂ) * ht ξ) = Xm := by
    funext ξ
    simp only [hx_eq, hht, hXm]
    push_cast
    ring
  rw [eP] at P1
  rw [eM] at P2
  have hPM : besselEnergy σ Xm = besselEnergy σ Xp := by rw [P1, P2]
  have hPfin : besselEnergy σ Xp ≠ ∞ := by
    rw [P1]; exact ENNReal.add_ne_top.mpr ⟨hxE.ne, hhtE.ne⟩
  have hXpc : Continuous Xp :=
    Complex.continuous_ofReal.comp (hxrc.add ((hh.norm.pow 2).mul hxrc))
  have hXmc : Continuous Xm :=
    Complex.continuous_ofReal.comp (hxrc.sub ((hh.norm.pow 2).mul hxrc))
  have ha : (fun ξ ↦ h ξ * besselInterp σ T c ξ) = fun ξ ↦ h ξ * (xr ξ : ℂ) := by
    rw [hx_eq]
  have hac : Continuous fun ξ ↦ h ξ * (xr ξ : ℂ) := hh.mul (Complex.continuous_ofReal.comp hxrc)
  rw [ha]
  set P := ∫⁻ p, ENNReal.ofReal (xr p.1 * xr p.2) * ‖h p.1 - h p.2‖ₑ ^ 2 ∂jumpMeasure σ with hP
  have hL : 4 * (∫⁻ ξ, ‖h ξ * (xr ξ : ℂ)‖ₑ ^ 2) + ∫⁻ ξ, ‖Xm ξ‖ₑ ^ 2 = ∫⁻ ξ, ‖Xp ξ‖ₑ ^ 2 := by
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun ξ ↦ ?_
    simp only [enorm_sq_eq_ofReal]
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [hXp, hXm, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, mul_pow]
    ring
  have hJ : 4 * (∫⁻ p, ‖h p.1 * (xr p.1 : ℂ) - h p.2 * (xr p.2 : ℂ)‖ₑ ^ 2 ∂jumpMeasure σ) +
      ∫⁻ p, ‖Xm p.1 - Xm p.2‖ₑ ^ 2 ∂jumpMeasure σ =
      4 * P + ∫⁻ p, ‖Xp p.1 - Xp p.2‖ₑ ^ 2 ∂jumpMeasure σ := by
    rw [hP, ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun p ↦ ?_
    simp only [hXp, hXm]
    simp only [enorm_ofReal_sub_sq]
    simp only [enorm_sq_eq_ofReal]
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (hxr0 _) (hxr0 _)), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have := norm_mul_ofReal_sub_sq_identity (h p.1) (h p.2) (xr p.1) (xr p.2)
    linear_combination this
  have hkey : 4 * besselEnergy σ (fun ξ ↦ h ξ * (xr ξ : ℂ)) + besselEnergy σ Xm =
      4 * (2⁻¹ * P) + besselEnergy σ Xp := by
    rw [besselEnergy_eq σ hac.measurable, besselEnergy_eq σ hXmc.measurable,
      besselEnergy_eq σ hXpc.measurable]
    calc _ = (4 * (∫⁻ ξ, ‖h ξ * (xr ξ : ℂ)‖ₑ ^ 2) + ∫⁻ ξ, ‖Xm ξ‖ₑ ^ 2) + 2⁻¹ *
          (4 * (∫⁻ p, ‖h p.1 * (xr p.1 : ℂ) - h p.2 * (xr p.2 : ℂ)‖ₑ ^ 2 ∂jumpMeasure σ) +
            ∫⁻ p, ‖Xm p.1 - Xm p.2‖ₑ ^ 2 ∂jumpMeasure σ) := by ring
      _ = _ := by rw [hL, hJ]; ring
  rw [hPM, ENNReal.add_left_inj hPfin, ENNReal.mul_right_inj (by norm_num) (by norm_num)] at hkey
  rw [hkey, hP]
  gcongr with p
  all_goals first
    | exact (div_pos (besselKernel_pos h0 _) (besselKernel_pos h0 0)).le
    | exact norm_besselInterp_le h0 h1 hγ hc _

end Interp

end RiemannMasullo
