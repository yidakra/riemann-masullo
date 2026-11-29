module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselInterpolation

/-!
# Weighted Plancherel at order two

For `ψ ∈ C²` with `ψ, ψ', ψ''` in `L¹ ∩ L²`, the angular inverse transform
`U = angularInvFourier ψ`, `U τ = (2π)⁻¹ ∫ ψ ξ e^{-iξτ} dξ`, satisfies

  `∫ |U|² (1 + τ²)² = (2π)⁻¹ (‖ψ‖² + 2 ‖ψ'‖² + ‖ψ''‖²)`

(`weighted_plancherel_two`); moreover `U` is integrable and its transform `∫ U τ e^{itτ} dτ` is
`ψ t`.

The proof: integration by parts gives `angularInvFourier ψ' τ = iτ U τ`
(`angularInvFourier_deriv`), hence `angularInvFourier ψ'' τ = -τ² U τ`. Expanding
`(1 + τ²)² = 1 + 2τ² + τ⁴` writes the weighted integrand as
`|U|² + 2 |angularInvFourier ψ'|² + |angularInvFourier ψ''|²`, and Plancherel in the angular
convention (`integral_norm_angularInvFourier_sq`) gives each term. Integrability of `U` follows
from `|U| ≤ ½ ((1 + τ²) |U|² + (1 + τ²)⁻¹)`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter

namespace RiemannMasullo

/-! ## The derivative on the transform side -/

/-- Integration by parts against the character: for `g` differentiable with `g` and `g'`
integrable, `∫ g' ξ e^{-iξτ} dξ = iτ ∫ g ξ e^{-iξτ} dξ`. -/
theorem integral_deriv_mul_cexp_neg {g : ℝ → ℂ} (hd : Differentiable ℝ g) (hg : Integrable g)
    (hg' : Integrable (deriv g)) (τ : ℝ) :
    ∫ ξ, deriv g ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) =
      ((τ : ℂ) * Complex.I) * ∫ ξ, g ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
  set e : ℝ → ℂ := fun ξ ↦ Complex.exp (↑(-(ξ * τ)) * Complex.I) with he
  have hed (ξ : ℝ) : HasDerivAt e (-((τ : ℂ) * Complex.I) * e ξ) ξ := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ (↑(-(ξ * τ)) : ℂ) * Complex.I)
        (-((τ : ℂ) * Complex.I)) ξ := by
      have := (((hasDerivAt_id ξ).mul_const τ).neg.ofReal_comp).mul_const Complex.I
      simpa using this
    have h2 := h1.cexp
    rw [mul_comm] at h2
    exact h2
  have hem : AEStronglyMeasurable e := by
    rw [he]
    fun_prop
  have heb : ∀ᵐ ξ : ℝ, ‖e ξ‖ ≤ 1 := ae_of_all _ fun ξ ↦ by
    rw [he, Complex.norm_exp_ofReal_mul_I]
  have hge : Integrable fun ξ ↦ g ξ * e ξ := hg.mul_bdd hem heb
  have hg'e : Integrable fun ξ ↦ deriv g ξ * e ξ := hg'.mul_bdd hem heb
  have hge' : Integrable fun ξ ↦ g ξ * (-((τ : ℂ) * Complex.I) * e ξ) := by
    have h := hge.const_mul (-((τ : ℂ) * Complex.I))
    refine h.congr (ae_of_all _ fun ξ ↦ ?_)
    simp only
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := e)
    (u' := deriv g) (v' := fun ξ ↦ -((τ : ℂ) * Complex.I) * e ξ)
    (fun x _ ↦ (hd x).hasDerivAt) (fun x _ ↦ hed x) hge' hg'e hge
  have hl : ∫ ξ, g ξ * (-((τ : ℂ) * Complex.I) * e ξ) =
      -((τ : ℂ) * Complex.I) * ∫ ξ, g ξ * e ξ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only
    ring
  have hibp' : -((τ : ℂ) * Complex.I) * ∫ ξ, g ξ * e ξ = -∫ ξ, deriv g ξ * e ξ := by
    rw [← hl]
    exact hibp
  have h := congrArg Neg.neg hibp'
  simp only [neg_neg, neg_mul] at h
  exact h.symm

/-- The angular inverse transform of a derivative: `angularInvFourier g' τ = iτ ·
angularInvFourier g τ`, for `g` differentiable with `g, g'` integrable. -/
theorem angularInvFourier_deriv {g : ℝ → ℂ} (hd : Differentiable ℝ g) (hg : Integrable g)
    (hg' : Integrable (deriv g)) (τ : ℝ) :
    angularInvFourier (deriv g) τ = ((τ : ℂ) * Complex.I) * angularInvFourier g τ := by
  rw [angularInvFourier, angularInvFourier, integral_deriv_mul_cexp_neg hd hg hg' τ]
  ring

/-! ## Plancherel for the inverse transform -/

/-- `|angularInvFourier g τ|² = (2π)⁻² |∫ g ξ e^{-iξτ} dξ|²`. -/
theorem norm_angularInvFourier_sq (g : ℝ → ℂ) (τ : ℝ) :
    ‖angularInvFourier g τ‖ ^ 2 = ((2 * Real.pi) ^ 2)⁻¹ *
      ‖∫ ξ, g ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2 := by
  have h2π : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [angularInvFourier, norm_mul, mul_pow, h2π, inv_pow]

/-- For `g ∈ L¹ ∩ L²`, `|angularInvFourier g|²` is integrable. -/
theorem integrable_norm_angularInvFourier_sq {g : ℝ → ℂ} (hg₁ : Integrable g)
    (hg₂ : MemLp g 2) : Integrable fun τ ↦ ‖angularInvFourier g τ‖ ^ 2 := by
  have h := ((plancherel_angular_neg hg₁ hg₂).1.integrable_norm_pow two_ne_zero).const_mul
    ((2 * Real.pi) ^ 2)⁻¹
  exact h.congr (ae_of_all _ fun τ ↦ (norm_angularInvFourier_sq g τ).symm)

/-- Plancherel for the angular inverse transform: for `g ∈ L¹ ∩ L²`,
`∫ |angularInvFourier g|² = (2π)⁻¹ ∫ |g|²`. -/
theorem integral_norm_angularInvFourier_sq {g : ℝ → ℂ} (hg₁ : Integrable g)
    (hg₂ : MemLp g 2) :
    ∫ τ, ‖angularInvFourier g τ‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ξ, ‖g ξ‖ ^ 2 := by
  simp_rw [norm_angularInvFourier_sq]
  rw [integral_const_mul, (plancherel_angular_neg hg₁ hg₂).2]
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  field_simp

/-- `a ≤ ½ (w a² + w⁻¹)` for `w > 0`. -/
private theorem le_half_mul_sq_add_inv {w a : ℝ} (hw : 0 < w) : a ≤ 2⁻¹ * (w * a ^ 2 + w⁻¹) := by
  have h : 0 ≤ w⁻¹ * (w * a - 1) ^ 2 := by positivity
  have h2 : w⁻¹ * (w * a - 1) ^ 2 = w * a ^ 2 - 2 * a + w⁻¹ := by
    field_simp
    ring
  linarith

/-! ## The order-two identity -/

/-- Weighted Plancherel at order two, in the angular convention: for `ψ ∈ C²` with `ψ, ψ', ψ''`
in `L¹ ∩ L²`, the inverse transform `U = angularInvFourier ψ` is integrable, its transform
`∫ U(τ) e^{itτ} dτ` is `ψ t`, and `∫ |U|² (1 + τ²)² = (2π)⁻¹ (‖ψ‖² + 2 ‖ψ'‖² + ‖ψ''‖²)`. -/
theorem weighted_plancherel_two {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hi : ∀ l ≤ 2, Integrable (iteratedDeriv l ψ)) (h2 : ∀ l ≤ 2, MemLp (iteratedDeriv l ψ) 2) :
    Integrable (angularInvFourier ψ) ∧
    (∀ t : ℝ, ∫ τ, angularInvFourier ψ τ * Complex.exp (↑(t * τ) * Complex.I) = ψ t) ∧
    Integrable (fun τ : ℝ ↦ ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) ∧
    ∫ τ, ‖angularInvFourier ψ τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 =
      (2 * Real.pi)⁻¹ * ((∫ ξ, ‖ψ ξ‖ ^ 2) + 2 * (∫ ξ, ‖deriv ψ ξ‖ ^ 2) +
        ∫ ξ, ‖iteratedDeriv 2 ψ ξ‖ ^ 2) := by
  have hdd : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd0 : Differentiable ℝ ψ := by
    simpa using hψ.differentiable_iteratedDeriv 0 (by norm_num)
  have hd1 : Differentiable ℝ (deriv ψ) := by
    simpa [iteratedDeriv_one] using hψ.differentiable_iteratedDeriv 1 (by norm_num)
  have hi0 : Integrable ψ := by simpa using hi 0 (by norm_num)
  have hi1 : Integrable (deriv ψ) := by simpa [iteratedDeriv_one] using hi 1 (by norm_num)
  have hi2 : Integrable (deriv (deriv ψ)) := by simpa [hdd] using hi 2 le_rfl
  have hm0 : MemLp ψ 2 := by simpa using h2 0 (by norm_num)
  have hm1 : MemLp (deriv ψ) 2 := by simpa [iteratedDeriv_one] using h2 1 (by norm_num)
  have hm2 : MemLp (deriv (deriv ψ)) 2 := by simpa [hdd] using h2 2 le_rfl
  set U := angularInvFourier ψ with hU
  set V := angularInvFourier (deriv ψ) with hV
  set W := angularInvFourier (deriv (deriv ψ)) with hW
  have hnV (τ : ℝ) : ‖V τ‖ ^ 2 = τ ^ 2 * ‖U τ‖ ^ 2 := by
    rw [hV, angularInvFourier_deriv hd0 hi0 hi1 τ, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
  have hnW (τ : ℝ) : ‖W τ‖ ^ 2 = τ ^ 2 * ‖V τ‖ ^ 2 := by
    rw [hW, angularInvFourier_deriv hd1 hi1 hi2 τ, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
  have hsplit : (fun τ : ℝ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) =
      fun τ ↦ ‖U τ‖ ^ 2 + 2 * ‖V τ‖ ^ 2 + ‖W τ‖ ^ 2 := by
    funext τ
    rw [hnW, hnV]
    ring
  have iU : Integrable fun τ ↦ ‖U τ‖ ^ 2 := integrable_norm_angularInvFourier_sq hi0 hm0
  have iV : Integrable fun τ ↦ ‖V τ‖ ^ 2 := integrable_norm_angularInvFourier_sq hi1 hm1
  have iW : Integrable fun τ ↦ ‖W τ‖ ^ 2 := integrable_norm_angularInvFourier_sq hi2 hm2
  have eU : ∫ τ, ‖U τ‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ξ, ‖ψ ξ‖ ^ 2 :=
    integral_norm_angularInvFourier_sq hi0 hm0
  have eV : ∫ τ, ‖V τ‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ξ, ‖deriv ψ ξ‖ ^ 2 :=
    integral_norm_angularInvFourier_sq hi1 hm1
  have eW : ∫ τ, ‖W τ‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ξ, ‖deriv (deriv ψ) ξ‖ ^ 2 :=
    integral_norm_angularInvFourier_sq hi2 hm2
  have iV2 : Integrable fun τ ↦ 2 * ‖V τ‖ ^ 2 := iV.const_mul 2
  have hUi : Integrable U := by
    refine (((iU.add iV).add integrable_inv_one_add_sq).const_mul 2⁻¹).mono'
      (measurable_angularInvFourier hd0.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun τ ↦ ?_)
    have hw : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have h := le_half_mul_sq_add_inv (a := ‖U τ‖) hw
    have he : (1 + τ ^ 2) * ‖U τ‖ ^ 2 = ‖U τ‖ ^ 2 + ‖V τ‖ ^ 2 := by
      rw [hnV]
      ring
    rw [he] at h
    simpa only [Pi.add_apply] using h
  refine ⟨hUi, fun t ↦ integral_angularInvFourier_mul_cexp hi0 hd0.continuous hUi t,
    hsplit ▸ (iU.add iV2).add iW, ?_⟩
  rw [hsplit, integral_add (f := fun τ ↦ ‖U τ‖ ^ 2 + 2 * ‖V τ‖ ^ 2) (iU.add iV2) iW,
    integral_add iU iV2, integral_const_mul, eU, eV, eW, hdd]
  ring

end RiemannMasullo
