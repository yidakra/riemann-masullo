module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Logarithmic bounds for the Bessel kernel at order three halves

In the heat-kernel formula the power of the integration variable vanishes at this order.
Integrating its reciprocal between the squared distance and one produces a logarithm.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace RiemannMasullo

private def criticalDensity (x r : ℝ) := Real.exp (-r) * Real.exp (-x ^ 2 / (4*r))

private def criticalConstant : ℝ := (Real.Gamma (3/2))⁻¹ * Real.sqrt Real.pi

private theorem criticalConstant_pos : 0 < criticalConstant := by
  unfold criticalConstant
  exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))) (Real.sqrt_pos.mpr Real.pi_pos)

private theorem criticalDensity_integrable (x : ℝ) : IntegrableOn (criticalDensity x) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (by unfold criticalDensity; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  rw [criticalDensity, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private theorem besselKernel_three_halves_eq (x : ℝ) :
    besselKernel (3/2) x = criticalConstant * ∫ r in Ioi 0, criticalDensity x r := by
  rw [besselKernel_eq_integral_heatKernel (by norm_num : (1/2 : ℝ) < 3/2), criticalConstant,
    mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  unfold heatKernel criticalDensity
  dsimp only
  rw [show r ^ ((3/2 : ℝ) - 1) * Real.exp (-r) * (Real.sqrt (Real.pi / r) *
        Real.exp (-x^2 / (4*r))) =
      (r ^ ((3/2 : ℝ) - 1) * Real.sqrt (Real.pi / r)) * (Real.exp (-r) *
        Real.exp (-x^2 / (4*r))) by ring, rpow_mul_sqrt_pi_div hr]
  norm_num

private theorem besselKernel_three_halves_sub (x y : ℝ) :
    besselKernel (3/2) x - besselKernel (3/2) y =
      criticalConstant * ∫ r in Ioi 0, (criticalDensity x r - criticalDensity y r) := by
  rw [besselKernel_three_halves_eq, besselKernel_three_halves_eq,
    integral_sub (criticalDensity_integrable x) (criticalDensity_integrable y), mul_sub]

private theorem integral_recip_sq_to_one {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (∫ r in Ioc (a^2) 1, r⁻¹) = -2 * Real.log a := by
  have hb : a^2 ≤ 1 := by nlinarith [sq_nonneg (a-1)]
  rw [← intervalIntegral.integral_of_le hb, integral_inv, one_div, Real.log_inv, Real.log_pow]
  · norm_num
  · rw [uIcc_of_le hb]
    exact fun h ↦ (by positivity : 0 < a^2).not_ge h.1

private theorem integrableOn_recip_sq_to_one {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc (a^2) 1) :=
  ((continuousOn_id.inv₀ (fun r (hr : r ∈ Icc (a^2) 1) ↦
    ((by positivity : 0 < a^2).trans_le hr.1).ne')).integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self

/-- The order-three-halves defect at distance `a` is at most a constant times
`a² (1 - log a)` on the unit interval. -/
theorem besselKernel_three_halves_zero_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      besselKernel (3/2) 0 - besselKernel (3/2) a ≤ C * a ^ 2 * (1 - Real.log a) := by
  refine ⟨2 * criticalConstant, mul_pos two_pos criticalConstant_pos, fun a ha ha₁ ↦ ?_⟩
  let b := a^2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := by dsimp [b]; nlinarith [sq_nonneg (a-1)]
  let f (r : ℝ) := criticalDensity 0 r - criticalDensity a r
  have hi : IntegrableOn f (Ioi 0) := (criticalDensity_integrable 0).sub (criticalDensity_integrable a)
  have small (r : ℝ) (hr : 0 < r) : f r ≤ 1 ∧ f r ≤ b * r⁻¹ ∧
      f r ≤ Real.exp (-r) * (b * r⁻¹) := by
    have e : 0 ≤ 1 - Real.exp (-a^2 / (4*r)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hE : 1 - Real.exp (-a^2 / (4*r)) ≤ b * r⁻¹ := by
      have hl := Real.add_one_le_exp (-a^2 / (4*r))
      rw [neg_div] at hl
      rw [neg_div]
      have hh : a^2 / (4*r) ≤ b * r⁻¹ := by dsimp [b]; field_simp; nlinarith
      linarith
    have hf : f r = Real.exp (-r) * (1 - Real.exp (-a^2 / (4*r))) := by
      simp [f, criticalDensity, mul_sub]
    rw [hf]
    have he := mul_le_of_le_one_left e (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le))
    exact ⟨he.trans (sub_le_self _ (Real.exp_pos _).le), he.trans hE,
      mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le⟩
  have hA : ∫ r in Ioc 0 b, f r ≤ b := by
    calc _ ≤ ∫ _ in Ioc 0 b, (1 : ℝ) := setIntegral_mono_on
          (hi.mono_set Ioc_subset_Ioi_self) (integrableOn_const (by simp)) measurableSet_Ioc
          fun r hr ↦ (small r hr.1).1
      _ = b := by simp [hb.le]
  have hB : ∫ r in Ioc b 1, f r ≤ b * (-2 * Real.log a) := by
    calc _ ≤ ∫ r in Ioc b 1, b * r⁻¹ := setIntegral_mono_on
          (hi.mono_set fun _ h ↦ hb.trans h.1) ((integrableOn_recip_sq_to_one ha).const_mul b)
          measurableSet_Ioc fun r hr ↦ (small r (hb.trans hr.1)).2.1
      _ = _ := by rw [integral_const_mul, integral_recip_sq_to_one ha ha₁]
  have hC : ∫ r in Ioi 1, f r ≤ b := by
    calc _ ≤ ∫ r in Ioi 1, b * Real.exp (-r) := by
              refine setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi zero_le_one))
                ((integrableOn_exp_neg_Ioi 1).const_mul b) measurableSet_Ioi fun r hr ↦ ?_
              apply (small r (zero_lt_one.trans hr)).2.2.trans
              rw [mul_comm b (Real.exp _)]
              gcongr
              exact mul_le_of_le_one_right hb.le (inv_le_one_of_one_le₀ hr.le)
      _ ≤ b := by rw [integral_const_mul, integral_exp_neg_Ioi]; exact mul_le_of_le_one_right hb.le
                      (Real.exp_le_one_iff.mpr (by norm_num))
  have split : (∫ r in Ioi 0, f r) =
      (∫ r in Ioc 0 b, f r) + ((∫ r in Ioc b 1, f r) + ∫ r in Ioi 1, f r) := by
    conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hb.le]
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hb.le))]
    congr 1
    conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hb₁]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set fun _ h ↦ hb.trans h.1) (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [besselKernel_three_halves_sub]
  change criticalConstant * (∫ r in Ioi 0, f r) ≤ _
  rw [split]
  calc _ ≤ criticalConstant * (b + (b * (-2 * Real.log a) + b)) :=
         mul_le_mul_of_nonneg_left (add_le_add hA (add_le_add hB hC)) criticalConstant_pos.le
    _ = _ := by dsimp [b]; ring

/-- A shift by `h ≤ a` beyond `a` decreases the order-three-halves kernel by at
least a constant times `h a (-log a)`. The logarithm comes from every heat scale
between `a²` and one. -/
theorem besselKernel_three_halves_sub_shift_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ a h : ℝ, 0 < h → h ≤ a → a ≤ 1 →
      c * h * a * (-Real.log a) ≤ besselKernel (3/2) a - besselKernel (3/2) (a+h) := by
  let e := Real.exp (-1)
  have he : 0 < e := Real.exp_pos _
  refine ⟨criticalConstant * (e * e), mul_pos criticalConstant_pos (mul_pos he he), fun a h hh hha ha₁ ↦ ?_⟩
  have ha := hh.trans_le hha
  let f (r : ℝ) := criticalDensity a r - criticalDensity (a+h) r
  have hi : IntegrableOn f (Ioi 0) := (criticalDensity_integrable a).sub (criticalDensity_integrable (a+h))
  have hnn (r : ℝ) (hr : 0 < r) : 0 ≤ f r := by
    dsimp [f, criticalDensity]
    apply sub_nonneg.mpr
    gcongr
    nlinarith
  let A := e * e * (a*h/2)
  have hlow (r : ℝ) (hr : r ∈ Ioc (a^2) 1) : A * r⁻¹ ≤ f r := by
    have hr0 : 0 < r := (by positivity : 0 < a ^ 2).trans hr.1
    let u := a^2 / (4*r)
    let v := (a+h)^2 / (4*r)
    have hv1 : v ≤ 1 := by
      dsimp [v]; rw [div_le_one (by positivity)]
      nlinarith [hr.1, sq_nonneg (a-h), mul_nonneg (sub_nonneg.mpr hha) (by linarith : 0 ≤ 3*a+h)]
    have hdiff : a*h/2 * r⁻¹ ≤ v-u := by
      dsimp [v,u]; field_simp; nlinarith [sq_nonneg h]
    have hdiff₀ : 0 ≤ v-u := (by positivity : 0 ≤ a*h/2*r⁻¹).trans hdiff
    have hE : Real.exp (-v) * (v-u) ≤ Real.exp (-u) - Real.exp (-v) := by
      have hprod : Real.exp (-u) = Real.exp (-v) * Real.exp (v-u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hprod]
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-u)) (Real.exp_pos (-v)).le]
    have h1 : e * (a*h/2 * r⁻¹) ≤ Real.exp (-u) - Real.exp (-v) :=
      (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hdiff (by positivity) (Real.exp_pos _).le).trans hE
    have h2 : e ≤ Real.exp (-r) := Real.exp_le_exp.mpr (neg_le_neg hr.2)
    calc A * r⁻¹ = e * (e * (a*h/2 * r⁻¹)) := by dsimp [A]; ring
      _ ≤ Real.exp (-r) * (Real.exp (-u) - Real.exp (-v)) :=
        mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
      _ = f r := by simp [f, criticalDensity, u, v, mul_sub, neg_div]
  have sub : Ioc (a^2) 1 ⊆ Ioi 0 := fun r hr ↦ (by positivity : 0 < a^2).trans hr.1
  have bound : A * (-2 * Real.log a) ≤ ∫ r in Ioi 0, f r := by
    calc _ = ∫ r in Ioc (a^2) 1, A*r⁻¹ := by rw [integral_const_mul, integral_recip_sq_to_one ha ha₁]
      _ ≤ ∫ r in Ioc (a^2) 1, f r := setIntegral_mono_on
            ((integrableOn_recip_sq_to_one ha).const_mul A) (hi.mono_set sub) measurableSet_Ioc hlow
      _ ≤ _ := setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono hnn)
            (ae_of_all _ fun _ hr ↦ sub hr)
  rw [besselKernel_three_halves_sub]
  calc _ = criticalConstant * (A * (-2 * Real.log a)) := by dsimp [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound criticalConstant_pos.le

end RiemannMasullo
