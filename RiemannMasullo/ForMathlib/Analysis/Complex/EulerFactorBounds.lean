module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Individual Euler factors over a single parameter

For a finite family of binomials `1 - aⱼ z ^ fⱼ`, the logarithmic derivative of their
product controls every inverse factor. At a common root the scaled summands have
equal nonzero limits, including when the degrees or the coefficients differ.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Complex

private theorem tendsto_scaled_inv_one_sub_monomial {a z : ℂ} {k : ℕ} (hk : 0 < k) :
    Tendsto (fun w : ℂ ↦ (w - z) * (1 - a * w ^ k)⁻¹) (𝓝[≠] z)
      (𝓝 (if a * z ^ k = 1 then -z / (k : ℂ) else 0)) := by
  by_cases h : a * z ^ k = 1
  · rw [ite_eq_left h]
    have hz : z ≠ 0 := by
      rintro rfl
      simp [zero_pow hk.ne'] at h
    have hkn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have he : -(a * ((k : ℂ) * z ^ (k - 1))) = -(k : ℂ) / z := by
      apply (eq_div_iff hz).mpr
      calc
        _ = -(k : ℂ) * (a * (z ^ (k - 1) * z)) := by ring
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hk, h, mul_one]
    have hd := (hasDerivAt_const z (1 : ℂ)).sub (HasDerivAt.const_mul a (hasDerivAt_pow k z))
    have hs := hd.tendsto_slope
    simp only [slope_fun_def_field, zero_sub, he] at hs
    have hi := hs.inv₀ (show -(k : ℂ) / z ≠ 0 from div_ne_zero (neg_ne_zero.mpr hkn) hz)
    simp [div_eq_mul_inv, mul_comm] at hi ⊢
    simpa only [h] using hi
  · rw [ite_eq_right h]
    have hd : ContinuousAt (fun w : ℂ ↦ (1 - a * w ^ k)⁻¹) z :=
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow _))).inv₀
        (sub_ne_zero.mpr (Ne.symm h))
    simpa using ((continuousAt_id.sub (continuousAt_const (y := z) (x := z))).tendsto.mul hd.tendsto).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)

private theorem exists_bound_eulerFactor_on_isCompact {ι : Type*} (I : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ I, 0 < f i) (a : ι → ℂ) (k : ι) (hk : k ∈ I) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ w ∈ K, ‖(1 - a k * w ^ f k)⁻¹‖ ≤ C *
      (1 + ‖∑ j ∈ I, (f j : ℂ) * (-a j * w ^ f j) * (1 - a j * w ^ f j)⁻¹‖) := by
  classical
  let E (j : ι) (w : ℂ) := (1 - a j * w ^ f j)⁻¹
  let b (j : ι) (w : ℂ) := (f j : ℂ) * (-a j * w ^ f j) * E j w
  let B (w : ℂ) := ∑ j ∈ I, b j w
  change ∃ C > (0 : ℝ), ∀ w ∈ K, ‖E k w‖ ≤ C * (1 + ‖B w‖)
  have loc (z : ℂ) : ∃ C > (0 : ℝ), ∀ᶠ w in 𝓝 z, ‖E k w‖ ≤ C * (1 + ‖B w‖) := by
    by_cases h : a k * z ^ f k = 1
    · have hz : z ≠ 0 := by
        rintro rfl
        simp [zero_pow (hf k hk).ne'] at h
      let J := I.filter fun j ↦ a j * z ^ f j = 1
      have hJ : J.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩⟩
      have hn : (J.card : ℂ) * z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hJ.card_pos.ne') hz
      have hr (j) (hj : j ∈ I) :
          Tendsto (fun w ↦ (w - z) * b j w) (𝓝[≠] z) (𝓝 (if a j * z ^ f j = 1 then z else 0)) := by
        have hp : Continuous (fun w : ℂ ↦ (f j : ℂ) * (-a j * w ^ f j)) := by fun_prop
        have l := (hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).mul
          (tendsto_scaled_inv_one_sub_monomial (a := a j) (z := z) (hf j hj))
        by_cases e : a j * z ^ f j = 1
        · have hfn : (f j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hf j hj).ne'
          simpa [b, E, e, neg_mul, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv, hfn] using l
        · simpa [b, E, e, mul_assoc, mul_left_comm, mul_comm] using l
      have hsum := tendsto_finsetSum I hr
      have hcnt : (∑ j ∈ I, if a j * z ^ f j = 1 then z else 0) = (J.card : ℂ) * z := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hB : Tendsto (fun w ↦ (w - z) * B w) (𝓝[≠] z) (𝓝 ((J.card : ℂ) * z)) := by
        simpa only [B, Finset.mul_sum, hcnt] using hsum
      have hE := tendsto_scaled_inv_one_sub_monomial (a := a k) (z := z) (hf k hk)
      rw [ite_eq_left h] at hE
      have hrat := hE.div hB hn
      let C := ‖(-z / (f k : ℂ)) / ((J.card : ℂ) * z)‖ + 1
      have hC : 0 < C := by dsimp [C]; positivity
      have hnear : ∀ᶠ w in 𝓝[≠] z, ‖E k w‖ ≤ C * (1 + ‖B w‖) := by
        filter_upwards [hrat.norm.eventually_lt_const (show _ < C by dsimp [C]; linarith),
          hB.eventually_ne hn, self_mem_nhdsWithin] with w hw hnw hne
        change w ≠ z at hne
        have hb : B w ≠ 0 := (mul_ne_zero_iff.mp hnw).2
        change ‖((w - z) * E k w) / ((w - z) * B w)‖ < C at hw
        rw [mul_div_mul_left _ _ (sub_ne_zero.mpr hne), norm_div, div_lt_iff₀ (norm_pos_iff.mpr hb)] at hw
        nlinarith [norm_nonneg (B w)]
      refine ⟨max C ‖E k z‖, hC.trans_le (le_max_left ..), ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp hnear] with w hw
      by_cases eq : w = z
      · subst w
        exact (le_max_right C _).trans (le_mul_of_one_le_right (hC.trans_le (le_max_left ..)).le
          (by linarith [norm_nonneg (B z)]))
      · exact (hw eq).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · have hd : ContinuousAt (E k) z :=
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow _))).inv₀
          (sub_ne_zero.mpr (Ne.symm h))
      refine ⟨‖E k z‖ + 1, by positivity, ?_⟩
      filter_upwards [hd.norm.tendsto.eventually_lt_const (show ‖E k z‖ < ‖E k z‖ + 1 by linarith)] with w hw
      exact hw.le.trans (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (B w)]))
  choose C hC hloc using loc
  let U (z : ℂ) := {w | ‖E k w‖ ≤ C z * (1 + ‖B w‖)}
  obtain ⟨T, _, hT⟩ := hK.elim_nhds_subcover U (fun z _ ↦ hloc z)
  have hTpos : 0 < 1 + ∑ z ∈ T, C z :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun z _ ↦ (hC z).le)
  refine ⟨1 + ∑ z ∈ T, C z, hTpos, fun w hw ↦ ?_⟩
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (hT hw)
  apply hwz.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (Finset.single_le_sum (f := C) (fun z _ ↦ (hC z).le) hz).trans (by linarith)

/-- In one variable all local Euler logarithmic derivatives at a common pole
have the same residue after multiplication by their residue degrees. This
controls each factor by the sum on the whole complex plane, with the local
summands set to zero at exact poles. -/
theorem exists_bound_eulerFactor_of_weighted_sum {ι : Type*} (I : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ I, 0 < f i) (a : ι → ℂ) (k : ι) (hk : k ∈ I) :
    let E (j : ι) (w : ℂ) := (1 - a j * w ^ f j)⁻¹
    ∃ C > (0 : ℝ), ∀ w : ℂ, ‖E k w‖ ≤ C *
      (1 + ‖∑ j ∈ I, (f j : ℂ) * (if E j w = 0 then 0 else 1 - E j w)‖) := by
  intro E
  let B (w : ℂ) := ∑ j ∈ I, (f j : ℂ) * (if E j w = 0 then 0 else 1 - E j w)
  change ∃ C > (0 : ℝ), ∀ w : ℂ, ‖E k w‖ ≤ C * (1 + ‖B w‖)
  by_cases h : a k = 0
  · exact ⟨1, zero_lt_one, fun w ↦ by simp [E, h, norm_nonneg]⟩
  let R := max 1 (2 / ‖a k‖)
  obtain ⟨C, hC, hloc⟩ := exists_bound_eulerFactor_on_isCompact I f hf a k hk
    (Metric.closedBall 0 R) (isCompact_closedBall ..)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun w ↦ ?_⟩
  by_cases hw : w ∈ Metric.closedBall 0 R
  · have hrewrite : B w = ∑ j ∈ I, (f j : ℂ) * (-a j * w ^ f j) * (1 - a j * w ^ f j)⁻¹ := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [E]
      split_ifs with e
      · simp [e]
      · have he : 1 - a j * w ^ f j ≠ 0 := fun he ↦ e (by simp [he])
        field_simp
        ring
    rw [hrewrite]
    exact (hloc w hw).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · have hw' : R < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hprod : 2 ≤ ‖a k * w ^ f k‖ := by
      have hw2 := (div_le_iff₀ (norm_pos_iff.mpr h)).mp ((le_max_right _ _).trans hw'.le)
      rw [norm_mul, norm_pow]
      exact (by simpa [mul_comm] using hw2 : 2 ≤ ‖a k‖ * ‖w‖).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ ((le_max_left _ _).trans hw'.le) (hf k hk).ne') (norm_nonneg _))
    have hd := norm_sub_norm_le (a k * w ^ f k) (1 : ℂ)
    rw [norm_one, norm_sub_rev] at hd
    have hv : ‖E k w‖ ≤ 1 := by
      change ‖(1 - a k * w ^ f k)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (by linarith)
    exact hv.trans ((le_max_left 1 C).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_left ..)) (by linarith [norm_nonneg (B w)])))

end Complex
