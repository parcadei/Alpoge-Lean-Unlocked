import P.CardCommonZerosLeOfNotDvd_M61888

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable [Pol_100]

namespace ConstantTuplePolynomials

theorem derivation_finset_prod_zero : derivation_finset_prod 0 = 0 := by simp [derivation_finset_prod]

theorem log_product_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    derivation_finset_prod (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have h_lt_297 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have exh_100 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : derivation_finset_prod (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem regular_level_log_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (hL : CountingScaleBounds ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ Pol_100.sz k ∧ 2 / (Pol_100.sz k : ℝ) ≤ assemble_modular_levels k / k ∧ assemble_modular_levels k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((chart_repr_eventually_eq_comp (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ assemble_modular_levels k / k * Pol_100.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have prime_measure_eq_4 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : assemble_modular_levels k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold assemble_modular_levels; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_loc_19667 : 24 * (k:ℝ) ^ 3 ≤ Pol_100.sz k := by exact_mod_cast (show 24 * k ^ 3 ≤ Pol_100.sz k by have := Pol_100.exi_138 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem exists_polynomial_circuit_coefficients {t R J : ℝ} (blo_104 : 0 ≤ J) (ht : 1 / R ≤ t) : derivation_finset_prod 0 ≤ (t - 1 / R) * J := by
  rw [derivation_finset_prod_zero]; exact mul_nonneg (by linarith) blo_104

theorem determinant_equations_of_local_bounds {a τ t e R J : ℝ} (blo_104 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) blo_104
  linarith

theorem exists_adjoin_generator_smul_sq {a t R J : ℝ} (ht : t = 1) (blo_104 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 blo_104
  nlinarith

theorem twice_le_adjusted_product {a t R J : ℝ} (ht : t = 1) (blo_104 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 blo_104
  nlinarith

theorem le_sub_inv_mul_of_margin {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (h_loc_14141 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) h_loc_14141 hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem le_one_sub_inv_mul {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (h_loc_14141 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have h_lt_205 : 0 < R := by linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left h_loc_16021 h_lt_205 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem dependent_of_analytic_membership {Q J : ℝ} (blo_104 : 0 ≤ J) : Q * derivation_finset_prod 0 ≤ J := by rw [derivation_finset_prod_zero, mul_zero]; exact blo_104

theorem exists_bounded_homogeneous_matrix {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (blo_104 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem valuation_le_of_power_ratio_mem {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (blo_104 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_lt_205 : 0 < R := by linarith
  have h_loc_16021 : 0 ≤ J := by nlinarith
  have h_lt_518 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_lt_518 h_lt_205]; nlinarith
  have h_loc_21736 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 h_loc_16021
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have abv_100 : Q * R ≤ J := by nlinarith
  nlinarith

end ConstantTuplePolynomials

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
