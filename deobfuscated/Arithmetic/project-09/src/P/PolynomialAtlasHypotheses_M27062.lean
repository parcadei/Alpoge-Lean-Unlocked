module

public import P.ExistsBoundedLocalIdealExpansion_M28492

@[expose] public section

open Polynomial
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
variable {K : Type} [Field K]

abbrev cont_diff_and_polynomial_of_linear_generators : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev exists_universal_support_polynomial (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem transform_linear_factor (c : K) : cont_diff_and_polynomial_of_linear_generators (X - C c) = exists_universal_support_polynomial c := by simp
theorem ne_zero_of_norm_le_mul {p : K[X]} (h : p ≠ 0) : cont_diff_and_polynomial_of_linear_generators p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem universal_support_ne_zero (c : K) : exists_universal_support_polynomial c ≠ 0 := transform_linear_factor c ▸ ne_zero_of_norm_le_mul (X_sub_C_ne_zero c)
theorem denom_mul_eq_num (r : RatFunc K) : cont_diff_and_polynomial_of_linear_generators r.denom * r = cont_diff_and_polynomial_of_linear_generators r.num := by
  have h := ne_zero_of_norm_le_mul r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem local_condition_of_polynomial_fraction {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : local_vojta_condition (c : OnePoint K) (cont_diff_and_polynomial_of_linear_generators p / cont_diff_and_polynomial_of_linear_generators q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem regular_at_infinity_iff_nonpositive_degree {r : RatFunc K} : local_vojta_condition OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem local_vojta_mul {s : OnePoint K} {r r' : RatFunc K} (h : local_vojta_condition s r) (h' : local_vojta_condition s r') : local_vojta_condition s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [regular_at_infinity_iff_nonpositive_degree] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem local_vojta_add {s : OnePoint K} {r r' : RatFunc K} (h : local_vojta_condition s r) (h' : local_vojta_condition s r') : local_vojta_condition s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [regular_at_infinity_iff_nonpositive_degree] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le hr' h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem local_vojta_const (s : OnePoint K) (a : K) : local_vojta_condition s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [regular_at_infinity_iff_nonpositive_degree]
  | coe c => simp [local_vojta_condition]

def Pol_101 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | local_vojta_condition s r}
  mul_mem' := local_vojta_mul
  add_mem' := local_vojta_add
  algebraMap_mem' := local_vojta_const s

theorem local_section_valuation_estimate {s : OnePoint K} {r : RatFunc K} : r ∈ Pol_101 s ↔ local_vojta_condition s r := Iff.rfl
theorem polynomial_mem_finite_point_atlas (c : K) (p : K[X]) : cont_diff_and_polynomial_of_linear_generators p ∈ Pol_101 (c : OnePoint K) := by simp [local_section_valuation_estimate, local_vojta_condition]
theorem linear_factor_mem_finite_place (c c' : K) : exists_universal_support_polynomial c' ∈ Pol_101 (c : OnePoint K) := transform_linear_factor c' ▸ polynomial_mem_finite_point_atlas c _
theorem local_integrality_bound {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : cont_diff_and_polynomial_of_linear_generators p / cont_diff_and_polynomial_of_linear_generators q ∈ Pol_101 (c : OnePoint K) :=
  local_condition_of_polynomial_fraction p hq
theorem inv_mem_of_residue_ne_zero {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (cont_diff_and_polynomial_of_linear_generators q)⁻¹ ∈ Pol_101 (c : OnePoint K) := by
  simpa using local_integrality_bound 1 hq
theorem linear_factor_zpow_mem (c : K) {a : ℤ} (ha : 0 ≤ a) : exists_universal_support_polynomial c ^ a ∈ Pol_101 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (linear_factor_mem_finite_place c c) a

theorem int_degree_var_zpow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem mem_infty_iff_degree_le (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (cont_diff_and_polynomial_of_linear_generators p / cont_diff_and_polynomial_of_linear_generators q) ∈ Pol_101 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [local_section_valuation_estimate, regular_at_infinity_iff_nonpositive_degree, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (ne_zero_of_norm_le_mul hp) (ne_zero_of_norm_le_mul hq)), RatFunc.intDegree_div (ne_zero_of_norm_le_mul hp) (ne_zero_of_norm_le_mul hq),
    int_degree_var_zpow, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem linear_generators_mem_chart_at_infinity (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (cont_diff_and_polynomial_of_linear_generators p / cont_diff_and_polynomial_of_linear_generators q) ∈ Pol_101 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (mem_infty_iff_degree_le a hp hq).2 h
theorem nonpositive_power_mem_at_infinity {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ Pol_101 (OnePoint.infty : OnePoint K) := by
  rwa [local_section_valuation_estimate, regular_at_infinity_iff_nonpositive_degree, int_degree_var_zpow]

theorem polynomial_dvd_of_rational_factor {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ Pol_101 (c : OnePoint K))
    (h : cont_diff_and_polynomial_of_linear_generators p = exists_universal_support_polynomial c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, transform_linear_factor, h, ← denom_mul_eq_num r]
  ring

theorem coeff_zero_of_higher_divisibility {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section coprime_plane_polynomial_conditions
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def univariate_auxiliary_polynomial : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem auxiliary_polynomial_monic : (univariate_auxiliary_polynomial b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem auxiliary_polynomial_ne_zero_1 : univariate_auxiliary_polynomial b n ≠ 0 := (auxiliary_polynomial_monic b n).ne_zero
theorem nat_degree_auxiliary_polynomial : (univariate_auxiliary_polynomial b n).natDegree = ∑ v, n v := by
  rw [univariate_auxiliary_polynomial, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem auxiliary_eval_ne_zero {s : K} (hs : ∀ v, s ≠ b v) : (univariate_auxiliary_polynomial b n).eval s ≠ 0 := by
  rw [univariate_auxiliary_polynomial, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem exists_factorization_exact_multiplicity (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ univariate_auxiliary_polynomial b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end coprime_plane_polynomial_conditions

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
