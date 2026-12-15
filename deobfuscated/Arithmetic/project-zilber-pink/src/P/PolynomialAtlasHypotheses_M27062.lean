module
public import P.ExistsBoundedLocalIdealExpansion_M28492

@[expose] public section

open Polynomial
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
variable {K : Type} [Field K]

abbrev cont_diff_and_polynomial_of_linear_generators : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev exists_universal_support_polynomial (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem transform_linear_factor (c : K) : cont_diff_and_polynomial_of_linear_generators (X - C c) = exists_universal_support_polynomial c := by simp [cont_diff_and_polynomial_of_linear_generators, exists_universal_support_polynomial]
theorem ne_zero_of_norm_le_mul {p : K[X]} (h : p ≠ 0) : cont_diff_and_polynomial_of_linear_generators p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem universal_support_ne_zero (c : K) : exists_universal_support_polynomial c ≠ 0 := transform_linear_factor c ▸ ne_zero_of_norm_le_mul (X_sub_C_ne_zero c)
theorem denom_mul_eq_num (r : RatFunc K) : cont_diff_and_polynomial_of_linear_generators r.denom * r = cont_diff_and_polynomial_of_linear_generators r.num := by
  rw [mul_comm, ← (div_eq_iff (ne_zero_of_norm_le_mul r.denom_ne_zero)).1 (RatFunc.num_div_denom r)]

theorem local_condition_of_polynomial_fraction {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : local_vojta_condition (c : OnePoint K) (cont_diff_and_polynomial_of_linear_generators p / cont_diff_and_polynomial_of_linear_generators q) := by
  obtain ⟨d, hd⟩ := (RatFunc.denom_dvd (q := q) (by rintro rfl; simp at hq)).2 ⟨p, rfl⟩
  exact fun h0 => hq (by rw [hd, eval_mul]; exact mul_eq_zero_of_left h0 _)

theorem regular_at_infinity_iff_nonpositive_degree {r : RatFunc K} : local_vojta_condition OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem local_vojta_mul {s : OnePoint K} {r r' : RatFunc K} (h : local_vojta_condition s r) (h' : local_vojta_condition s r') : local_vojta_condition s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r * r').intDegree ≤ 0
    rcases eq_or_ne r 0 with rfl | hr
    · simp [RatFunc.intDegree_zero]
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp [RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_mul hr hr').trans_le (add_nonpos h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_mul_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem local_vojta_add {s : OnePoint K} {r r' : RatFunc K} (h : local_vojta_condition s r) (h' : local_vojta_condition s r') : local_vojta_condition s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r + r').intDegree ≤ 0
    rcases eq_or_ne r' 0 with rfl | hr'
    · rw [add_zero]; exact h
    rcases eq_or_ne (r + r') 0 with hs | hs
    · simp [hs, RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_add_le hr' hs).trans (max_le h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_add_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem local_vojta_const (s : OnePoint K) (a : K) : local_vojta_condition s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => exact (RatFunc.intDegree_C a).le
  | coe c => exact (show (RatFunc.C a).denom.eval c ≠ 0 by simp [RatFunc.denom_C])

def Pol_101 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | local_vojta_condition s r}
  mul_mem' := local_vojta_mul
  add_mem' := local_vojta_add
  algebraMap_mem' := local_vojta_const s

theorem local_section_valuation_estimate {s : OnePoint K} {r : RatFunc K} : r ∈ Pol_101 s ↔ local_vojta_condition s r := Iff.rfl
theorem polynomial_mem_finite_point_atlas (c : K) (p : K[X]) : cont_diff_and_polynomial_of_linear_generators p ∈ Pol_101 (c : OnePoint K) :=
  show (cont_diff_and_polynomial_of_linear_generators p).denom.eval c ≠ 0 by simp [RatFunc.denom_algebraMap]
theorem linear_factor_mem_finite_place (c c' : K) : exists_universal_support_polynomial c' ∈ Pol_101 (c : OnePoint K) := transform_linear_factor c' ▸ polynomial_mem_finite_point_atlas c _
theorem local_integrality_bound {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : cont_diff_and_polynomial_of_linear_generators p / cont_diff_and_polynomial_of_linear_generators q ∈ Pol_101 (c : OnePoint K) := local_condition_of_polynomial_fraction p hq
theorem inv_mem_of_residue_ne_zero {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (cont_diff_and_polynomial_of_linear_generators q)⁻¹ ∈ Pol_101 (c : OnePoint K) := by simpa using local_integrality_bound 1 hq
theorem linear_factor_zpow_mem (c : K) {a : ℤ} (ha : 0 ≤ a) : exists_universal_support_polynomial c ^ a ∈ Pol_101 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (linear_factor_mem_finite_place c c) a

theorem int_degree_var_zpow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, h]

theorem mem_infty_iff_degree_le (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (cont_diff_and_polynomial_of_linear_generators p / cont_diff_and_polynomial_of_linear_generators q) ∈ Pol_101 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [local_section_valuation_estimate]
  change _ ≤ 0 ↔ _
  rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
      (div_ne_zero (ne_zero_of_norm_le_mul hp) (ne_zero_of_norm_le_mul hq)),
    int_degree_var_zpow, RatFunc.intDegree_div (ne_zero_of_norm_le_mul hp) (ne_zero_of_norm_le_mul hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem linear_generators_mem_chart_at_infinity (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (cont_diff_and_polynomial_of_linear_generators p / cont_diff_and_polynomial_of_linear_generators q) ∈ Pol_101 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact (mem_infty_iff_degree_le a hp hq).2 h
theorem nonpositive_power_mem_at_infinity {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ Pol_101 (OnePoint.infty : OnePoint K) :=
  local_section_valuation_estimate.2 (show (RatFunc.X ^ a : RatFunc K).intDegree ≤ 0 by rw [int_degree_var_zpow]; exact ha)

theorem polynomial_dvd_of_rational_factor {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ Pol_101 (c : OnePoint K))
    (h : cont_diff_and_polynomial_of_linear_generators p = exists_universal_support_polynomial c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hd : r.denom.eval c ≠ 0 := local_section_valuation_estimate.1 hr
  have key : cont_diff_and_polynomial_of_linear_generators (p * r.denom) = cont_diff_and_polynomial_of_linear_generators ((X - C c) ^ j * r.num) := by
    simp only [map_mul, map_pow, transform_linear_factor, h, ← denom_mul_eq_num]
    ring
  have hdvd : (X - C c) ^ j ∣ p * r.denom :=
    ⟨r.num, IsFractionRing.injective K[X] (RatFunc K) key⟩
  have hcop : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left
  exact hcop.dvd_of_dvd_mul_right hdvd

theorem coeff_zero_of_higher_divisibility {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc := congrArg (fun q => q.comp (X + C c)) hg
  simp only [sum_comp, smul_comp, pow_comp, sub_comp, X_comp, C_comp, mul_comp,
    add_sub_cancel_right] at hc
  have := X_pow_dvd_iff.1 ⟨_, hc⟩ j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section coprime_plane_polynomial_conditions
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def univariate_auxiliary_polynomial : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem auxiliary_polynomial_monic : (univariate_auxiliary_polynomial b n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem auxiliary_polynomial_ne_zero_1 : univariate_auxiliary_polynomial b n ≠ 0 := (auxiliary_polynomial_monic b n).ne_zero
theorem nat_degree_auxiliary_polynomial : (univariate_auxiliary_polynomial b n).natDegree = ∑ v, n v := by
  rw [univariate_auxiliary_polynomial, natDegree_prod_of_monic (h := fun _ _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]
variable {b}
theorem auxiliary_eval_ne_zero {s : K} (hs : ∀ v, s ≠ b v) : (univariate_auxiliary_polynomial b n).eval s ≠ 0 := by
  rw [univariate_auxiliary_polynomial, eval_prod, Finset.prod_ne_zero_iff]
  exact fun v _ => by simpa [eval_pow] using pow_ne_zero (n v) (sub_ne_zero.2 (hs v))
theorem exists_factorization_exact_multiplicity (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ univariate_auxiliary_polynomial b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_,
    (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 fun e => Finset.ne_of_mem_erase hw (hb e).symm)
end coprime_plane_polynomial_conditions

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
