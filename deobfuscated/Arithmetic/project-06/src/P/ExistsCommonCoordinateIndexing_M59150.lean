module

public import P.PolynomialExpressionBoundMapOfMonomial_M22454

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrixAction
open int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} {q : ℕ}

abbrev sum_nat_abs_coeff_le (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem lt_residue_count_iff {r : ℕ} (hr : r < q) {e j : ℕ} : j < sum_nat_abs_coeff_le q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem antitone_sum_additivity {r : ℕ} (hr : r < q) (e : ℕ) : sum_nat_abs_coeff_le q r (e + q) = sum_nat_abs_coeff_le q r e + 1 := by
  rw [sum_nat_abs_coeff_le, sum_nat_abs_coeff_le, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem product_coordinate_bounds {r : ℕ} (hr : r < q) (m : ℕ) : sum_nat_abs_coeff_le q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (lt_residue_count_iff hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def exists_common_coordinate_indexing (e : ℕ) (r : Fin q) (j : Fin (sum_nat_abs_coeff_le q r e)) : Fin e := ⟨q * j + r, (lt_residue_count_iff r.2).1 j.2⟩

theorem common_coordinate_indexing_injective (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (sum_nat_abs_coeff_le q r e) => exists_common_coordinate_indexing e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (lt_residue_count_iff (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem sum_exp_sub_telescope (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, sum_nat_abs_coeff_le q r e = e := by
  simpa using Fintype.card_of_bijective (common_coordinate_indexing_injective hq e)

theorem residue_count_succ (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → sum_nat_abs_coeff_le q r e = e / q ∧ sum_nat_abs_coeff_le q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → sum_nat_abs_coeff_le q r (e + 1) = sum_nat_abs_coeff_le q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (lt_residue_count_iff (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [lt_residue_count_iff r.2, lt_residue_count_iff r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem pull_eq_reindexed_family (a : Inv_100 M) (e : ℕ) : a.pull q e = assemble_subobjects (exists_common_coordinate_indexing e) fun r : Fin q => a (sum_nat_abs_coeff_le q r e) := by
  refine iInf_congr fun r => congrArg (exi_108 · _) ?_
  ext j i
  simp [exists_independent_subfamily_span_eq, complexity_select_option, exists_common_coordinate_indexing, Fin.ext_iff]

theorem pull_multiplier_eq_sum (hq : 0 < q) (a : Inv_100 M) (e : ℕ) : eta_100 (a.pull q e) = ∑ r : Fin q, eta_100 (a (sum_nat_abs_coeff_le q r e)) := by
  rw [pull_eq_reindexed_family, product_measure_eq_sum (common_coordinate_indexing_injective hq e)]

theorem map_pull_le_pull_1 (hq : 0 < q) {a a' : Inv_100 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (sum_nat_abs_coeff_le q r e)).map (t.submatrix (exists_common_coordinate_indexing e' r') (exists_common_coordinate_indexing e r)) ≤ a' (sum_nat_abs_coeff_le q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pull_eq_reindexed_family, pull_eq_reindexed_family]
  exact map_le_assemble_subobjects _ fun r' => map_assemble_le (common_coordinate_indexing_injective hq e) (h r')

theorem coeff_mul_expand {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu wed_100 => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, wed_100]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']

theorem coefficient_submatrix_of_expand {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (exists_independent_test_columns f n).submatrix (exists_common_coordinate_indexing n r) id = P.coeff r • exists_independent_test_columns u (sum_nat_abs_coeff_le q r n) := by
  ext i j
  exact (congrArg (coeff · _) (h j)).trans (coeff_mul_expand hP (u j) i r.2)

theorem coefficient_matrix_monomial_blocks (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (rectangular_polynomial_matrix (X ^ k : K[X]) e e').submatrix (exists_common_coordinate_indexing e' r') (exists_common_coordinate_indexing e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • rectangular_polynomial_matrix (X ^ ((k + r) / q)) (sum_nat_abs_coeff_le q r e) (sum_nat_abs_coeff_le q r' e') := by
  refine coefficient_submatrix_of_expand (f := fun j => X ^ k * X ^ (exists_common_coordinate_indexing e r j : ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [exists_common_coordinate_indexing, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem coefficient_matrix_block_entry (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (rectangular_polynomial_matrix (expand K q u) e e').submatrix (exists_common_coordinate_indexing e' r') (exists_common_coordinate_indexing e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • rectangular_polynomial_matrix u (sum_nat_abs_coeff_le q r e) (sum_nat_abs_coeff_le q r' e') := by
  refine coefficient_submatrix_of_expand (f := fun j => expand K q u * X ^ (exists_common_coordinate_indexing e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [exists_common_coordinate_indexing, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : Inv_100 M}

theorem map_pull_monomial_le (hq : 0 < q) (h : a.divisor_degree_bound) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (rectangular_polynomial_matrix (X ^ k) e e') ≤ a.pull q e' := by
  refine map_pull_le_pull_1 hq fun r' r => ?_
  rw [coefficient_matrix_monomial_blocks hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine map_polynomial_le_of_map_variable_le h fun j hj => (lt_residue_count_iff r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [lt_residue_count_iff r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, map_zero_matrix]
    exact bot_le

theorem divisor_degree_bound_pull (hq : 0 < q) (h : a.divisor_degree_bound) : (a.pull q).divisor_degree_bound := fun α β e => by
  have : linear_form_mul_matrix α β e = α • rectangular_polynomial_matrix (X ^ 1) e (e + 1) + β • rectangular_polynomial_matrix (X ^ 0) e (e + 1) := by
    ext i j
    simp [affine_matrix_eq_coeff_matrix, rectangular_polynomial_matrix, add_mul, mul_assoc]
  rw [this]
  exact (map_add_le_sup _ _ _).trans (sup_le
    ((map_smul_le _ _ _).trans (map_pull_monomial_le hq h (by omega)))
    ((map_smul_le _ _ _).trans (map_pull_monomial_le hq h (by omega))))

theorem expanded_coefficient_matrix_bound (hq : 0 < q) {u : K[X]} (h : PolynomialComapCompatibility a u 1) (e : ℕ) :
    (a.pull q (e + q)).exi_108 (rectangular_polynomial_matrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [pull_eq_reindexed_family] at hx ⊢
  refine (mem_coordinate_pullback_iff _).2 fun r => ?_
  rw [← h.comap_eq _ _ (antitone_sum_additivity r.2 e)]
  have hr : arithmeticAction_1 M.W ((rectangular_polynomial_matrix (expand K q u) e (e + q)).submatrix (exists_common_coordinate_indexing _ r) id) x ∈ (a _).1 :=
    (mem_coordinate_pullback_iff _).1 (mem_matrix_preimage_iff.1 hx) r
  rw [matrix_action_eq_sum_submatrix (common_coordinate_indexing_injective hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [coefficient_matrix_block_entry] using hr
  · simp [coefficient_matrix_block_entry, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem affine_pow_eq_expand (Λ : ThresholdIndexedPath K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.residue_field_map_factorization_1, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.residue_field_map_factorization_1, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem map_pair_ne_zero (Λ : ThresholdIndexedPath K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem pull_is_saturated (Λ : ThresholdIndexedPath K) (h : a.IsSaturated_1) : (a.pull Λ.q).IsSaturated_1 := fun α β e h₀ => by
  have hmul := divisor_degree_bound_pull Λ.q_pos (divisor_degree_bound_of_saturated h)
  refine le_antisymm ?_ (map_le_iff_le_comap_2.1 (hmul α β e))
  refine le_trans ?_ (expanded_coefficient_matrix_bound Λ.q_pos (PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials h (map_pair_ne_zero Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := nat_degree_linear_factor_le_one α β
  rw [← affine_pow_eq_expand, ← pow_sub_one_mul hq.ne', ← polynomial_coefficient_matrix_mul _ (e' := e + 1) (by omega), ← matrix_pullback_comp, affine_matrix_eq_coeff_matrix]
  refine monotone_setoid_comap _ (map_le_iff_le_comap_2.1 (map_polynomial_le_of_map_variable_le hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
