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

private theorem mul_add_eq_iff_of_lt {j j' r r' : ℕ} (hr : r < q) (hr' : r' < q) :
    q * j + r = q * j' + r' ↔ j = j' ∧ r = r' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hq : 0 < q := by omega
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr', add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem lt_residue_count_iff {r : ℕ} (hr : r < q) {e j : ℕ} : j < sum_nat_abs_coeff_le q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, sum_nat_abs_coeff_le, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul, mul_comm j]
  generalize q * j = m
  omega

theorem antitone_sum_additivity {r : ℕ} (hr : r < q) (e : ℕ) : sum_nat_abs_coeff_le q r (e + q) = sum_nat_abs_coeff_le q r e + 1 := by
  rw [sum_nat_abs_coeff_le, sum_nat_abs_coeff_le, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem product_coordinate_bounds {r : ℕ} (hr : r < q) (m : ℕ) : sum_nat_abs_coeff_le q r (q * m) = m := by
  rw [sum_nat_abs_coeff_le, show q * m + q - 1 - r =
      (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

def exists_common_coordinate_indexing (e : ℕ) (r : Fin q) (j : Fin (sum_nat_abs_coeff_le q r e)) : Fin e := ⟨q * j + r, (lt_residue_count_iff r.2).1 j.2⟩

theorem common_coordinate_indexing_injective (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (sum_nat_abs_coeff_le q r e) => exists_common_coordinate_indexing e p.1 p.2 := by
  refine ⟨fun ⟨r, j⟩ ⟨r', j'⟩ h => ?_, fun i => ?_⟩
  · obtain ⟨hj, hr⟩ := (mul_add_eq_iff_of_lt r.2 r'.2).1 (congrArg Fin.val h)
    obtain rfl : r = r' := Fin.ext hr
    obtain rfl : j = j' := Fin.ext hj
    rfl
  · have hi : q * (i / q) + i % q < e := by rw [Nat.div_add_mod]; exact i.2
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (lt_residue_count_iff (Nat.mod_lt _ hq)).2 hi⟩⟩,
        Fin.ext (Nat.div_add_mod _ _)⟩

theorem sum_exp_sub_telescope (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, sum_nat_abs_coeff_le q r e = e := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ (common_coordinate_indexing_injective hq e))

private theorem coeff_nat_abs_sum_eq_of_support_subset {r n : ℕ} (hr : r < q) (e : ℕ) (h : ∀ j, j < n ↔ q * j + r < e) : sum_nat_abs_coeff_le
    q r e = n :=
  le_antisymm (not_lt.1 fun hc => lt_irrefl n ((h n).2 ((lt_residue_count_iff hr).1 hc)))
    (not_lt.1 fun hc => lt_irrefl _ ((lt_residue_count_iff hr).2 ((h _).1 hc)))

theorem residue_count_succ (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → sum_nat_abs_coeff_le q r e = e / q ∧ sum_nat_abs_coeff_le q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → sum_nat_abs_coeff_le q r (e + 1) = sum_nat_abs_coeff_le q r e) := by
  have hd := Nat.div_add_mod e q
  have hm := Nat.mod_lt e hq
  refine ⟨fun h => ?_, fun h => coeff_nat_abs_sum_eq_of_support_subset r.2 _ fun j => ?_⟩
  · subst h
    refine ⟨coeff_nat_abs_sum_eq_of_support_subset hm e fun j => ?_, coeff_nat_abs_sum_eq_of_support_subset hm (e + 1) fun j => ?_⟩ <;>
      constructor <;> intro hj <;> nlinarith
  · rw [lt_residue_count_iff r.2]
    refine ⟨fun hj => by omega, fun hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hj
    · have hr : (r : ℕ) = e % q := by rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact absurd (Fin.ext hr) h

theorem pull_eq_reindexed_family (a : Inv_100 M) (e : ℕ) : a.pull q e = assemble_subobjects (exists_common_coordinate_indexing e) fun r : Fin q =>
    a (sum_nat_abs_coeff_le q r e) := by
  unfold Inv_100.pull assemble_subobjects
  congr 1
  funext r
  congr 1
  ext j i
  simp only [exists_independent_subfamily_span_eq, complexity_select_option, exists_common_coordinate_indexing]
  by_cases h : (i : ℕ) = q * j + r <;> simp [h, Fin.ext_iff]

theorem pull_multiplier_eq_sum (hq : 0 < q) (a : Inv_100 M) (e : ℕ) : eta_100 (a.pull q e) = ∑ r : Fin q,
    eta_100 (a (sum_nat_abs_coeff_le q r e)) := by
  rw [pull_eq_reindexed_family, product_measure_eq_sum (common_coordinate_indexing_injective hq e)]

theorem map_pull_le_pull_1 (hq : 0 < q) {a a' : Inv_100 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (sum_nat_abs_coeff_le q r e)).map (t.submatrix (exists_common_coordinate_indexing e' r') (exists_common_coordinate_indexing e r)) ≤
        a' (sum_nat_abs_coeff_le q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pull_eq_reindexed_family, pull_eq_reindexed_family]
  exact map_le_assemble_subobjects _ fun r' => map_assemble_le (common_coordinate_indexing_injective hq e) fun r => h r' r

theorem coeff_mul_expand {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  have hq : 0 < q := by omega
  rw [coeff_mul, Finset.sum_eq_single (r, q * j)]
  · rw [mul_comm q j, coeff_expand_mul hq]
  · rintro ⟨b, c⟩ hbc eva_108
    replace hbc : b + c = q * j + r := by simpa using hbc
    by_cases hb : b < q
    · rw [coeff_expand hq]
      split_ifs with hd
      · obtain ⟨d, rfl⟩ := hd
        obtain ⟨h1, h2⟩ := (mul_add_eq_iff_of_lt (j := d) (j' := j) hb hr).1 (by omega)
        exact absurd (by rw [h1, h2]) eva_108
      · exact mul_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    simp [add_comm] at h

theorem coefficient_submatrix_of_expand {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q)
    (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (exists_independent_test_columns f n).submatrix (exists_common_coordinate_indexing n r) id = P.coeff r • exists_independent_test_columns u (sum_nat_abs_coeff_le q r n) := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, exists_independent_test_columns, exists_common_coordinate_indexing, id, h]
  exact coeff_mul_expand hP _ _ r.2

theorem coefficient_matrix_monomial_blocks (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (rectangular_polynomial_matrix (X ^ k : K[X]) e e').submatrix (exists_common_coordinate_indexing e' r') (exists_common_coordinate_indexing e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • rectangular_polynomial_matrix (X ^ ((k + r) / q)) (sum_nat_abs_coeff_le q r e)
          (sum_nat_abs_coeff_le q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, rectangular_polynomial_matrix, exists_common_coordinate_indexing]
  have hd := Nat.div_add_mod (k + r) q
  rw [show (X ^ k * X ^ (q * (j : ℕ) + r) : K[X]) =
      X ^ ((k + r) % q) * expand K q (X ^ ((k + r) / q) * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, _root_.map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add]
    congr 1; omega]
  exact coeff_mul_expand (by rw [natDegree_X_pow]; exact Nat.mod_lt _ hq) _ _ r'.2

theorem coefficient_matrix_block_entry (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (rectangular_polynomial_matrix (expand K q u) e e').submatrix (exists_common_coordinate_indexing e' r') (exists_common_coordinate_indexing e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • rectangular_polynomial_matrix u (sum_nat_abs_coeff_le q r e) (sum_nat_abs_coeff_le q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, rectangular_polynomial_matrix, exists_common_coordinate_indexing]
  rw [show expand K q u * X ^ (q * (j : ℕ) + r) = X ^ (r : ℕ) * expand K q (u * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]; ring]
  exact coeff_mul_expand (by rw [natDegree_X_pow]; exact r.2) _ _ r'.2

variable {a : Inv_100 M}

theorem map_pull_monomial_le (hq : 0 < q) (h : a.divisor_degree_bound) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (rectangular_polynomial_matrix (X ^ k) e e') ≤ a.pull q e' := by
  refine map_pull_le_pull_1 hq fun r' r => ?_
  rw [coefficient_matrix_monomial_blocks hq, coeff_X_pow]
  split_ifs with ht
  · rw [one_smul]
    refine map_polynomial_le_of_map_variable_le h fun j hj => ?_
    rw [natDegree_X_pow]
    refine (lt_residue_count_iff r'.2).2 ?_
    have h1 := (lt_residue_count_iff r.2).1 hj
    have hd := Nat.div_add_mod (k + r) q
    rw [ht, mul_add]
    omega
  · rw [zero_smul]
    refine subobject_le_iff.2 fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := variable_pow_eq_sum_iff_map.1 hx
    rw [zero_matrix_action]
    exact zero_mem _

theorem divisor_degree_bound_pull (hq : 0 < q) (h : a.divisor_degree_bound) : (a.pull q).divisor_degree_bound := by
  intro α β e
  have hs : linear_form_mul_matrix α β e = α • rectangular_polynomial_matrix (X ^ 1 : K[X]) e (e + 1) + β • rectangular_polynomial_matrix (X ^ 0 : K[X]) e
      (e + 1) := by
    ext i j
    simp only [linear_form_mul_matrix, rectangular_polynomial_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← pow_add,
        coeff_X_pow]
    split_ifs <;> simp_all <;> omega
  rw [hs]
  refine (map_add_le_sup _ _ _).trans (sup_le ?_ ?_) <;>
    exact (map_smul_le _ _ _).trans (map_pull_monomial_le hq h (by omega))

theorem expanded_coefficient_matrix_bound (hq : 0 < q) {u : K[X]} (h : PolynomialComapCompatibility a u 1) (e : ℕ) :
    (a.pull q (e + q)).exi_108 (rectangular_polynomial_matrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  rw [pull_eq_reindexed_family, pull_eq_reindexed_family]
  refine subobject_le_iff.2 fun x hx => (mem_coordinate_pullback_iff _).2 fun r => ?_
  have hx' := (mem_coordinate_pullback_iff _).1 (mem_matrix_preimage_iff.1 hx) r
  show x ∘ exists_common_coordinate_indexing e r ∈ (a (sum_nat_abs_coeff_le q r e)).1
  rw [← h.comap_eq _ _ (antitone_sum_additivity r.2 e), mem_matrix_preimage_iff]
  convert hx' using 1
  rw [show arithmeticAction_1 M.W (rectangular_polynomial_matrix (expand K q u) e (e + q)) x ∘ exists_common_coordinate_indexing (e + q) r =
      arithmeticAction_1 M.W ((rectangular_polynomial_matrix (expand K q u) e (e + q)).submatrix (exists_common_coordinate_indexing (e + q) r) id) x from rfl,
    matrix_action_eq_sum_submatrix (common_coordinate_indexing_injective hq e), Finset.sum_eq_single r]
  · rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, coefficient_matrix_block_entry,
      coeff_X_pow]
    simp
  · intro r'' _ eva_108
    have hr : (r : ℕ) ≠ r'' := fun h => eva_108 (Fin.ext h.symm)
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, coefficient_matrix_block_entry,
        coeff_X_pow]
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem affine_pow_eq_expand (Λ : ThresholdIndexedPath K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.residue_field_map_factorization_1, Λ.q_pos.ne']
  have hφ : Λ.φ α ≠ 0 := (map_ne_zero Λ.φ).2 hα
  have h1 : α * (-β / α) = -β := by field_simp
  have h2 : Λ.φ α * (-Λ.φ β / Λ.φ α) = -Λ.φ β := by field_simp
  rw [show C α * X + C β = C α * (X - C (-β / α))
      by rw [mul_sub, ← C_mul, h1, C_neg, sub_neg_eq_add],
    mul_pow, Λ.poly, ← C_pow, ← Λ.residue_field_map_factorization_1 α]
  simp only [map_add, map_mul, expand_C, expand_X, map_div₀, map_neg]
  rw [mul_sub, ← C_mul, h2, C_neg, sub_neg_eq_add]

theorem map_pair_ne_zero (Λ : ThresholdIndexedPath K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem pull_is_saturated (Λ : ThresholdIndexedPath K) (h : a.IsSaturated_1) : (a.pull Λ.q).IsSaturated_1 := by
  intro α β e hαβ
  have hq := Λ.q_pos
  have hm : (a.pull Λ.q).divisor_degree_bound := divisor_degree_bound_pull hq (divisor_degree_bound_of_saturated h)
  refine le_antisymm ?_ (map_le_iff_le_comap_1.1 (hm α β e))
  have hl := nat_degree_linear_factor_le_one α β
  have hT : rectangular_polynomial_matrix ((C α * X + C β) ^ (Λ.q - 1)) (e + 1) (e + Λ.q) * linear_form_mul_matrix α β e =
      rectangular_polynomial_matrix (expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β))) e (e + Λ.q) := by
    rw [affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul (p := C α * X + C β) _ (by omega),
        pow_sub_one_mul hq.ne', affine_pow_eq_expand]
  refine le_trans ?_ (expanded_coefficient_matrix_bound hq (PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials h (map_pair_ne_zero Λ hαβ)) e)
  rw [← hT, ← matrix_pullback_comp]
  refine monotone_setoid_comap _ (map_le_iff_le_comap_1.1 (map_polynomial_le_of_map_variable_le hm fun j hj => ?_))
  have := natDegree_pow_le_of_le (Λ.q - 1) hl
  omega

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
