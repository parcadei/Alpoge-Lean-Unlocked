module

public import P.ShiftedQuotientCoeffApply_M79036
public import P.LocalDegreeQuadraticEstimate_M13931
public import P.PrimeIndexBounds_M15021

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomialReduction

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def single_variable_substitution (m i : ℕ) (v : Fin k) : Matrix (Fin i) (Fin (2 * F.local_pair_relation) × Fin k) ℤ :=
  Matrix.of fun j p => if p.2 = v ∧ (p.1 : ℕ) = j + m then 1 else 0

theorem constant_column_matrix_mul {m i : ℕ} (hmi : m + i = 2 * F.local_pair_relation) (v : Fin k) :
    rectangular_polynomial_matrix ((Polynomial.X : ℤ[X]) ^ m) i (2 * F.local_pair_relation) * single_variable_substitution F m i v =
      complexity_select_option ℤ (fun r : Fin (2 * F.local_pair_relation) => (r, v)) * local_block_matrix F m := by
  ext r p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, rectangular_polynomial_matrix, single_variable_substitution, complexity_select_option, local_block_matrix, Matrix.of_apply, Matrix.diagonal_apply, ← pow_add,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : (r : ℕ) < m + i := by have := r.2; omega
  by_cases h : m ≤ (r : ℕ)
  · rw [Finset.sum_eq_single ⟨(r : ℕ) - m, by omega⟩]
    · simp only [Fin.val_mk, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (exfalso; tauto) | skip
      all_goals omega
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      rw [if_neg (by omega)]

theorem substitution_matrix_eq (b : ℕ) {m i : ℕ} (hmi : m + i = 2 * F.local_pair_relation) (v : Fin k) :
    rectangular_polynomial_matrix (((F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b *
        (trunc ℤ b i * single_variable_substitution F m i v) =
      Matrix.of fun j p => integer_block_matrix F b m (j, v) p := by
  have polynomial_criterion_of_level_bounds : trunc ℤ b i * single_variable_substitution F m i v =
      Matrix.of fun (a : Fin b) (p : Fin (2 * F.local_pair_relation) × Fin k) => if p.2 = v ∧ (p.1 : ℕ) = a + m then 1 else 0 := by
    ext a p
    obtain ⟨j', v'⟩ := p
    simp only [Matrix.mul_apply, trunc, single_variable_substitution, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hj' : (j' : ℕ) < m + i := by have := j'.2; omega
    by_cases ha : (a : ℕ) < i
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h'
        exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [if_neg]
        omega
      · intro j _
        rw [if_neg (by omega)]
  rw [polynomial_criterion_of_level_bounds]
  ext j p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, rectangular_polynomial_matrix, integer_block_matrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hc : v' = v ∧ m ≤ (j' : ℕ)
  · obtain ⟨rfl, hm⟩ := hc
    rw [if_pos ⟨by simp, hm⟩]
    by_cases hb : (j' : ℕ) - m < b
    · rw [Finset.sum_eq_single ⟨(j' : ℕ) - m, hb⟩]
      · simp only [Fin.val_mk]
        rw [if_pos ⟨by simp, by omega⟩, show i = 2 * F.local_pair_relation - m by omega]
      · intro a _ ha
        rw [if_neg]
        intro h'
        exact ha (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        have := j.2
        omega
      · intro a _
        rw [if_neg]
        intro h'
        have := a.2
        omega
  · rw [Finset.sum_eq_zero, if_neg]
    · intro h'
      exact hc ⟨h'.1.symm, h'.2⟩
    · intro a _
      rw [if_neg]
      intro h'
      exact hc ⟨h'.1, by omega⟩

theorem cast_int_matrix_trunc (b i : ℕ) : cast_int_matrix ℚ (trunc ℤ b i) = trunc ℚ b i := by
  ext a j
  simp only [cast_int_matrix, trunc, Matrix.map_apply]
  split_ifs <;> simp

theorem cast_int_selection_matrix {ι κ : Type} [DecidableEq ι] (f : κ → ι) : cast_int_matrix ℚ (complexity_select_option ℤ f) = complexity_select_option ℚ f := by
  ext a j
  simp only [cast_int_matrix, complexity_select_option, Matrix.map_apply]
  split_ifs <;> simp

theorem cast_int_matrix_monomial_coefficients (m i e : ℕ) :
    cast_int_matrix ℚ (rectangular_polynomial_matrix ((Polynomial.X : ℤ[X]) ^ m) i e) = rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ m) i e := by
  rw [show (Polynomial.X : ℚ[X]) ^ m = ((Polynomial.X : ℤ[X]) ^ m).map (Int.castRingHom ℚ) by simp,
    ← weighted_atlas_transform.map_polynomial_coefficient_matrix]
  rfl

theorem model_pair_intersection_bound (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation)
    {B : ℕ → SaturatedSiegelFamilyData A.M} (hB : Antitone B) (hfin : ∀ i, (B i).polynomial_measure_principle) {t : ℕ} (ht : t < 2 * F.local_pair_relation / b) :
    (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (local_pair_block_matrix F (t * b)) ⊥).map (integer_block_matrix F b (t * b)) ≤
      F.prime_polynomial_subspace ℓ (B (2 * F.local_pair_relation - t * b)) b (2 * F.local_pair_relation - t * b) := by
  have hm : t * b + b ≤ 2 * F.local_pair_relation := by
    have h1 : t + 1 ≤ 2 * F.local_pair_relation / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.local_pair_relation / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.local_pair_relation := Nat.div_mul_le_self _ _
  have hmi : t * b + (2 * F.local_pair_relation - t * b) = 2 * F.local_pair_relation := by omega
  have h_integrable_31 : 2 * F.local_pair_relation - (2 * F.local_pair_relation - t * b) = t * b := by omega
  have h_loc_9611 : 2 * F.local_pair_relation - t * b ∈ pair_prime_index_set F.local_pair_relation b := by
    unfold pair_prime_index_set
    rw [Finset.mem_image]
    refine ⟨2 * F.local_pair_relation / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_mul, Nat.div_mul_cancel h_mem_1178]
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have h_loc_23988 : local_block_matrix F (t * b) = 1 - local_pair_block_matrix F (t * b) := by
    unfold local_block_matrix local_pair_block_matrix
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨c, hc, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  have hc1 : c ∈ (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B)).1 := int_102.Sub.le_iff_pointwise.1 inf_le_left hc
  have hc0 := int_102.Sub.mem_matrix_preimage_iff.1 (int_102.Sub.le_iff_pointwise.1 inf_le_right hc)
  simp only [int_102.Sub.bot_val, Submodule.mem_bot] at hc0
  have h_loc_13721 : arithmeticAction_1 (A.pl ℓ).T.W (local_block_matrix F (t * b)) c = c := by
    rw [h_loc_23988, matrix_action_sub, one_matrix_action, hc0, sub_zero]
  unfold IntegralNodeData.prime_polynomial_subspace
  rw [int_102.Sub.mem_weighted_product_iff]
  intro v
  rw [int_102.Sub.variable_pow_eq_sum_iff_map]
  set i := 2 * F.local_pair_relation - t * b with hi
  set d := arithmeticAction_1 (A.pl ℓ).T.W (single_variable_substitution F (t * b) i v) c with h_arg_11332
  have aeval_factorization : (F.model_pair_submodule b B).map (cast_int_matrix ℚ (complexity_select_option ℤ fun r : Fin (2 * F.local_pair_relation) => (r, v))) ≤ F.model_pair_subobject b B v := by
    rw [cast_int_selection_matrix, int_102.Sub.le_iff_pointwise]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := int_102.Sub.mem_map_reindex_iff.1 hx
    exact (int_102.Sub.mem_weighted_product_iff.1 hz) v
  have hd : d ∈ (A.disjoint_average_norm_dist_bounds ℓ ((F.model_pair_subobject b B v).exi_108 (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation)))).1 := by
    have e1 := A.local_lattice_map_eq_inf ℓ (rectangular_polynomial_matrix ((Polynomial.X : ℤ[X]) ^ (t * b)) i (2 * F.local_pair_relation)) ⊤ (F.model_pair_subobject b B v)
    rw [top_inf_eq, cast_int_matrix_monomial_coefficients] at e1
    rw [h_integrable_31, e1, int_102.Sub.inf_val]
    refine ⟨?_, ?_⟩
    · have h1 : d ∈ ((A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B)).map (single_variable_substitution F (t * b) i v)).1 := int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨c, hc1, rfl⟩
      exact int_102.Sub.le_iff_pointwise.1 ((A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone le_top)) h1
    · apply int_102.Sub.mem_matrix_preimage_iff.2
      rw [h_arg_11332, ← matrix_mul_action_eq_comp_apply, constant_column_matrix_mul F hmi v, matrix_mul_action_eq_comp_apply, h_loc_13721]
      have h2 : arithmeticAction_1 (A.pl ℓ).T.W (complexity_select_option ℤ fun r : Fin (2 * F.local_pair_relation) => (r, v)) c ∈
          ((A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B)).map (complexity_select_option ℤ fun r : Fin (2 * F.local_pair_relation) => (r, v))).1 :=
        int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨c, hc1, rfl⟩
      exact int_102.Sub.le_iff_pointwise.1 ((A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone aeval_factorization)) h2
  refine ⟨arithmeticAction_1 (A.pl ℓ).T.W (trunc ℤ b i) d, ?_, ?_⟩
  · have h3 : arithmeticAction_1 (A.pl ℓ).T.W (trunc ℤ b i) d ∈ ((A.disjoint_average_norm_dist_bounds ℓ ((F.model_pair_subobject b B v).exi_108
        (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation)))).map (trunc ℤ b i)).1 :=
      int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨d, hd, rfl⟩
    have h4 := A.local_subspace_map ℓ (trunc ℤ b i)
      ((F.model_pair_subobject b B v).exi_108 (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation)))
    rw [cast_int_matrix_trunc, IntegralNodeData.model_pair_monomial_map F hb h_mem_1178 hB hfin v h_loc_9611] at h4
    exact int_102.Sub.le_iff_pointwise.1 h4 h3
  · rw [h_arg_11332, ← matrix_mul_action_eq_comp_apply, ← matrix_mul_action_eq_comp_apply, Matrix.mul_assoc, substitution_matrix_eq F b hmi v]
    funext j
    simp only [binary_map_apply_eq_sum, Matrix.of_apply]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomialReduction
