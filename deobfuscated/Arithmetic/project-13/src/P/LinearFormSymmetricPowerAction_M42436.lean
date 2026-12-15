import P.PrimeConditionOverNumberFields_M35333
import P.FiniteArithmeticCondition_M13222
import P.HasAnalyticBound_M56708
import P.OnePointFactorNeZero_M86677
import P.PrimeIdealExtensionStep_M57646

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace bounded_integer_labels_data_nonempty

theorem det_prime_extension_step (N : ℤ) : (PrimeResidues_4.prime_ideal_extension_step N).det = 1 := by
  simp [PrimeResidues_4.prime_ideal_extension_step, Matrix.det_fin_two_of]

theorem extension_matrix_size_le {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    valued_linear_size (PrimeResidues_4.prime_ideal_extension_step N) ≤ H := by
  unfold valued_linear_size
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [PrimeResidues_4.prime_ideal_extension_step]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem cast_extension_entries_ne {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => cast_int_matrix F (PrimeResidues_4.prime_ideal_extension_step (N v)) 0 0 * cast_int_matrix F
        (PrimeResidues_4.prime_ideal_extension_step (N w)) 0 1 ≠
      cast_int_matrix F (PrimeResidues_4.prime_ideal_extension_step (N v)) 0 1 * cast_int_matrix F (PrimeResidues_4.prime_ideal_extension_step (N w)) 0 0 := by
  intro v w hvw h
  simp [PrimeResidues_4.prime_ideal_extension_step, cast_int_matrix] at h
  exact hvw (hN h).symm

end bounded_integer_labels_data_nonempty

open bounded_integer_labels_data_nonempty in
theorem number_field_matrix_result : bounded_integer_labels_data_nonempty := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => cast_int_matrix A.F (PrimeResidues_4.prime_ideal_extension_step (N v))
                  det := fun v => by rw [← Int.cast_det, det_prime_extension_step, Int.cast_one]; exact one_ne_zero
                  exists_uniform_weight_relation := cast_extension_entries_ne hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  exists_factorial_unit_threshold_of_std := fun v => PrimeResidues_4.prime_ideal_extension_step (N v)
                  cast := fun _ => rfl
                  one := fun v => det_prime_extension_step (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => extension_matrix_size_le (hle v) hH }
           exists_factorial_unit_threshold_of_std := fun _ => rfl
           scaled_pair_sum := fun _ => rfl
           range := fun _ => rfl
           bounded_weight_decomposition := rfl
           inj := hN
           le := hle }⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace finite_place_set_condition

theorem mem_unit_interval_iff_ceil_eq_1 {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem masked_interval_indicator_formula (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : A.F × A.F} (hp : E.uniform_polynomial_criterion p) (a : ℝ) :
    A.finrank_adjoin_le_card_of_galois_labels ((E.exi_113 p).step a) = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      (Set.Ioc ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - 1) (E.arithmetic_compatibility_of_three_comparisons - j)).indicator
        (fun _ => A.finrank_adjoin_le_card_of_galois_labels ((E.map_111 (j + 1)).map (binary_monomial_row p (j + 1)))) a := by
  rw [E.step_eq_map_binary_monomial hp]
  simp only [Set.indicator_apply, mem_unit_interval_iff_ceil_eq_1]
  have hidx : E.exists_common_coordinate_indexing a = ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.exists_common_coordinate_indexing a = e at hidx ⊢
  by_cases h1 : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), int_102.Sub.sub_eq_of_is_empty (E.map_111 0) ⊥,
        int_102.Sub.map_bot_1,
      A.degree_bound_of_coordinates_mem]
  by_cases h2 : ⌈a⌉ ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.binary_monomial_map_eq_top hp (by omega), A.degree_top_1]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]

end finite_place_set_condition

open finite_place_set_condition in
theorem finite_place_set_spec : finite_place_set_condition := by
  intro A k E p hp
  rw [MaskedCoefficientBounds.D, funext (masked_interval_indicator_formula A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem finite_index_statement : degree_eq_zero_fin_empty := by
  intro A S
  rw [int_102.Sub.sub_eq_of_is_empty S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.sum_index_submodule ⊥ ⊥ (int_102.GeneratedSublattice.bot _) (int_102.GeneratedSublattice.bot _), int_102.Sub.sum_index_submodule_bot]
  have h_le_562 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (int_102.GeneratedSublattice.bot _), int_102.Sub.map_bot_1]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform Polynomial

namespace has_prime_divisor

variable {K : Type} [Field K]

def split_first_coord (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem reindex_split_inverse_mul (e : ℕ) : reindexing_matrix K (split_first_coord e).symm * reindexing_matrix K
    (split_first_coord e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexing_matrix, Matrix.one_apply, eq_comm]

theorem reindexing_matrix_mul_symm (e : ℕ) : reindexing_matrix K (split_first_coord e) * reindexing_matrix K
    (split_first_coord e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexing_matrix, Matrix.one_apply, eq_comm]

theorem matrix_eq_binary_monomial_row (e : ℕ) :
    cast_int_matrix K (left_projection_matrix Unit (Fin e)) * reindexing_matrix K (split_first_coord e) = binary_monomial_row ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, left_projection_matrix, reindexing_matrix, split_first_coord, binary_monomial_row, cast_int_matrix]

theorem map_matrix_eq_linear_form_matrix (e : ℕ) :
    reindexing_matrix K (split_first_coord e).symm * cast_int_matrix K (inr_matrix Unit (Fin e)) = linear_form_mul_matrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inr_matrix, reindexing_matrix, split_first_coord, linear_form_mul_matrix, cast_int_matrix, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem symmetric_power_translation_apply (a : K) (n : ℕ) (i j : Fin n) :
    symmetric_power_matrix (two_by_two_matrix a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symmetric_power_matrix, matrix_row_polynomial, two_by_two_matrix]

theorem symmetric_power_mul_neg_eq_one (a : K) (n : ℕ) :
    symmetric_power_matrix (two_by_two_matrix a) n * symmetric_power_matrix (two_by_two_matrix (-a)) n = 1 := by
  rw [← symmetric_power_matrix_mul, ← symmetric_power_matrix_one n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_matrix]

theorem symmetric_power_neg_translation_mul (a : K) (n : ℕ) :
    symmetric_power_matrix (two_by_two_matrix (-a)) n * symmetric_power_matrix (two_by_two_matrix a) n = 1 := by
  simpa using symmetric_power_mul_neg_eq_one (-a) n

theorem linear_form_symmetric_power_action (a : K) (e : ℕ) :
    symmetric_power_matrix (two_by_two_matrix a) (e + 1) * linear_form_mul_matrix (1 : K) 0 e = linear_form_mul_matrix 1 a e * symmetric_power_matrix (two_by_two_matrix a) e := by
  ext i j
  have exists_weighted_homogeneous_monic_relation : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symmetric_power_matrix (two_by_two_matrix a) (e + 1) * linear_form_mul_matrix (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [symmetric_power_translation_apply, linear_form_mul_matrix]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [linear_form_mul_matrix, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) exists_weighted_homogeneous_monic_relation, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [symmetric_power_translation_apply, affine_matrix_eq_coeff_matrix, rectangular_polynomial_matrix, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end has_prime_divisor

open has_prime_divisor

theorem exists_prime_divisor : has_prime_divisor := by
  intro A k E s hs e
  have hσ : ∀ n, integer_matrix_to_field (symmetric_power_matrix (two_by_two_matrix s) n) = symmetric_power_matrix (two_by_two_matrix (s : A.F)) n := by
    intro n
    rw [integer_matrix_to_field, map_symmetric_power_matrix]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [two_by_two_matrix]
  have h_loc_16197 : ∀ n, A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 n) :=
      fun n => (E.generated_polynomial_filtrations (fun v => (E.fin v).2) n n).2
  have h_loc_20579 : A.B.toNormalizedMeasureAction.GeneratedSublattice (unimodular_atlas_subspace E s (e + 1)) := int_102.GeneratedSublattice.map _ (h_loc_16197 _)
  have h_loc_17604 : A.B.toNormalizedMeasureAction.GeneratedSublattice ((unimodular_atlas_subspace E s (e + 1)).map (reindexing_matrix A.F (split_first_coord e))) :=
    int_102.GeneratedSublattice.map _ h_loc_20579
  have h_loc_11894 := A.dg.cut _ h_loc_17604
  have twisted_real_part_cosine_bound := A.dg.reindex (split_first_coord e) _ h_loc_20579
  have h_loc_6126 : 0 ≤ A.B.local_component_lifting (left_projection_matrix Unit (Fin e))
      ((unimodular_atlas_subspace E s (e + 1)).map (reindexing_matrix A.F (split_first_coord e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h_loc_19495 : ((unimodular_atlas_subspace E s (e + 1)).map (reindexing_matrix A.F (split_first_coord e))).map
      (cast_int_matrix A.F (left_projection_matrix Unit (Fin e))) =
      (E.map_111 (e + 1)).map (binary_monomial_row ((s : A.F), 1) (e + 1)) := by
    rw [unimodular_atlas_subspace, hσ, int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, matrix_eq_binary_monomial_row, binary_monomial_row_mul_symmetric_power]
    simp [two_by_two_matrix]
  have hoff : E.uniform_polynomial_criterion (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have exists_chain_preimage : ((unimodular_atlas_subspace E s (e + 1)).map (reindexing_matrix A.F (split_first_coord e))).exi_108
      (cast_int_matrix A.F (inr_matrix Unit (Fin e))) =
      unimodular_atlas_subspace E s e := by
    rw [int_102.Sub.map_eq_comap_of_inverse_2 (reindexing_matrix_mul_symm e) (reindex_split_inverse_mul e), int_102.Sub.matrix_pullback_comp,
      map_matrix_eq_linear_form_matrix, unimodular_atlas_subspace, unimodular_atlas_subspace, hσ, hσ,
      int_102.Sub.map_eq_comap_of_inverse_2 (symmetric_power_mul_neg_eq_one _ _) (symmetric_power_neg_translation_mul _ _),
      int_102.Sub.map_eq_comap_of_inverse_2 (symmetric_power_mul_neg_eq_one _ _) (symmetric_power_neg_translation_mul _ _),
      int_102.Sub.matrix_pullback_comp, linear_form_symmetric_power_action, ← int_102.Sub.matrix_pullback_comp, weighted_atlas_transform.Data_1.pullback_degree_filtration_eq _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [twisted_real_part_cosine_bound, h_loc_19495, exists_chain_preimage, hcard] at h_loc_11894
  unfold MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace is_split_prime

variable {F : Type} [Field F] [NumberField F]

theorem shear_mul_neg {R : Type} [CommRing R] (s : R) : two_by_two_matrix s * two_by_two_matrix (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_matrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem symmetric_power_shear_injective {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symmetric_power_matrix (two_by_two_matrix s) e).mulVec := by
  have h : symmetric_power_matrix (two_by_two_matrix (-s)) e * symmetric_power_matrix (two_by_two_matrix s) e = 1 := by
    rw [← symmetric_power_matrix_mul, shear_mul_neg, symmetric_power_matrix_one]
  intro v w hvw
  have := congrArg (symmetric_power_matrix (two_by_two_matrix (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem house_pow_mul_nat_le (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem symmetric_power_entry_bound (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    lie_hom_of_commutator (symmetric_power_matrix (two_by_two_matrix s) e k i) ≤ e * (Real.log 2 + lie_hom_of_commutator s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have h_loc_576 : symmetric_power_matrix (two_by_two_matrix s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    IntegralMatrices.triangular_action_entry s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have ten_101 : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((symmetric_power_matrix (two_by_two_matrix s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [h_loc_576]
    refine (house_pow_mul_nat_le s _ _ _).trans ?_
    exact mul_le_mul hch ten_101 (pow_nonneg (house_nonneg _) _) (by positivity)
  have exh_100 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at exh_100
  unfold lie_hom_of_commutator
  rw [← hm]
  linarith

end is_split_prime

theorem split_prime_property : is_split_prime := by
  intro A s e S hS
  have h := A.dg.generated_sublattice_map_bound (symmetric_power_matrix (two_by_two_matrix s) e) S (e * (Real.log 2 + lie_hom_of_commutator s)) hS
    (is_split_prime.symmetric_power_shear_injective s e) (is_split_prime.symmetric_power_entry_bound s e)
  rwa [Fintype.card_fin] at h

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace matrix_map_degree_bound

theorem left_projection_eq_from_cols (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    cast_int_matrix K (left_projection_matrix ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [left_projection_matrix, Matrix.one_apply, eq_comm]

theorem mul_log_two_le_integral_bound_1 (m : ℕ) : m * Real.log 2 ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [scaled_observable_preserves_invariant_tensors]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end matrix_map_degree_bound

open matrix_map_degree_bound in
theorem matrix_map_degree_bound_holds : matrix_map_degree_bound := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := PrimeMatrixMethods.lattice_product_comparison (cast_int_matrix A.F t) Λ
  have hX : A.B.toNormalizedMeasureAction.GeneratedSublattice X :=
    int_102.GeneratedSublattice.inf (int_102.GeneratedSublattice.sum_index_submodule (int_102.GeneratedSublattice.top ι) hΛ) (int_102.GeneratedSublattice.comap _ (int_102.GeneratedSublattice.bot κ))
  have cut := A.dg.cut X hX
  have is_unit_of_matrix_base_change : X.map (cast_int_matrix A.F (left_projection_matrix ι κ)) = Λ.exi_108 (cast_int_matrix A.F t) := by
    rw [left_projection_eq_from_cols]; exact PrimeMatrixMethods.map_lattice_product_fst _ _
  have hbot : A.dg.deg (X.exi_108 (cast_int_matrix A.F (inr_matrix ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (int_102.GeneratedSublattice.comap _ hX)
  have h_loc_6126 : 0 ≤ A.B.local_component_lifting (left_projection_matrix ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have exists_homogeneous_specialization := mul_log_two_le_integral_bound_1 (Fintype.card ι + Fintype.card κ)
  rw [is_unit_of_matrix_base_change, Fintype.card_sum] at cut
  push_cast at exists_homogeneous_specialization cut
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end
