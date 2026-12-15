import P.PrimeConditionOverNumberFields_M35333
import P.EventuallyPrimeBound_M62650

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def local_tuple_weight (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def number_field_prime_decomposition_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y : A.M.F) (R : ℕ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.finrank_adjoin_le_card_of_galois_labels (y.step i)

def unimodular_tuple_degree_lower_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ), e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1 → 1 ≤ E.arithmetic_compatibility_of_three_comparisons →
    ∑ v, -A.D (E.z v) - 300 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ A.dg.deg (E.map_111 e)

def number_field_prime_hypothesis : Prop :=
  ∀ (A : MaskedCoefficientBounds) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toNormalizedMeasureAction.GeneratedSublattice S →
    A.dg.deg S + A.B.local_component_lifting (PolynomialMatrixMethods.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).exi_108 (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 e))) +
        A.dg.deg (S.map (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 e))) + 2 * scaled_observable_preserves_invariant_tensors (e + 1)

def standard_map_degree_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toNormalizedMeasureAction.GeneratedSublattice S →
    A.dg.deg (S.map (cast_int_matrix A.F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e))) ≤ A.dg.deg S + 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1)

def successor_degree_estimate : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k), E.uniform_polynomial_criterion (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.map_111 e) - A.dg.deg (E.map_111 (e + 1)) + A.finrank_adjoin_le_card_of_galois_labels ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) +
        4 * scaled_observable_preserves_invariant_tensors (2 * e + 2)

def prime_log_weight_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k), E.uniform_polynomial_criterion (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, local_tuple_weight A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.exi_113 (0, 1)) + 400 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace standard_map_degree_bound
universe u

def coordinate_automorphism (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem cast_shift_matrix_identity (F : Type) [Field F] (e : ℕ) :
    reindexing_matrix F (coordinate_automorphism e) * cast_int_matrix F (inr_matrix (Fin 1) (Fin e)) = cast_int_matrix F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e) := by
  ext k j
  simp [Matrix.mul_apply, reindexing_matrix, inr_matrix, weighted_atlas_transform.linear_form_mul_matrix, coordinate_automorphism]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem inclusion_transpose_mul_self (F : Type) [Field F] (e : ℕ) :
    (cast_int_matrix F (inr_matrix (Fin 1) (Fin e))).transpose * cast_int_matrix F (inr_matrix (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inr_matrix, Matrix.one_apply, eq_comm]

theorem pullback_image_of_left_inverse {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).exi_108 t = A := by
  rw [int_102.Sub.inf_comap_map_eq_sup]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).exi_108 t = (((⊥ : M.Sub κ).exi_108 t).map t).map s := by
        rw [int_102.Sub.ring_map_comp_compatible, h, int_102.Sub.map_one_1]
    _ ≤ (⊥ : M.Sub κ).map s := int_102.Sub.map_monomial_1 s ((int_102.Sub.map_comap_galois_connection t).l_u_le ⊥)
    _ = ⊥ := int_102.Sub.map_bot_1 s

theorem log_card_integral_bound (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, scaled_observable_preserves_invariant_tensors]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end standard_map_degree_bound

open standard_map_degree_bound in
theorem standard_map_degree_estimate : standard_map_degree_bound := by
  intro A e S hS
  have hY : A.B.toNormalizedMeasureAction.GeneratedSublattice (S.map (cast_int_matrix A.F (inr_matrix (Fin 1) (Fin e)))) := int_102.GeneratedSublattice.map _ hS
  have hX : S.map (cast_int_matrix A.F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e)) =
      (S.map (cast_int_matrix A.F (inr_matrix (Fin 1) (Fin e)))).map (reindexing_matrix A.F (coordinate_automorphism e)) := by
    rw [int_102.Sub.ring_map_comp_compatible, cast_shift_matrix_identity]
  have cut := A.dg.cut _ hY
  rw [pullback_image_of_left_inverse (inclusion_transpose_mul_self A.F e)] at cut
  have left := A.dg.nonpos _ (int_102.GeneratedSublattice.map (cast_int_matrix A.F (left_projection_matrix (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.local_component_lifting (left_projection_matrix (Fin 1) (Fin e)) (S.map (cast_int_matrix A.F (inr_matrix (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := log_card_integral_bound e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace successor_degree_estimate

theorem generated_sublattice_of_unimodular (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem eval_zero_eq_binary_monomial_row (F : Type) [Field F] (e : ℕ) : cast_int_matrix F (PolynomialMatrixMethods.ev 0 e) =
    binary_monomial_row ((0 : F), 1) e := by
  ext k i
  simp [binary_monomial_row]

theorem linear_form_identity_matrix (F : Type) [Field F] (e : ℕ) : cast_int_matrix F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e) = linear_form_mul_matrix (1 : F) 0 e := by
  ext i j
  simp [linear_form_mul_matrix]

theorem cast_integer_matrix_map (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (e : ℕ) :
    E.map_111 (e + 1) ⊓ (⊥ : A.M.Sub Unit).exi_108 (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 (e + 1))) =
      (E.map_111 e).map (cast_int_matrix A.F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e)) := by
  have off : E.uniform_polynomial_criterion (0, -1) := ⟨by simp, fun v => by simpa [Data_1.polynomial_expression_bound_map_of_monomials] using h₀.2 v⟩
  rw [eval_zero_eq_binary_monomial_row, linear_form_identity_matrix, binary_monomial_bound_of_ne_zero (by simp), neg_zero, ← E.pullback_degree_filtration_eq off e,
      int_102.Sub.map_inf_preimage_eq,
    inf_comm]

theorem exceptional_step_bound (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (e : ℕ) :
    (E.map_111 (e + 1)).map (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 (e + 1))) =
        (E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e) := by
  have hidx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e) = e + 1 := by
    show ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - e⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - e := by
      rw [show (E.arithmetic_compatibility_of_three_comparisons : ℝ) - e = (((E.arithmetic_compatibility_of_three_comparisons : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_eq_map_binary_monomial h₀, hidx, eval_zero_eq_binary_monomial_row]

end successor_degree_estimate

open successor_degree_estimate in
theorem successor_degree_estimate_of_standard : ∀ (_ : number_field_prime_hypothesis) (_ : standard_map_degree_bound), successor_degree_estimate := by
  intro h_loc_13674 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal * Real.log ℓ ≤
      A.B.local_component_lifting (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (PolynomialMatrixMethods.ev 0 (e + 1)) _
        (generated_sublattice_of_unimodular A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := h_loc_13674 A _ (generated_sublattice_of_unimodular A E (e + 1))
  have h₂ := hMul A _ (generated_sublattice_of_unimodular A E e)
  rw [cast_integer_matrix_map A E h₀, exceptional_step_bound A E h₀] at h₁
  have h₄ : scaled_observable_preserves_invariant_tensors (e + 1 + 1) ≤ scaled_observable_preserves_invariant_tensors (2 * e + 2) := integral_bound_mono_1 (by omega)
  have h₅ : scaled_observable_preserves_invariant_tensors (2 * e + 1) ≤ scaled_observable_preserves_invariant_tensors (2 * e + 2) := integral_bound_mono_1 (by omega)
  unfold MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace prime_log_weight_bound
variable {A : MaskedCoefficientBounds} {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

theorem generated_sublattice_of_unimodular (e : ℕ) : A.B.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem weight_parity_transform (h₀ : E.uniform_polynomial_criterion (0, 1)) : A.type_a_weight_parity_condition (E.exi_113 (0, 1)) := by
  rw [← E.fiber_value_eq_of_criterion h₀]
  refine ⟨(E.finite_range_level_models.image (·.exi_113 (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [weighted_atlas_transform.Data_1.binary_monomial_pushforward, E.fiber_eq_map_binary_monomial_1 _ h₀.1]
  exact int_102.GeneratedSublattice.map _ (E.generated_polynomial_filtrations (fun v => (E.fin v).2) _ _).1

theorem integral_filtration_at_infty (h₀ : E.uniform_polynomial_criterion (0, 1)) : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) E.arithmetic_compatibility_of_three_comparisons :=
  E.fiber_value_eq_of_criterion h₀ ▸ E.integral_filtration_at_infty h₀.1

theorem one_le_height_3 (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.exists_factorial_unit_threshold_of_std v = 0 := by
    ext i j
    have : (E.exists_factorial_unit_threshold_of_std v i j).natAbs ≤ valued_linear_size (E.exists_factorial_unit_threshold_of_std v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem sum_log_bounds_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * scaled_observable_preserves_invariant_tensors (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_le_7456 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_le_7456
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [scaled_observable_preserves_invariant_tensors]
  push_cast at this ⊢
  linarith

theorem sum_shifted_steps_eq_sum_integer_steps (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.finrank_adjoin_le_card_of_galois_labels (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.finrank_adjoin_le_card_of_galois_labels (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end prime_log_weight_bound

open prime_log_weight_bound in
theorem finite_number_field_estimate_1 (h_loc_22189 : successor_degree_estimate) (h_loc_3106 : unimodular_tuple_degree_lower_bound) (h_loc_2605 : number_field_prime_decomposition_condition) :
    prime_log_weight_bound := by
  intro A k E h₀ s
  have hD := h_loc_2605 A _ E.arithmetic_compatibility_of_three_comparisons (weight_parity_transform E h₀) (integral_filtration_at_infty E h₀)
  have lhs : ∑ ℓ ∈ s, local_tuple_weight A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      ∑ ℓ ∈ s, (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal * Real.log ℓ := by
    simp only [local_tuple_weight, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.degree_nonneg_of_rank_zero (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with hR | hR
  · have hlo_133 : A.D (E.exi_113 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hlo_133, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
        ∑ ℓ ∈ s, (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.map_111 e) - A.dg.deg (E.map_111 (e + 1))) + A.finrank_adjoin_le_card_of_galois_labels
              ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) +
            4 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons) := fun e he => by
      have step := h_loc_22189 A E h₀ s e
      have height_margin_inequality : scaled_observable_preserves_invariant_tensors (2 * e + 2) ≤ scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons) :=
          integral_bound_mono_1 (by have := Finset.mem_range.1 he; omega)
      linarith
    have valuation_sub_le_of_successive_bounds : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (A.dg.deg (E.map_111 e) - A.dg.deg (E.map_111 (e + 1))) =
        A.dg.deg (E.map_111 0) - A.dg.deg (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.finrank_adjoin_le_card_of_galois_labels ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) =
        -A.D (E.exi_113 (0, 1)) := by
      rw [sum_shifted_steps_eq_sum_integer_steps, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, valuation_sub_le_of_successive_bounds, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have recursive_weight_bound := h_loc_3106 A E (2 * E.arithmetic_compatibility_of_three_comparisons) (by omega) hR
    rw [Finset.sum_neg_distrib] at recursive_weight_bound
    have top := A.dg.nonpos _ (generated_sublattice_of_unimodular E 0)
    have hH := one_le_height_3 E hR
    have height_margin_inequality := sum_log_bounds_le hR hH
    have exh_100 : 0 ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := mul_nonneg (by positivity) exh_100
    nlinarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def number_field_prime_splitting_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.uniform_polynomial_criterion (0, 1) → u ≠ 0 →
    E.uniform_polynomial_criterion ((u : A.F), 1) → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.model_at_level e).matrix_action_weight 1 z R - z.mul_volume_ball_le_lintegral_of_circle_average * E.lie_representation_of_adjoint_generation e) -
        2 * R * (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 e) (E.map_111 e)).toReal ≤
      A.B.local_subspace_mass ℓ ((E.map_111 e).map (cast_int_matrix A.F (PolynomialMatrixMethods.ev u e)))
          ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))

def padic_tuple_weight_lower_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.uniform_polynomial_criterion (0, 1) → u ≠ 0 →
    E.uniform_polynomial_criterion ((u : A.F), 1) → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration z R →
    padicValInt ℓ u * ((E.h A.paired_integrals_eq_diagonal).matrix_action_weight 1 z R - z.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) - 2 * R *
        local_tuple_weight A E ℓ ≤
      (A.exi_101 ℓ).b (E.exi_113 ((u : A.F), 1)) ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def number_field_prime_condition_3 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (s : A.F) (j : ℕ), 2 ≤ k → E.uniform_polynomial_criterion (s, 1) →
    E.map_111 (j + 1) ≤ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin (j + 1) =>
      (E.exi_113 (s, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - (i : ℕ) * k)).map (weighted_atlas_transform.symmetric_power_matrix !![1, -s; 0, 1] (j + 1))

def has_density_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) (s u : A.Pol_101) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.uniform_polynomial_criterion (0, 1) → E.uniform_polynomial_criterion ((s : A.F), 1) →
    (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)))
      (A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 ((s : A.F), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.exi_101 ℓ).T.o) ≤
      A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end
