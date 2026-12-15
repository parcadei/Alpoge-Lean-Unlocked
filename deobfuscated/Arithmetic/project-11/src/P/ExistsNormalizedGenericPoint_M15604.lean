import P.SharpAbcAllDegrees_M33178
import P.ExistsHomogeneousSubstitution_M51451

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open MvPolynomial PolynomialDegree_2

private abbrev rational_polynomial_data {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  {i // aeval a (ξ i) ≠ 0}

private abbrev pol_104 {d N : ℕ} (r : ℕ) (a : Fin d → ℚ)
    (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ rational_polynomial_data a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation Y b s r a)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if padic_coordinate_eval S i = 0 then 1 else 0

private def exists_uniform_model_threshold (i : Fin r) : MvPolynomial (Fin s ⊕ pol_104 r a ξ) ℤ :=
  X (.inr (.inl i)) - C (shift S i)

private def jet_coordinate_polynomial (i : Fin r) : MvPolynomial (Fin s ⊕ pol_104 r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * exists_uniform_model_threshold S ξ i ^ k

private def affine_linear_polynomial (l : Fin d) : MvPolynomial (Fin s ⊕ pol_104 r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * exists_uniform_model_threshold S ξ i

private def presentation_relation (c : ℕ) : pol_104 r a ξ → MvPolynomial (Fin s ⊕ pol_104 r a ξ) ℤ
  | .inl i => jet_coordinate_polynomial S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (affine_linear_polynomial S ξ)
                       (PolynomialDegree_2.exists_homogeneous_substitution S.scale c (ξ k.1))

private def exi_109 : Fin s ⊕ pol_104 r a ξ → ℚ
  | .inl j => S.exists_embedding_tensor_retraction j
  | .inr (.inl i) => padic_coordinate_eval S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def tangent_1 (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ pol_104 r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * shadow_coefficient S w j l

private def finsum_over_fiber_eq_base_add_ite (i : Fin r) : ℚ := (S.eqn i).sum fun k P =>
    aeval S.exists_embedding_tensor_retraction P * (k * padic_coordinate_eval S i ^ (k - 1))

private theorem fiber_sum_eq_coordinate (i : Fin r) :
    finsum_over_fiber_eq_base_add_ite S i = (S.eqn i).derivative.eval₂ (aeval S.exists_embedding_tensor_retraction).toRingHom (padic_coordinate_eval S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, finsum_over_fiber_eq_base_add_ite,
      Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem exists_rational_mul_eq (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

private theorem generic_point_eval_eq_padic_coordinate (i : Fin r) : aeval (exi_109 S ξ) (exists_uniform_model_threshold S ξ i) = padic_coordinate_eval S i := by
  simp [exists_uniform_model_threshold, exi_109]

private theorem aeval_generic_point_rename_inl (P : MvPolynomial (Fin s) ℤ) :
    aeval (exi_109 S ξ) (rename Sum.inl P) = aeval S.exists_embedding_tensor_retraction P := by
  rw [aeval_rename]
  rfl

private theorem aeval_generic_point_affine_linear (l : Fin d) : aeval (exi_109 S ξ) (affine_linear_polynomial S ξ l) = S.scale * a l := by
  rw [← exists_rational_mul_eq S l, Fintype.sum_sum_type]
  simp only [affine_linear_polynomial, map_add, map_sum, map_mul, map_intCast, aeval_X, generic_point_eval_eq_padic_coordinate,
    eq_intCast, exi_109, IntegralPolynomialModel.RationalShadowApproximation.exists_embedding_tensor_retraction, padic_coordinate_eval, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem generic_point_annihilates_equation (i : Fin r) : aeval (exi_109 S ξ) (jet_coordinate_polynomial S ξ i) = 0 := by
  have h := (S.equation_spec i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [jet_coordinate_polynomial, Polynomial.sum_def, map_sum, map_mul, map_pow, aeval_generic_point_rename_inl,
      generic_point_eval_eq_padic_coordinate]
  exact h

private theorem padic_directional_derivative_formula (v : Fin s ⊕ pol_104 r a ξ → ℚ) (i : Fin r) :
    eval_polynomial_direction (exi_109 S ξ) v (jet_coordinate_polynomial S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.exists_embedding_tensor_retraction (pderiv l P) * v (.inl l)) * padic_coordinate_eval S
        i ^ k) + finsum_over_fiber_eq_base_add_ite S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      eval_polynomial_direction (exi_109 S ξ) v (rename Sum.inl P) = ∑ l,
          aeval S.exists_embedding_tensor_retraction (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m =>
        (X (Sum.inl m) : MvPolynomial (Fin s ⊕ pol_104 r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => exi_109 S ξ (Sum.inl m)) = S.exists_embedding_tensor_retraction := funext fun _ => rfl
    rw [directional_derivative_substitution]
    simp only [aeval_X, eval_direction_variable, hp]
  have hs : eval_polynomial_direction (exi_109 S ξ) v (exists_uniform_model_threshold S ξ i) = v (.inr (.inl i)) := by
    rw [exists_uniform_model_threshold, eval_direction_sub, eval_direction_variable, eval_direction_constant, sub_zero]
  simp only [jet_coordinate_polynomial, finsum_over_fiber_eq_base_add_ite, Polynomial.sum_def, eval_polynomial_direction_sum, directional_eval_mul_2, directional_deriv_pow, hr, hs,
    map_pow, aeval_generic_point_rename_inl, generic_point_eval_eq_padic_coordinate, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem right_matrix_dot_product_expand (v : Fin s ⊕ pol_104 r a ξ → ℚ) (l : Fin d) :
    eval_polynomial_direction (exi_109 S ξ) v (affine_linear_polynomial S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i,
          (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [affine_linear_polynomial, exists_uniform_model_threshold, directional_eval_add_2, eval_polynomial_direction_sum, directional_eval_const_mul, eval_direction_sub, eval_direction_variable,
    eval_direction_constant, sub_zero]
  push_cast
  rfl

private theorem generic_point_annihilates_relation {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : pol_104 r a ξ) :
    aeval (exi_109 S ξ) (presentation_relation S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact generic_point_annihilates_equation S ξ i
  · simp [presentation_relation, exi_109]
  · simp only [presentation_relation, map_sub, map_mul, aeval_C, aeval_X, aeval_substitution, aeval_generic_point_affine_linear, exi_109]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      aeval_homogeneous_substitution_1 _ (hξ k.1)]
    simp

private theorem linearized_derivative_sum (c : ℕ) (v : Fin s ⊕ pol_104 r a ξ → ℚ) (k : rational_polynomial_data a ξ) :
    eval_polynomial_direction (exi_109 S ξ) v (presentation_relation S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (PolynomialDegree_2.exists_homogeneous_substitution S.scale c (ξ k.1))) * eval_polynomial_direction (exi_109 S ξ) v (affine_linear_polynomial S
            ξ l) := by
  simp only [presentation_relation, eval_direction_sub, directional_eval_const_mul, eval_direction_variable, directional_derivative_substitution, aeval_generic_point_affine_linear]
  push_cast
  rfl

private theorem tangent_affine_linear_formula (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s)
    (l : Fin d) :
    eval_polynomial_direction (exi_109 S ξ) (tangent_1 S ξ w j) (affine_linear_polynomial S ξ l) = S.scale * shadow_coefficient S w j l := by
  rw [right_matrix_dot_product_expand]
  simp only [tangent_1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    shadow_coefficient, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem tangent_annihilates_relation {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : rational_shadow_condition S w)
    (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : pol_104 r a ξ) :
    eval_polynomial_direction (exi_109 S ξ) (tangent_1 S ξ w j) (presentation_relation S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [presentation_relation, padic_directional_derivative_formula, fiber_sum_eq_coordinate]
    simp only [tangent_1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [presentation_relation, eval_direction_sub, eval_direction_variable, eval_direction_constant]
    simp [tangent_1]
  · rw [linearized_derivative_sum]
    simp only [tangent_affine_linear_formula S ξ w hq]
    rw [scaled_partial_derivative_sum _ (hξ k.1)]
    simp [tangent_1]

private theorem relation_coordinate_derivative (c : ℕ) (i j : pol_104 r a ξ) :
    aeval (exi_109 S ξ) (pderiv (.inr j) (presentation_relation S ξ c i)) =
      eval_polynomial_direction (exi_109 S ξ) (fun l => if l = .inr j then 1 else 0) (presentation_relation S ξ c i) :=
  (directional_deriv_single_eq_pderiv _ _ _).symm

private theorem complement_jacobian_ne_zero (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : rational_shadow_condition S w)
    (hq : S.scale ≠ 0) :
    aeval (exi_109 S ξ) (NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian (presentation_relation S ξ c)) ≠ 0 := by
  rw [NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian, AlgHom.map_det]
  set M := (aeval (exi_109 S ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (presentation_relation S ξ c i)) with h_arg_5284
  have hM : ∀ i j, M i j = eval_polynomial_direction (exi_109 S ξ) (fun l => if l = .inr j then 1 else 0)
      (presentation_relation S ξ c i) := by
    intro i j
    rw [h_arg_5284, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, relation_coordinate_derivative]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, presentation_relation, padic_directional_derivative_formula, Polynomial.sum_def]
  have h_loc_5274 : M.toBlocks₁₁ = Matrix.diagonal (finsum_over_fiber_eq_base_add_ite S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, presentation_relation, padic_directional_derivative_formula, Polynomial.sum_def,
        Matrix.diagonal_apply]
  have h_loc_19863 : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, presentation_relation, eval_direction_sub,
      eval_direction_variable, eval_direction_constant]
    simp
  have h_loc_2310 : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, presentation_relation, eval_direction_sub,
      eval_direction_variable, eval_direction_constant]
    simp
  have h_loc_21881 : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, linearized_derivative_sum, right_matrix_dot_product_expand]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, h_loc_5274, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, h_loc_19863, Matrix.det_fromBlocks_zero₁₂, h_loc_2310, h_loc_21881,
    Matrix.det_one, Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [fiber_sum_eq_coordinate]
  exact (hS i).1

private theorem nat_abs_shift_le_one_1 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem coordinate_degree_and_height_bounds (i : Fin r) : (exists_uniform_model_threshold S ξ i).totalDegree ≤ 1 ∧
    ExplicitBounds_1.coefficient_height (exists_uniform_model_threshold S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (coefficient_height_add_le_1 _ _).trans ?_⟩
  rw [coefficient_height_const, coefficient_height_variable]
  have := nat_abs_shift_le_one_1 S i
  omega

private theorem equation_degree_height_bound (hY : 2 ≤ Y) (i : Fin r) :
    (jet_coordinate_polynomial S ξ i).totalDegree ≤ 2 * b ∧ ExplicitBounds_1.coefficient_height (jet_coordinate_polynomial S ξ i) ≤ Y ^ (3 * b) := by
  have commuting_matrix_polynomial_relation := (S.equation_spec i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b :=
      fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans commuting_matrix_polynomial_relation.1
  have h_loc_20222 := coordinate_degree_and_height_bounds S ξ i
  rw [jet_coordinate_polynomial, Polynomial.sum_def]
  constructor
  · refine total_degree_sum_le_1 _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ pol_104 r a ξ)
        ((S.eqn i).coeff k)).trans (commuting_matrix_polynomial_relation.2 k).1
    have h2 := (totalDegree_pow (exists_uniform_model_threshold S ξ i) k).trans (Nat.mul_le_mul_left k h_loc_20222.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [commuting_matrix_polynomial_relation.1])
    refine (coefficient_height_sum_le_3 _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (ExplicitBounds_1.coefficient_height_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [coefficient_height_rename_3 Sum.inl_injective]
        exact (commuting_matrix_polynomial_relation.2 k).2
      · exact (ExplicitBounds_1.coefficient_height_pow_le _ _).trans ((Nat.pow_le_pow_left (h_loc_20222.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem affine_linear_degree_height_bound (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (affine_linear_polynomial S ξ l).totalDegree ≤ 1 ∧ ExplicitBounds_1.coefficient_height (affine_linear_polynomial S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.scale_ne_zero_and_abs_le.2
  have hR := S.inv.2.2.2
  have h_le_854 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le
      (total_degree_sum_le_1 _ _ fun k _ => total_degree_const_mul_var_le_one _ _)
      (total_degree_sum_le_1 _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (coordinate_degree_and_height_bounds S ξ i).1
  · have h1 : ExplicitBounds_1.coefficient_height (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) :
        MvPolynomial (Fin s ⊕ pol_104 r a ξ) ℤ) ≤ s * (2 * (Y ^ b * Y ^ b)) := by
      refine (coefficient_height_sum_le_3 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [coefficient_height_const_mul_var, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : ExplicitBounds_1.coefficient_height (∑ i, C (S.right l (.inr i)) * exists_uniform_model_threshold S ξ i) ≤ r * (2 * (Y ^ b * Y ^
        b)) := by
      refine (coefficient_height_sum_le_3 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (ExplicitBounds_1.coefficient_height_mul_le _ _).trans ?_
      rw [coefficient_height_const]
      have h3 := (coordinate_degree_and_height_bounds S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (ExplicitBounds_1.coefficient_height_add_le _ _).trans ?_
    have h_le_7812 : d ≤ Y ^ b := hb.trans (ExplicitBounds_1.nat_le_pow_of_two_le hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul h_le_7812 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem homogeneous_substitution_height_bound (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : IntegralPolynomialModel.projective_point_field_condition 2 c P) :
    (aeval (affine_linear_polynomial S ξ) (PolynomialDegree_2.exists_homogeneous_substitution S.scale c P)).totalDegree ≤ c ∧
      ExplicitBounds_1.coefficient_height (aeval (affine_linear_polynomial S ξ) (PolynomialDegree_2.exists_homogeneous_substitution S.scale c P)) ≤ Y ^ (c + b * c + (3
          * b + 1) * c) := by
  have hq := S.scale_ne_zero_and_abs_le.2
  have h_le_854 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, IntegralPolynomialModel.projective_point_field_condition (Y ^ (3 * b + 1)) 1 (affine_linear_polynomial S ξ l) := fun l => by
    have := affine_linear_degree_height_bound S ξ hY hd hb l
    exact ⟨this.1, by rw [pow_one]; exact this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [PolynomialDegree_2.exists_homogeneous_substitution, map_sum]
  constructor
  · exact total_degree_sum_le_1 _ _ fun m hm' =>
        (IntegralPolynomialModel.monomial_substitution_degree_and_height _ hL m _).1.trans ((one_mul _).le.trans (hm m hm'))
  · refine (ExplicitBounds_1.coefficient_height_sum_le_2 _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (IntegralPolynomialModel.monomial_substitution_degree_and_height _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right h_le_854 (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = ExplicitBounds_1.coefficient_height P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [ExplicitBounds_1.coefficient_height, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem presentation_relation_height_bound (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (hξ : ∀ i, IntegralPolynomialModel.projective_point_field_condition 2 c (ξ i))
    (i : pol_104 r a ξ) : IntegralPolynomialModel.projective_point_field_condition Y (4 * (c + 1) * (b + 1)) (presentation_relation S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := equation_degree_height_bound S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (coefficient_height_add_le_1 _ _).trans ?_⟩
    rw [coefficient_height_const, coefficient_height_variable]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := homogeneous_substitution_height_bound S ξ hY hd hb _ (hξ k.1)
    have hq := S.scale_ne_zero_and_abs_le.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((total_degree_const_mul_var_le_one _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (coefficient_height_add_le_1 _ _).trans ?_⟩
    rw [coefficient_height_const_mul_var, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem normalized_point_ne_zero (hc : ∀ i, S.exists_embedding_tensor_retraction i ≠ 0) (l : Fin s ⊕ pol_104 r a ξ) :
    exi_109 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [exi_109, shift]
    split_ifs with h <;> simp [h]
  · simp [exi_109]
  · exact k.2

private theorem generic_coordinate_height_bound (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, IntegralPolynomialModel.projective_point_field_condition 2 c (ξ i))
    (l : Fin s ⊕ pol_104 r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ExplicitBounds_1.coefficient_height P ≤ Y ^ (c + 3 * b + 1) ∧
      exi_109 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.scale_ne_zero_and_abs_le.2
  have h_le_7812 : d ≤ Y ^ b := hb.trans (ExplicitBounds_1.nat_le_pow_of_two_le hY b)
  have h_le_854 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      total_degree_sum_le_1 _ _ fun l _ => (total_degree_const_mul_var_le_one _ _).trans (by omega), ?_, ?_⟩
    · refine (coefficient_height_sum_le_3 _ _ (B := Y ^ b)
          fun l _ => by rw [coefficient_height_const_mul_var]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ h_le_7812
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [exi_109, IntegralPolynomialModel.RationalShadowApproximation.exists_embedding_tensor_retraction]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (total_degree_sum_le_1 _ _ fun l _ =>
        (total_degree_const_mul_var_le_one _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (ExplicitBounds_1.coefficient_height_add_le _ _).trans ?_
      rw [coefficient_height_const]
      have h1 : ExplicitBounds_1.coefficient_height (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (coefficient_height_sum_le_3 _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [coefficient_height_const_mul_var, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := nat_abs_shift_le_one_1 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ h_le_7812
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [exi_109, padic_coordinate_eval, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [exi_109]⟩
    rw [coefficient_height_const]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem number_field_polynomial_condition_holds_18 : bounded_polynomial_coordinates_and_derivatives := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.scale_ne_zero_and_abs_le.1
  have exists_weighted_homogeneous_monic_relation : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : pol_104 r a ξ ≃ Fin (Fintype.card (pol_104 r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ pol_104 r a ξ ≃ Fin s ⊕ Fin (Fintype.card (pol_104 r a ξ)) :=
      Equiv.sumCongr (Equiv.refl _) e
  have hσ : (exi_109 S ξ ∘ σ.symm) ∘ σ = exi_109 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (pol_104 r a ξ), fun i => rename σ (presentation_relation S ξ c (e.symm i)),
    exi_109 S ξ ∘ σ.symm, Matrix.of fun j u => tangent_1 S ξ w j (σ.symm u), fun k =>
    σ (.inr (.inr (.inr k))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_,
    fun l => normalized_point_ne_zero S ξ hc _,
    ⟨fun j u => by simp [σ, tangent_1], fun j i => ?_⟩, fun i => by simp [σ, exi_109],
    fun k => ⟨by simp [σ, exi_109], fun j => by simp [σ, tangent_1]⟩, fun l =>
        generic_coordinate_height_bound S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [pol_104, rational_polynomial_data, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin] at this ⊢
    omega
  · have h := presentation_relation_height_bound S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (coefficient_height_rename_3 σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact generic_point_annihilates_relation S ξ exists_weighted_homogeneous_monic_relation (e.symm i)
  · have key : aeval (exi_109 S ξ ∘ σ.symm)
        (NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian fun i => rename σ (presentation_relation S ξ c (e.symm i))) =
            aeval (exi_109 S ξ) (NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian (presentation_relation S ξ c)) := by
      rw [NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian, NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian, AlgHom.map_det,
        AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (pol_104 r a ξ))) = σ (.inr (e.symm j)) := by
        simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact complement_jacobian_ne_zero S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact tangent_annihilates_relation S ξ w hS hq exists_weighted_homogeneous_monic_relation j (e.symm i)

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
