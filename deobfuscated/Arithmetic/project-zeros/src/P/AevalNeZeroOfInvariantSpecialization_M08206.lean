module

public import P.ParameterIdentities_M29847
public import P.NatDegreeIndexedPolynomialLe_M58709
public import P.OnePointFactorNeZero_M86677
public import P.PolynomialExpressionBoundMapOfMonomial_M22454
public import P.LinearFormMatrixEntry_M89775
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.MemBotOfEmptyVariables_M47759
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.MemReindexIff_M97536

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrix_2

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

section subfield_valuation_condition_1

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]

theorem exists_matrix_factor_of_ker_le (K : Matrix m n ℚ) (T : Matrix p n ℚ)
    (h : ∀ x, K *ᵥ x = 0 → T *ᵥ x = 0) : ∃ H : Matrix p m ℚ, T = H * K := by
  have hle : LinearMap.ker (Matrix.toLin' K) ≤ LinearMap.ker (Matrix.toLin' T) := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    exact h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Matrix.toLin' K)).liftQ (Matrix.toLin' T) hle ∘ₗ
      (Matrix.toLin' K).quotKerEquivRange.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' ψ, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have hx := LinearMap.congr_fun hψ ⟨Matrix.toLin' K x, LinearMap.mem_range_self _ x⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, hx, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

end subfield_valuation_condition_1

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem aeval_ne_zero_of_invariant_specialization (v : Fin k) : F.scaled_ball_mean_le_integral v ≠ 0 := by
  unfold IntegralNodeData.scaled_ball_mean_le_integral IntegralNodeData.indexed_int_polynomial
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (F.inj h).symm

theorem exists_left_inverse_coordinate_transform : ∃ L : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (k * (2 * F.local_pair_relation))) ℚ,
    L * cast_int_matrix ℚ F.lie_coordinate_transform = 1 := by
  choose Q hQ using fun v => ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimeMatrixPolynomials.column_selection_eq F v
  refine ⟨Matrix.of fun exists_uniform_adjoint_residual_bound r => ((F.scaled_ball_mean_le_integral exists_uniform_adjoint_residual_bound.2 : ℚ) ^ (2 * (2 * F.local_pair_relation)))⁻¹ * (Q exists_uniform_adjoint_residual_bound.2 exists_uniform_adjoint_residual_bound.1 r : ℚ), ?_⟩
  ext ⟨i, v⟩ ⟨j, w⟩
  have hd : ((F.scaled_ball_mean_le_integral v : ℚ) ^ (2 * (2 * F.local_pair_relation))) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr (aeval_ne_zero_of_invariant_specialization F v))
  have h : ∑ r, (Q v i r : ℚ) * (F.lie_coordinate_transform r (j, w) : ℚ) =
      (F.scaled_ball_mean_le_integral v : ℚ) ^ (2 * (2 * F.local_pair_relation)) * (if (j, w) = (i, v) then 1 else 0) := by
    have e1 : ∑ r, (Q v i r : ℚ) * (F.lie_coordinate_transform r (j, w) : ℚ) = (((Q v * F.lie_coordinate_transform) i (j, w) : ℤ) : ℚ) := by
      rw [Matrix.mul_apply]
      push_cast
      rfl
    rw [e1, hQ v]
    simp only [Matrix.smul_apply, complexity_select_option, smul_eq_mul]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [cast_int_matrix, Matrix.map_apply, Matrix.of_apply]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  by_cases h_loc_11716 : (j, w) = (i, v)
  · rw [if_pos h_loc_11716, if_pos h_loc_11716.symm]
  · rw [if_neg h_loc_11716, if_neg fun h' => h_loc_11716 h'.symm]

def rational_block_matrix (a : ℕ) : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (2 * F.local_pair_relation) × Fin k) ℚ :=
  diagonal fun transform_germ_unique => (a : ℚ) ^ ((2 * F.local_pair_relation - transform_germ_unique.1 : ℕ) : ℤ)

theorem ideal_tuple_mul_inverse {a : ℕ} (ha : 1 ≤ a) : F.ideal_tuple_condition a * rational_block_matrix F a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [IntegralNodeData.ideal_tuple_condition, rational_block_matrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext transform_germ_unique
  rw [← zpow_add₀ ha', neg_add_cancel, zpow_zero]

theorem tuple_matrix_left_inverse {a : ℕ} (ha : 1 ≤ a) : rational_block_matrix F a * F.ideal_tuple_condition a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [IntegralNodeData.ideal_tuple_condition, rational_block_matrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext transform_germ_unique
  rw [← zpow_add₀ ha', add_neg_cancel, zpow_zero]

theorem submodule_stable_diagonal (w : Fin (2 * F.local_pair_relation) × Fin k → ℚ) :
    (F.S.map (diagonal w) : A.M.Sub (Fin (2 * F.local_pair_relation) × Fin k)) ≤ F.S := by
  rw [int_102.Sub.subobject_le_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hy
  rw [IntegralNodeData.S, int_102.Sub.mem_weighted_product_iff] at hx ⊢
  intro v
  have hxv := hx v
  unfold exists_common_integral_basis at hxv ⊢
  rw [weighted_atlas_transform.mem_coordinate_product_iff] at hxv ⊢
  intro j
  have e : (fun _ : Unit => arithmeticAction_1 A.M.W (diagonal w) x (j, v)) = w (j, v) • (fun _ : Unit => x (j, v)) := by
    funext _
    simp [binary_map_apply_eq_sum, diagonal_apply]
  exact e ▸ Submodule.smul_mem _ _ (hxv j)

theorem column_span_eq {a : ℕ} (ha : 1 ≤ a) : (F.S.map (F.ideal_tuple_condition a) : A.M.Sub (Fin (2 * F.local_pair_relation) × Fin k)) = F.S := by
  refine le_antisymm (submodule_stable_diagonal F _) ?_
  calc F.S = (F.S.map (rational_block_matrix F a)).map (F.ideal_tuple_condition a) := by
        rw [int_102.Sub.ring_map_comp_compatible, ideal_tuple_mul_inverse F ha, int_102.Sub.map_one_1]
    _ ≤ F.S.map (F.ideal_tuple_condition a) := int_102.Sub.map_monomial_1 _ (submodule_stable_diagonal F _)

theorem coordinate_tuple_matrix_right_inverse {a : ℕ} (ha : 1 ≤ a) :
    ∃ degree_filtration_ideal : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (k * (2 * F.local_pair_relation))) ℚ,
      degree_filtration_ideal * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = 1 ∧ (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) * degree_filtration_ideal = 1 := by
  obtain ⟨L, hL⟩ := exists_left_inverse_coordinate_transform F
  have h1 : (rational_block_matrix F a * L) * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, tuple_matrix_left_inverse F ha]
  refine ⟨rational_block_matrix F a * L, h1, ?_⟩
  exact (Matrix.mul_eq_one_comm_of_equiv
    ((finCongr (Nat.mul_comm k (2 * F.local_pair_relation))).trans finProdFinEquiv.symm).symm).mp h1

theorem generated_sublattice_of_family : A.GeneratedSublattice F.S := by
  unfold IntegralNodeData.S
  exact generated_sublattice_weighted_product_1 fun v => by unfold exists_common_integral_basis; exact generated_sublattice_product fun i => (F.E.fin v).2 _

def node_shifted_linear_polynomial (a : ℕ) (c : Fin k) (m : ℕ) : ℤ[X] :=
  C (a : ℤ) * Polynomial.X - C ((a : ℤ) * F.node (F.analytic_independence_of_injective_derivative c m) + 1)

theorem parameter_polynomial_linear_factor (a : ℕ) (c : Fin k) (m : ℕ) :
    node_shifted_linear_polynomial F a c m = C (a : ℤ) * Polynomial.X + C (-((a : ℤ) * F.node (F.analytic_independence_of_injective_derivative c m) + 1)) := by
  rw [node_shifted_linear_polynomial, C_neg, sub_eq_add_neg]

theorem coordinate_polynomial_factorization (a : ℕ) (c : Fin k) (m : ℕ) :
    F.ParameterIdentities a c m = C (a : ℚ) * Polynomial.X + C (-((a : ℚ) * F.node (F.analytic_independence_of_injective_derivative c m) + 1)) := by
  rw [IntegralNodeData.ParameterIdentities, C_neg, sub_eq_add_neg]

theorem coefficient_matrix_product_eq (a : ℕ) (c : Fin k) (n e e' : ℕ) :
    cast_int_matrix ℚ (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, node_shifted_linear_polynomial F a c m) e e') =
      rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) e e' := by
  rw [show cast_int_matrix ℚ (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, node_shifted_linear_polynomial F a c m) e e') =
      (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, node_shifted_linear_polynomial F a c m) e e').map (Int.castRingHom ℚ) from rfl,
    map_polynomial_coefficient_matrix, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [node_shifted_linear_polynomial, IntegralNodeData.ParameterIdentities]

theorem coefficient_matrix_mul_2 (p' p : ℤ[X]) {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    rectangular_polynomial_matrix p' e' e'' * rectangular_polynomial_matrix p e e' = rectangular_polynomial_matrix (p' * p) e e'' := by
  apply has_hilbert_growth.cast_int_matrix_injective
  rw [has_hilbert_growth.rat_cast_matrix_mul]
  change (rectangular_polynomial_matrix p' e' e'').map (Int.castRingHom ℚ) * (rectangular_polynomial_matrix p e e').map (Int.castRingHom ℚ) =
    (rectangular_polynomial_matrix (p' * p) e e'').map (Int.castRingHom ℚ)
  rw [map_polynomial_coefficient_matrix, map_polynomial_coefficient_matrix, map_polynomial_coefficient_matrix, Polynomial.map_mul]
  have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := p)
  exact PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ (by omega) e''

theorem coefficient_matrix_product_inverse {a : ℕ} (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n → ∃ s : Matrix (Fin e) (Fin e') ℤ,
      s * rectangular_polynomial_matrix (∏ m ∈ Finset.range n, node_shifted_linear_polynomial F a c m) e e' = 1 := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    refine ⟨1, ?_⟩
    rw [Matrix.one_mul, Finset.prod_range_zero]
    ext i j
    simp [rectangular_polynomial_matrix, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff]
  | succ n ih =>
    intro e e' he
    obtain ⟨s, hs⟩ := ih (e + 1) e' (by omega)
    have hcop : IsCoprime (a : ℤ) (-((a : ℤ) * F.node (F.analytic_independence_of_injective_derivative c n) + 1)) :=
      IsCoprime.neg_right ⟨-F.node (F.analytic_independence_of_injective_derivative c n), 1, by ring⟩
    obtain ⟨s', hs'⟩ := exists_left_inverse_linear_form_mul hcop e
    refine ⟨s' * s, ?_⟩
    have exists_weighted_homogeneous_monic_relation : (node_shifted_linear_polynomial F a c n).natDegree + e ≤ e + 1 := by
      rw [parameter_polynomial_linear_factor]
      have := natDegree_linear_le (a := (a : ℤ)) (b := -((a : ℤ) * F.node (F.analytic_independence_of_injective_derivative c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← coefficient_matrix_mul_2 _ _ exists_weighted_homogeneous_monic_relation e', ← Matrix.mul_assoc,
      Matrix.mul_assoc s', hs, Matrix.mul_one, parameter_polynomial_linear_factor, ← affine_matrix_eq_coeff_matrix, hs']

theorem polynomial_criterion_scaled_node {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) {s : ℚ} (hs : s ≠ 0) :
    F.E.uniform_polynomial_criterion (s * ((a : ℚ) * F.node w + 1), s * a) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h2
    exact mul_ne_zero hs (by exact_mod_cast (show a ≠ 0 by omega)) h2
  · have hg : F.E.g v = cast_int_matrix ℚ (gal_200 (F.node v)) := by rw [F.E.cast, F.node_value_eq]
    have symplectic_entry_eq_dot_product : cast_int_matrix ℚ (gal_200 (F.node v)) 0 0 = 1 := by simp [gal_200, cast_int_matrix]
    have h_loc_17818 : cast_int_matrix ℚ (gal_200 (F.node v)) 0 1 = -(F.node v : ℚ) := by simp [gal_200, cast_int_matrix]
    intro h
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg, symplectic_entry_eq_dot_product, h_loc_17818] at h
    apply (Int.cast_ne_zero (α := ℚ)).mpr (hu w v)
    apply mul_left_cancel₀ hs
    push_cast [IntegralNodeData.u]
    linear_combination h

theorem map_product_coefficient_matrix {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n →
      (F.E.map_111 e').exi_108 (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) e e') = F.E.map_111 e := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    rw [Finset.prod_range_zero, PolynomialMatrixAction.coefficient_matrix_one_diag, int_102.Sub.comap_valuation_eq_one_iff_3]
  | succ n ih =>
    intro e e' he
    have exists_weighted_homogeneous_monic_relation : (F.ParameterIdentities a c n).natDegree + e ≤ e + 1 := by
      rw [coordinate_polynomial_factorization]
      have := natDegree_linear_le (a := (a : ℚ)) (b := -((a : ℚ) * F.node (F.analytic_independence_of_injective_derivative c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ exists_weighted_homogeneous_monic_relation e', ← int_102.Sub.matrix_pullback_comp,
      ih (e + 1) e' (by omega), coordinate_polynomial_factorization, ← affine_matrix_eq_coeff_matrix]
    have h : F.E.uniform_polynomial_criterion (-((a : ℚ) * F.node (F.analytic_independence_of_injective_derivative c n) + 1), -(a : ℚ)) := by
      simpa [neg_one_mul] using polynomial_criterion_scaled_node F ha hu (F.analytic_independence_of_injective_derivative c n) (s := -1) (by norm_num)
    exact F.E.pullback_degree_filtration_eq h e

variable (d : SubspaceDegree A)

theorem tor_smul {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} (hS : A.GeneratedSublattice S)
    (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    tor d S (q • t) = tor d S t + Fin_101.eta_100 (M := A.M) (S.map t : A.M.Sub κ) * Real.log |(q : ℝ)| := by
  unfold tor
  rw [d.rational_weight_bound hS t hq, int_102.Sub.map_unit_smul (IsUnit.mk0 q hq),
    int_102.Sub.matrix_map_unit_smul (IsUnit.mk0 q hq)]
  ring

theorem tor_bot {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    tor d (⊥ : A.M.Sub ι) t = 0 := by
  unfold tor
  rw [d.matrix_log_eq_zero_of_map_bot generated_sublattice_bot_1 (int_102.Sub.map_bot_1 t), bot_inf_eq, int_102.Sub.map_bot_1, d.degree_bound_of_coordinates_mem, d.degree_bound_of_coordinates_mem]
  ring

theorem coefficient_matrix_product_vanishes {a : ℕ} (c : Fin k) (n e e' : ℕ) (he : e' = e + n) {X : A.M.Sub (Fin e)}
    (hX : A.GeneratedSublattice X) : tor d X (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) e e') = 0 := by
  obtain ⟨s, hs⟩ := coefficient_matrix_product_inverse F (a := a) c n e e' he
  rw [← coefficient_matrix_product_eq, tor_cast_int_matrix d hX]
  refine (local_lifting_eq_zero_pair hX _ s ?_).1
  rw [hs, sub_self, has_hilbert_growth.cast_int_matrix_zero, int_102.Sub.matrix_preimage_zero]
  exact le_top

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrix_2
