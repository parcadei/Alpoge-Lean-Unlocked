import P.NumberFieldMeasureHypothesis_M21912

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Matrix

private theorem cast_int_matrix_mul_2 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : cast_int_matrix R (s * t) = cast_int_matrix R s * cast_int_matrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem cast_int_matrix_one_2 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    cast_int_matrix R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem integer_matrix_to_field_cast_int_matrix {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    integer_matrix_to_field (cast_int_matrix (𝓞 F) t) = cast_int_matrix F t := by
  ext k i
  simp [integer_matrix_to_field, cast_int_matrix]

variable {A₀ : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F]

private theorem local_component_lifting_nonneg_1 (B : PrimeLocalModels A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.local_component_lifting t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem map_average_bound_le (B : PrimeLocalModels A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.disjoint_average_norm_dist_bounds ℓ S).map t ≤ B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix F t)) :=
  calc (B.disjoint_average_norm_dist_bounds ℓ S).map t = B.op ℓ (cast_int_matrix (𝓞 F) t) (B.disjoint_average_norm_dist_bounds ℓ S) := (B.matrix_identity_at_prime ℓ t _).symm
    _ ≤ B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field (cast_int_matrix (𝓞 F) t))) := B.matrix_bound ℓ _ S
    _ = B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix F t)) := by rw [integer_matrix_to_field_cast_int_matrix]

private theorem subspace_bound_map_le (B : PrimeLocalModels A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix F u)) ≤ (B.disjoint_average_norm_dist_bounds ℓ S).map u := by
  have h := map_average_bound_le B ℓ v (S.map (cast_int_matrix F u))
  rw [int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul_2, hvu, cast_int_matrix_one_2, int_102.Sub.map_one_1] at h
  calc B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix F u)) = ((B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix F u))).map v).map u := by
        rw [int_102.Sub.ring_map_comp_compatible, huv, int_102.Sub.map_one_1]
    _ ≤ (B.disjoint_average_norm_dist_bounds ℓ S).map u := int_102.Sub.map_monomial_1 u h

private def finite_polynomial_system_estimate : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def triangular_coordinate_shear : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem coordinate_substitution_mul : triangular_coordinate_shear * finite_polynomial_system_estimate = 1 := by
  simp [finite_polynomial_system_estimate, triangular_coordinate_shear, fromBlocks_multiply]

private theorem shear_mul_inverse_eq_one : finite_polynomial_system_estimate * triangular_coordinate_shear = 1 := by
  simp [finite_polynomial_system_estimate, triangular_coordinate_shear, fromBlocks_multiply]

private theorem left_projection_mul_transform : left_projection_matrix Unit Unit * finite_polynomial_system_estimate = fromCols 1 1 := by
  ext k (i | i) <;> simp [finite_polynomial_system_estimate, mul_apply, left_projection_matrix]

private theorem cast_shear_eq_from_blocks (R : Type) [CommRing R] : cast_int_matrix R finite_polynomial_system_estimate = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [finite_polynomial_system_estimate, cast_int_matrix]

private theorem cast_from_cols_one (R : Type) [CommRing R] :
    cast_int_matrix R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [cast_int_matrix]

private theorem inr_matrix_action {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    arithmeticAction_1 W (cast_int_matrix R (inr_matrix Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [binary_map_apply_eq_sum, inr_matrix, cast_int_matrix]

private theorem map_sum_index_twice (B : PrimeLocalModels A₀ F) (S S' : B.M.Sub Unit) :
    ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate)).map (cast_int_matrix F (left_projection_matrix Unit Unit)) = S ⊔ S' := by
  rw [int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul_2, left_projection_mul_transform, cast_from_cols_one, int_102.Sub.map_sum_index_from_cols,
      int_102.Sub.map_one_1,
    int_102.Sub.map_one_1]

private theorem shear_pullback_eq_inf (B : PrimeLocalModels A₀ F) (S S' : B.M.Sub Unit) :
    ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate)).exi_108 (cast_int_matrix F (inr_matrix Unit Unit)) = S ⊓ S' :=
        int_102.Sub.ext_apply_of_mem fun y => by
  simp only [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_sum_index_submodule_iff, inr_matrix_action,
      cast_shear_eq_from_blocks,
    matrix_action_from_blocks, one_matrix_action, zero_matrix_action, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem local_discrepancy_le_matrix_error (B : PrimeLocalModels A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.local_matrix_error ℓ (left_projection_matrix Unit Unit) ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate)) ≠ ∞) :
    B.prime_local_discrepancy ℓ S S' ≤ (B.local_matrix_error ℓ (left_projection_matrix Unit Unit) ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate))).toReal := by
  have hle : (B.disjoint_average_norm_dist_bounds ℓ ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate))).map (left_projection_matrix Unit Unit) ≤
      B.disjoint_average_norm_dist_bounds ℓ S ⊔ B.disjoint_average_norm_dist_bounds ℓ S' :=
    calc (B.disjoint_average_norm_dist_bounds ℓ ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate))).map (left_projection_matrix Unit Unit)
        ≤ ((B.disjoint_average_norm_dist_bounds ℓ (S.sum_index_submodule S')).map finite_polynomial_system_estimate).map (left_projection_matrix Unit Unit) :=
          int_102.Sub.map_monomial_1 _ (subspace_bound_map_le B ℓ coordinate_substitution_mul shear_mul_inverse_eq_one _)
      _ = B.disjoint_average_norm_dist_bounds ℓ S ⊔ B.disjoint_average_norm_dist_bounds ℓ S' := by
          rw [int_102.Sub.ring_map_comp_compatible, left_projection_mul_transform, B.prime_comparison_eq, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1,
              int_102.Sub.map_one_1]
  unfold PrimeLocalModels.local_matrix_error at h ⊢
  rw [map_sum_index_twice] at h ⊢
  exact ENNReal.toReal_mono h (RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ hle)

private theorem comparison_of_equal_translates (B : PrimeLocalModels A₀ F) (S S' : B.M.Sub Unit)
    (h : B.matrix_subspace_measure (left_projection_matrix Unit Unit) ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate)) ≠ ∞) :
    B.exists_padic_embedding S S' ≤ B.local_component_lifting (left_projection_matrix Unit Unit) ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate)) := by
  have fin : ∀ ℓ : Nat.Primes, B.local_matrix_error ℓ (left_projection_matrix Unit Unit)
      ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.local_matrix_error ℓ (left_projection_matrix Unit Unit) ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.prime_local_discrepancy ℓ S S' ≤
      Real.log ℓ * (B.local_matrix_error ℓ (left_projection_matrix Unit Unit) ((S.sum_index_submodule S').map (cast_int_matrix F finite_polynomial_system_estimate))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (local_discrepancy_le_matrix_error B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have house_nonneg_1 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.prime_local_discrepancy ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le house_nonneg_1 hle) hsum

private theorem shear_size_le_one : valued_linear_size finite_polynomial_system_estimate ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [finite_polynomial_system_estimate]

private theorem shear_height_le_log_sum : integer_matrix_height finite_polynomial_system_estimate ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : finite_polynomial_system_estimate = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := has_hilbert_growth.matrix_bound_le_of_row_sparse (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := has_hilbert_growth.matrix_bound_le_of_row_sparse (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, has_hilbert_growth.integer_matrix_height_from_rows]
  exact_mod_cast add_le_add h₁ h₂

theorem prime_measure_theorem : number_field_measure_degree_condition := by
  intro A S S' hS hS'
  have hX : A.B.GeneratedSublattice (S.sum_index_submodule S') := int_102.GeneratedSublattice.sum_index_submodule hS hS'
  have h_le_6348 : A.B.GeneratedSublattice ((S.sum_index_submodule S').map (cast_int_matrix A.F finite_polynomial_system_estimate)) := int_102.GeneratedSublattice.map _ hX
  have inj : Function.Injective finite_polynomial_system_estimate.mulVec := fun x y e => by
    have := congrArg triangular_coordinate_shear.mulVec e
    simpa [mulVec_mulVec, coordinate_substitution_mul] using this
  have h_loc_2541 := A.dg.prime_degree_bounds_map_cast_int_matrix finite_polynomial_system_estimate _ hX inj
  have h_loc_11894 := A.dg.cut _ h_le_6348
  rw [map_sum_index_twice, shear_pullback_eq_inf] at h_loc_11894
  rw [A.dg.sum_index_submodule _ _ hS hS'] at h_loc_2541
  have h_loc_6126 := local_component_lifting_nonneg_1 A.B finite_polynomial_system_estimate (S.sum_index_submodule S')
  have h_loc_12666 := comparison_of_equal_translates A.B S S' (A.dg.summable (left_projection_matrix Unit Unit) _ h_le_6348)
  have hnorm : Real.log (valued_linear_size finite_polynomial_system_estimate) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast shear_size_le_one)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (Fin_101.subspace_measure_nonneg_1 (S.sum_index_submodule S')) hnorm
  have hrows := shear_height_le_log_sum
  have log_three_mul_bounds : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have derivation_basis_independence_criterion : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have h_loc_14356 := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at h_loc_11894
  simp only [MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels]
  push_cast at h_loc_11894
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
