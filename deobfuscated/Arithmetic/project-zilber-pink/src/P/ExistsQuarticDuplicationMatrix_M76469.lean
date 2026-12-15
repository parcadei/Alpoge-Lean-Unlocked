import P.PeriodGrowthBounds_M06183
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.FiniteRelationWitnesses_M30362
import P.HypersurfaceAnalyticMatrixCondition_M88707
import P.FieldRangeLeOfRatiosGenerate_M20186

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.weight_submonoid.MatrixContinuity
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.H.ArithmeticRepresentations K Module

theorem value_direct_sum_ge_log_card {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : G → M →ₗ[ℂ] M)
    (m : ∀ a b u, ρ (a * b) u = ρ b (ρ a u)) (o : ∀ u, ρ 1 u = u) (N : Submodule ℂ M) {T : ℕ → Set G} (t : Monotone T) (t1 : 1 ∈ T 0)
    {S : Set G} (s : ∀ a ∈ S, ∀ k, ∀ b ∈ T k, a * b ∈ T (k + 1) ∧ a⁻¹ * b ∈ T (k + 1)) {u : M} (h : ∀ b ∈ T (finrank ℂ M), ρ b u ∈ N) :
    ∀ a ∈ Subgroup.closure S, ρ a u ∈ N := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule ℂ M, ∀ k u, u ∈ V k ↔ ∀ b ∈ T k, ρ b u ∈ N :=
    ⟨fun k => ⨅ b ∈ T k, N.comap (ρ b), fun k u => by simp [Submodule.mem_iInf]⟩
  obtain ⟨k, l, e⟩ : ∃ k ≤ finrank ℂ M, V k ≤ V (k + 1) := by
    by_contra! c
    have : ∀ k ≤ finrank ℂ M + 1, finrank ℂ (V k) + k ≤ finrank ℂ M := fun k => by
      induction k with
      | zero => exact fun _ => (V 0).finrank_le
      | succ k i =>
        intro l
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
          (fun u a => (hV k u).2 fun b q => (hV (k + 1) u).1 a b (t k.le_succ q)) (c k (by omega)))
        have := i (by omega)
        omega
    have := this _ le_rfl
    omega
  have : ∀ a ∈ Subgroup.closure S, ∀ u ∈ V k, ρ a u ∈ V k ∧ ρ a⁻¹ u ∈ V k := fun a q => by
    induction q using Subgroup.closure_induction with
    | mem a q =>
      exact fun u c => ⟨(hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).1,
        (hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).2⟩
    | one => exact fun u c => by rw [inv_one, o]; exact ⟨c, c⟩
    | mul a b _ _ p q => exact fun u c => by rw [_root_.mul_inv_rev, m, m]; exact ⟨(q _ (p u c).1).1, (p _ (q u c).2).2⟩
    | inv a _ p => exact fun u c => by rw [inv_inv]; exact (p u c).symm
  intro a q
  rw [← o (ρ a u)]
  exact (hV _ _).1 (this a q u ((hV _ _).2 fun b r => h b (t l r))).1 1 (t k.zero_le t1)

variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {R : ℕ}
theorem exists_unimodular_of_eval_independent {δ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ δ) (u : transform_compatible D.n ℂ) :
    (1 - D.exi_101 (arithmeticAction_1 δ y)) * u * D.exi_101 (arithmeticAction_1 δ y) = 0 ↔ (1 - D.exi_101 y) * (exists_congruent_lift_of_small_coordinates ℂ δ⁻¹ * u * exists_congruent_lift_of_small_coordinates ℂ δ) * D.exi_101 y = 0 := by
  rw [← (IsUnit.of_mul_eq_one _ (lift_mul_inv_and_inv_mul (R := ℂ) δ).1).mul_right_eq_zero (b := (1 - D.exi_101 y) * _ * _),
    ← (IsUnit.of_mul_eq_one _ (lift_mul_inv_and_inv_mul (R := ℂ) δ).2).mul_left_eq_zero (a := exists_congruent_lift_of_small_coordinates ℂ δ * _), hypersurface_evaluation_eq,
    show block_mem_lie_algebra_iff (arithmeticAction_1 δ y) = exists_congruent_lift_of_small_coordinates ℂ δ *ᵥ block_mem_lie_algebra_iff y from (complexify_mul_vec_1 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ofReal_intCast _)),
    SurjectiveParabolicLieEndomorphism.corrected_block_apply (mul_ad_eq_ad_mul g) (lift_mul_inv_and_inv_mul _).1, algebra_transform_conjugate_1 (lift_mul_inv_and_inv_mul _).2, ← hypersurface_evaluation_eq]
  simp only [mul_sub, sub_mul, one_mul, mul_assoc]
  rw [← mul_assoc (exists_congruent_lift_of_small_coordinates ℂ δ) (exists_congruent_lift_of_small_coordinates ℂ δ⁻¹), (lift_mul_inv_and_inv_mul δ).1, one_mul]
instance coefficient_ratio_formula {s : Sc} {n j : ℕ} [ScaleDominates s n j] {b : Bool} : PadicComplexValuation ℂ s (fun x : FiniteRelationWitnesses n → ℂ => differential_lie_comparison_sigma x b) (j + 4) :=
  have h : PadicComplexValuation ℂ s (fun a : FiniteRelationWitnesses n → ℂ => a) (j + 4) := PadicComplexValuation.id'.up'
  .exists_invertible_matrix_of_embeddings h.c fun x y => PadicComplexValuation.cont_diff_at_complex_linear_apply (x := (b, x, y)) (h := h)

theorem optional_place_transition {n k : ℕ} {a b : transform_compatible n ℤ} (p : ∀ i j, |a i j| ≤ R) (q : ∀ i j, |b i j| ≤ ((n * R + 1) ^ k : ℕ)) (i j) :
    |(a * b) i j| ≤ ((n * R + 1) ^ (k + 1) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (abs_mul _ _).trans_le (mul_le_mul (p i l) (q l j) (abs_nonneg _) R.cast_nonneg)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pow_succ']
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)

variable (lv : finite_scale_index.F.CanonicalHeights_1) (bs : finite_scale_index.absolute_value_hypothesis) (finite_of_separating_valuations : finite_scale_index.H.polynomial_vanishing_transfer_1)
include lv bs finite_of_separating_valuations
theorem admissible_of_bounded_matrix_tests (ge : uniform_size_condition D 3 R) (m : y ∈ D.X) {u : transform_compatible D.n ℂ} (h : ∀ δ ∈ D.norm_kronecker_eq_mul 3, (∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ (D.n * D.n) : ℕ)) →
    (1 - D.exi_101 (arithmeticAction_1 δ y)) * u * D.exi_101 (arithmeticAction_1 δ y) = 0) : is_admissible_complex_matrix D u := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ (c : δ ∈ D.norm_kronecker_eq_mul 3) => (((lv D 3).1 _).1 c).1
  refine polynomial_uniqueness_on_chart hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 (S := Set.range fun δ : D.norm_kronecker_eq_mul 3 => arithmeticAction_1 δ.1 y)
    (Set.range_subset_iff.2 fun δ => (g _ δ.2).2.le ⟨y, m, rfl⟩)
    (fun P k => (finite_of_separating_valuations D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
    (Set.forall_mem_range.2 fun δ => (exists_unimodular_of_eval_independent (g _ δ.2) u).2 ?_)
  have := value_direct_sum_ge_log_card (fun δ : matrix_transformation_group D.n => LinearMap.mulLeftRight ℂ (exists_congruent_lift_of_small_coordinates ℂ δ⁻¹, exists_congruent_lift_of_small_coordinates ℂ δ))
    (fun a b u => by simp only [LinearMap.mulLeftRight_apply, _root_.mul_inv_rev, lift_mul_eq_lift_add, mul_assoc])
    (fun u => by simp only [LinearMap.mulLeftRight_apply, inv_one, matrix_lift_one, one_mul, mul_one])
    (LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - D.exi_101 y, D.exi_101 y)))
    (T := fun k => {δ ∈ D.norm_kronecker_eq_mul 3 | ∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ k : ℕ)})
    (fun k l e δ q => ⟨q.1, fun i j => (q.2 i j).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) e))⟩)
    ⟨one_mem _, fun i j => by rw [Units.val_one, one_apply]; split_ifs <;> simp⟩
    (S := {γ ∈ D.norm_kronecker_eq_mul 3 | Adj_101 R γ}) (fun a p k b q => ⟨⟨mul_mem p.1 q.1, optional_place_transition (fun i j => (p.2 i j).1) q.2⟩, mul_mem (inv_mem p.1) q.1,
      optional_place_transition (fun i j => (p.2 i j).2) q.2⟩) (u := u) (fun b q => by
        rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at q
        simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using (exists_unimodular_of_eval_independent (g b q.1) u).1 (h b q.1 q.2)) δ (ge.1 δ.2)
  simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using this

theorem exists_quartic_duplication_matrix (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (exists_bezout_on_zero_locus : hypersurface_valuation_condition_3) : bounded_hypersurface_condition_2 := fun D R y m h ge ay => by
  have B := h.1
  have : DomainScaleBound (coordinate_row_pairing B) D 0 := ⟨h⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing B) y 0 := ⟨ay⟩
  have admissible_of_bounded_matrix_tests := fun u => admissible_of_bounded_matrix_tests lv bs finite_of_separating_valuations ge m (u := u)
  have valuation_det_le_of_span := o097893 (coordinate_row_pairing B) ((D.n * R + 1) ^ (D.n * D.n)) 4
  generalize (D.n * R + 1) ^ (D.n * D.n) = c at admissible_of_bounded_matrix_tests valuation_det_le_of_span
  have fin : {δ : D.norm_kronecker_eq_mul 3 | ∀ i j, |δ.1.1 i j| ≤ c}.Finite :=
    ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => Set.finite_Icc (-c : ℤ) c).preimage (f := fun δ : D.norm_kronecker_eq_mul 3 => δ.1.1)
      (Units.val_injective.comp Subtype.val_injective).injOn).subset fun δ q i j => abs_le.1 (q i j)
  have cont_diff_at_smul_fderiv_apply : ∀ δ : matrix_transformation_group D.n, (∀ i j, |δ.1 i j| ≤ c) → BoundedProjectionData ℝ (coordinate_row_pairing B) (arithmeticAction_1 δ y) 8 := fun δ q =>
    have : ∀ i j, ScaleDominates (coordinate_row_pairing B) (δ.1 i j).natAbs 4 := fun i j => .valuation_lifting_of_independent_triple ((q i j).trans (Nat.cast_le.2 valuation_det_le_of_span))
    ⟨exists_uniform_bound_of_small_sq_integral _ 8⟩
  have sc : ∀ {M : transform_compatible D.n ℂ}, dependent_automorphy_entries ℝ ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 20) M → ∀ i j, is_dependent_over_set (A 21 R) (M i j) := fun q i j =>
    AckermannBounds_1.is_dependent_over_set_mono_1 ((box_parametrization_principle.weighted_vanishing_transfer.2.2 (A 20 R) _ (NumberFieldPolynomials_5.exi_138 B)).2 fun t => q (i, j, t)) NumberFieldPolynomials_5.iterate_bound_add.le
  refine ⟨(A 9 (A 40 R)).factorial, NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B (NumberFieldPolynomials_5.up NumberFieldPolynomials_5.iterate_bound_add.le), fin.toFinset, Nat.factorial_pos _, fun O w c0 c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation i j => ?_⟩
  obtain ⟨pt, p0, p1, p2⟩ := comparison_matrices_inverse O w c1
  have mv : ∀ (W : transform_compatible D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ mixed_monomial_coordinate ℂ a = mixed_monomial_coordinate ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (mixed_monomial_coordinate ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (finite_scale_index.H.AlgebraicFunctions.map_matrix_ad (Int.castRingHom ℂ) a).symm
  have := exists_bezout_on_zero_locus (FiniteRelationWitnesses D.n) {f | GeneratedDegreeBound ℂ ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 40) f ∧ O.valuation (f pt) < 1} (fun x => (differential_lie_comparison_sigma x true - 1 : transform_compatible D.n ℂ) i j) (A 40 R) (NumberFieldPolynomials_5.exi_138 B)
    (o097893 (coordinate_row_pairing B) _ 40) (Set.forall_mem_insert.2 ⟨exi_101 (coordinate_row_pairing B) 40, fun f q => q.1⟩) (fun x x1 u0 => ?_) O c0 pt p0 fun f q => q.2
  · beta_reduce at this
    rwa [p1, ← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  have us : ∀ F : (FiniteRelationWitnesses D.n → ℂ) → transform_compatible D.n ℂ, GeneratedDegreeBound ℂ ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 40) F → (∀ i j, O.valuation (F pt i j) < 1) → F x = 0 := fun F p q =>
    Matrix.ext fun i j => u0 (F · i j) ⟨fun t => p (i, j, t), q i j⟩
  refine congrFun (congrFun (sub_eq_zero.2 (tendsto_of_flat_valuation_transfer weighted_projectors_mul_inverse (w := differential_lie_comparison_sigma x true) (w' := differential_lie_comparison_sigma x false) (fun i j => (x1 _).isIntegral)
    (sub_eq_zero.1 (us (fun x => differential_lie_comparison_sigma x true * differential_lie_comparison_sigma x false - 1) (exi_101 _ 40) fun i j => ?_)) (fun z => ?_) (fun a k => ?_)
      fun σ => admissible_of_bounded_matrix_tests _ fun δ k q => ?_)) i) j
  · simp only [p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have s : ∀ i, (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = mixed_monomial_coordinate ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [mixed_monomial_coordinate, Pi.single_apply]; split_ifs <;> simp
    have mem_subfield_of_algebraic_sequence : ∀ l, differential_lie_comparison_sigma x true * ad D.L ℂ (Pi.single l 1) = ad D.L ℂ (differential_lie_comparison_sigma x true *ᵥ Pi.single l 1) * differential_lie_comparison_sigma x true := fun l =>
      sub_eq_zero.1 (us (fun x => differential_lie_comparison_sigma x true * ad D.L ℂ (Pi.single l 1) - ad D.L ℂ (differential_lie_comparison_sigma x true *ᵥ Pi.single l 1) * differential_lie_comparison_sigma x true) (exi_101 _ 40)
        fun i j => by
          simp only [p1, s, mv, az]
          rw [← map_mul, ← map_mul, ← map_sub]
          exact c2 _ i j)
    rw [pi_eq_sum_univ' z]
    simp only [ad_sum_1, ad_smul_of_comm_ring, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp only [mem_subfield_of_algebraic_sequence]
  · have specialize_integer_variables : ∀ a : complex_coordinate_condition D.n ℤ, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) = mixed_monomial_coordinate ℂ a := fun a => funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    have mem_span_bounded_kernel_vectors := (box_parametrization_principle.number_field_valuation_property_holds (Fin D.n) (A 21 R)
        {l | ∃ δ ∈ D.norm_kronecker_eq_mul 3, (∀ i j, |δ.1 i j| ≤ c) ∧ ∃ i, l = D.complex_structure_intertwine (arithmeticAction_1 δ y) i} (NumberFieldPolynomials_5.exi_138       B) (o097893 (coordinate_row_pairing B) _ 21)
        fun l ⟨δ, _, q, i, e⟩ t => by have := cont_diff_at_smul_fderiv_apply δ q; rw [e]; exact sc (M := D.complex_structure_intertwine (arithmeticAction_1                δ y)) (exists_uniform_bound_of_small_sq_integral _ 20) i t.1).1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) (fun l ⟨δ, g, _, i, e⟩ => by
          rw [e]
          exact (congrFun (complex_structure_intertwines_adjoint _ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))) i).trans (by
            rw [k _ ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩)]; exact ofReal_zero)) fun                             i => Rat.den_intCast _
    have := (AddSubgroup.closure_le ((differential_lie_comparison_sigma x true - 1).mulVecLin.toAddMonoidHom.comp
      ((Rat.castHom ℂ).compLeft (Fin D.n)).toAddMonoidHom).ker).2 ?_ mem_span_bounded_kernel_vectors
    · replace this : (differential_lie_comparison_sigma x true - 1) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) = 0 := this
      rwa [specialize_integer_variables, sub_mulVec, one_mulVec, sub_eq_zero] at this
    rintro z ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩
    obtain ⟨a, rfl⟩ : ∃ a, z = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a := ⟨fun i => (z i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (determinant_product_equations_of_fintype i).1).symm⟩
    have : ∀ i, ScaleDominates (coordinate_row_pairing B) (a i).natAbs 22 := fun i => .valuation_lifting_of_independent_triple (by
      have := (determinant_product_equations_of_fintype i).2
      rw [NumberFieldPolynomials_5.iterate_bound_add, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] at this
      exact_mod_cast this)
    show (differential_lie_comparison_sigma x true - 1) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) = 0
    rw [specialize_integer_variables, sub_mulVec, one_mulVec]
    refine funext fun i => u0 (fun x => (differential_lie_comparison_sigma x true *ᵥ mixed_monomial_coordinate ℂ a - mixed_monomial_coordinate ℂ a) i) ⟨exi_101 _ 40, ?_⟩
    beta_reduce
    rw [p1, mv, Pi.sub_apply, ← Int.cast_sub]
    refine curve_point_vanishing_of_fiber_hypotheses a (fun v wed_100 => funext fun l => ofReal_injective ((congrFun (complex_structure_intertwines_adjoint v _) l).symm.trans (congrFun (map_coefficients_of_algebra_compatibility
      (admissible_of_bounded_matrix_tests _ fun δ g q => ?_) wed_100) l))) i
    have e : Commute (ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)))) (D.complex_structure_intertwine (arithmeticAction_1 δ y)) := (sub_eq_zero.1 ((ad_mul_vec_eq_commutator _ _).symm.trans
      ((congrArg _ (funext fun l => map_zeta_ratio_inv_action _ ⟨δ, g, q, l, rfl⟩)).trans ad_zero_2))).symm
    rw [mul_assoc, (show Commute _ (D.exi_101 (arithmeticAction_1 δ y)) from (((e.smul_right I).add_right (e.pow_right 2)).smul_right _).neg_right).eq,
      ← mul_assoc, sub_mul, one_mul, analytic_on_complex_ball.P.projection_projection_eq_inter ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩), sub_self, zero_mul]
  · have := cont_diff_at_smul_fderiv_apply δ q
    have : BoundedProjectionData ℂ (coordinate_row_pairing B) ((D.exi_101 (arithmeticAction_1 δ y)).map σ.symm) 21 := ⟨fun t => (box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (sc (exists_uniform_bound_of_small_sq_integral _ 20) t.1 t.2.1)).2.2.2.1 σ.symm⟩
    have := congrArg σ.mapMatrix (us (fun x => (1 - (D.exi_101 (arithmeticAction_1 δ y)).map σ.symm) * differential_lie_comparison_sigma x true * (D.exi_101 (arithmeticAction_1 δ y)).map σ.symm) (exi_101 _ 40)
      fun i j => by
        simp only [p1]
        exact integer_ring_criterion_of_saturation ⟨δ, k⟩ (fin.mem_toFinset.2 q) σ.symm i j)
    simp only [map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.exi_101 (arithmeticAction_1 δ y)).map σ.symm) = D.exi_101 (arithmeticAction_1 δ y) from σ.mapMatrix.apply_symm_apply _] at this

end PolynomialMethods.weight_submonoid.MatrixContinuity
