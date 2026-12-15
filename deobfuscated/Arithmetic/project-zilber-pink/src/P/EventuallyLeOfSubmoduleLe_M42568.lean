import P.IntermediateFieldOfPolynomialHypothese_M66530
import P.RelationWitnessCompatible_M79764
import P.AlgebraicIndependentOfAdjoinEqTop_M79938
import P.FiniteCriterionOfSpecialization_M59918
import P.TrdegOfIndependentCoordinatePolynomial_M99235
import P.FgAdjoinAndIsTranscendenceBasis_M97268
import P.ExistsIntegralCommutatorExpansion_M92669

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index Matrix Sym_100.B finite_scale_index.L
open SiegelGeometry (upper_half_plane_relation power_series_order_ideal exists_derivation_over_algebraic_extension toR real_matrix_of_int)
attribute [local irreducible] PolynomialMethods.A
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem eventually_le_of_submodule_le {f : ι → ℤ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ (Fintype.card ι * a : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
theorem abs_mul_le_nat_mul {x y : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x * y| ≤ (a * b : ℕ) :=
  (abs_mul _ _).trans_le ((mul_le_mul h k (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul a b).symm)
theorem coordinate_span_le {M N : Matrix ι ι ℤ} (h : ∀ i j, |M i j| ≤ a) (k : ∀ i j, |N i j| ≤ b) (i j) :
    |(M * N) i j| ≤ (Fintype.card ι * (a * b) : ℕ) := eventually_le_of_submodule_le fun l => abs_mul_le_nat_mul (h i l) (k l j)
theorem exists_bounded_factorial_multiple {q : ℚ} (h : HeightAxioms a q) : ∃ m : ℤ, (m : ℚ) = a.factorial * q ∧ |m| ≤ (a.factorial * a : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos h.2
  exact ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], abs_mul_le_nat_mul ((Nat.abs_cast e).trans_le
    (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos))) ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 h.1))⟩

theorem val (associated_subspace_eq_span_orbit : finite_index_condition) : prime_field_principle := by
  rintro D g m c R ⟨definable_vector_combination, ⟨nR, -⟩, -⟩ ⟨directional_data_of_sequence, -, h1, h2⟩ τ affine_lie_morphism_of_torsion_fixed y ⟨⟨hy, cm⟩, al⟩
  replace definable_vector_combination : ContainsSpecialLinear_1 R := definable_vector_combination
  choose K shifted_commutator_sandwich_eq_zero mul_106 using fun i p q => exists_bounded_factorial_multiple (h1 i p q)
  choose Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun i p q => exists_bounded_factorial_multiple (h2 i p q)
  have pair_eq_code_of_equality : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (power_series_order_ideal g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  let U : Set (upper_half_plane_relation g ℤ) := {M | (∃ x ∈ D.subobject_of_weighted_submodule y, ∃ w, exists_derivation_over_algebraic_extension M = real_linear_combination ℚ c x + residue_subspace_element ℚ c w) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have adjoint_commutator_estimate : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, w, e⟩, -⟩ M' ⟨⟨x', u', w', e'⟩, -⟩
    refine SiegelGeometry.finite_place_chordal_distance_properties.T.integral_matrix_transform_injective ?_
    rw [SiegelGeometry.finite_place_chordal_distance_properties.T.germ_value_mul, SiegelGeometry.finite_place_chordal_distance_properties.T.germ_value_mul, e, e']
    exact (Commute.add_left (Commute.add_right (sub_eq_zero.1 ((linear_combination_commutator c x x').symm.trans (by
      rw [mem_matrix_centralizer_iff.1 (fib_100.descends_to_subfield.mem_centralizer_iff_forall_mul_comm.1 cm u') x u, map_zero]))) (coordinate_operators_commute c w' x).symm) ((coordinate_operators_commute c w x').add_right (residue_elements_commute c w w'))).eq
  have sp : SiegelGeometry.complex_of_rooted_direction_system (τ y) ∈ Submodule.span ℝ ((fun M : upper_half_plane_relation g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : upper_half_plane_relation g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    have k : ∀ M ∈ U, ∀ X : upper_half_plane_relation g ℝ, (∀ p q, (M p q : ℝ) = R.factorial * X p q) → X ∈ W := fun M u X h =>
      (W.smul_mem_iff pair_eq_code_of_equality).1 (e ▸ Submodule.subset_span ⟨M, u, Matrix.ext h⟩)
    rw [(affine_lie_morphism_of_torsion_fixed y hy).2]
    refine add_mem (W.smul_mem _ ((mul_vec_mem_of_generators (W := W.comap (real_linear_combination ℝ c))).2 (fun x u => ?_) (small_range_sequence_of_det hy).2.2)) (sum_mem fun i _ => W.smul_mem _
      (k (of (Z i)) ⟨⟨0, zero_mem _, Pi.single i R.factorial, Matrix.ext fun p q => ?_⟩, fun p q => (determinant_product_equations_of_fintype i p q).trans
        (Int.ofNat_le.2 (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination))⟩ _ fun p q => (Rat.cast_intCast _).symm.trans ((congrArg _ (map_zeta_ratio_inv_action i p q)).trans (by push_cast; rfl))))
    · have := fib_100.bounded_integral_flat_relation.algebraic_independent_of_adjoin_eq_top (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (c.ρ i)))
        (associated_subspace_eq_span_orbit D R y definable_vector_combination nR al cm) (fun a u l => k (of fun p q => ∑ i, a i * K i p q) ⟨⟨_, Submodule.smul_mem _ (R.factorial : ℚ) u, 0,
          Matrix.ext fun p q => by simp [exists_derivation_over_algebraic_extension, coordinate_map_eq_sum, Matrix.sum_apply, shifted_commutator_sandwich_eq_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Finset.mul_sum, mul_left_comm]⟩, fun p q =>
          (eventually_le_of_submodule_le fun i => abs_mul_le_nat_mul (l i) (mul_106 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination))⟩ _ fun p q => by
            have := fun i => congrArg (Rat.cast : ℚ → ℝ) (shifted_commutator_sandwich_eq_zero i p q)
            push_cast at this
            simp [Fintype.linearCombination_apply, Matrix.sum_apply, this, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, toR, Finset.mul_sum, mul_left_comm, Rat.smul_def]) u
      rw [Submodule.mem_comap, coordinate_map_eq_sum]
      simp only [cartier_operator_of_perfect_field, Rat.cast_smul_eq_qsmul]
      exact this
    · rw [map_zero, zero_add, residue_subspace_element, Fintype.linearCombination_apply_single]
      exact map_zeta_ratio_inv_action i p q
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  refine ⟨(affine_lie_morphism_of_torsion_fixed y hy).1.1, U, fun M u => ⟨adjoint_commutator_estimate M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (SiegelGeometry.finite_place_chordal_distance_properties.T.real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int (adjoint_commutator_estimate M' u' M u)).trans (SiegelGeometry.finite_place_chordal_distance_properties.T.real_matrix_of_int_mul_3 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((eventually_le_of_submodule_le fun p => coordinate_span_le (coordinate_span_le (coordinate_span_le j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 ?_))⟩, sp⟩
  have : A 12 R ≤ A 12 R := le_rfl
  exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
end PolynomialMethods.PolynomialGrowth
