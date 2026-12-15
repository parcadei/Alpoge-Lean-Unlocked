import P.ExistsNonzeroMinorAndLargerVanish_M81994
import P.EventuallyReduceMulSpanPow_M99516
import P.TransferDerivationBounds_M59510
import P.EmbeddingWeightHypotheses_M35156

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at.ConjugateIntegralOrder
open Matrix Complex finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.coordinate_neighborhood
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates lift_mul_eq_lift_add lift_mul_inv_and_inv_mul)
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exists_derivation_over_algebraic_extension toR)
open SiegelGeometry.scaled_corrections_mem_valuation_subring (germ_value_mul extension_map_one)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound rel_index_bound_and_finite_cover eval_sum_elim_eq_algebra_map_mul spe_100 is_projective_tensor_power IteratedIdealBounds rational_block_condition block_coordinate_linearity_and_recovery matrix_translation_half_bound upper_half_plane_action_laws low laurent_series_compatible quotient_curve_label algebraic_descent_of_valuation_tests theta_coordinate_value_pow_four_transform toC)
variable {n g r : ℕ}

def satisfies_polynomial_system_1 {ι κ : Type} (A : Matrix ι κ ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
section
variable {ι κ κ' : Type} {A : Matrix ι κ ℚ} {B : Matrix κ κ' ℚ} {c : ℚ}
theorem satisfies_polynomial_system_1.mul [Fintype κ] (a : satisfies_polynomial_system_1 A) (b : satisfies_polynomial_system_1 B) : satisfies_polynomial_system_1 (A * B) := fun i j => Subring.sum_mem _ fun k _ => mul_mem (a i k) (b k j)
theorem satisfies_polynomial_system_1.smul (a : satisfies_polynomial_system_1 A) (h : c ∈ (Int.castRingHom ℚ).range) : satisfies_polynomial_system_1 (c • A) := fun i j => mul_mem h (a i j)
theorem satisfies_polynomial_system_1.exi_106 (a : satisfies_polynomial_system_1 A) : satisfies_polynomial_system_1 (-A) := fun i j => neg_mem (a i j)
theorem satisfies_polynomial_system_1.trdeg_of_independent_coordinate_polynomials (a : satisfies_polynomial_system_1 A) : satisfies_polynomial_system_1 Aᵀ := fun i j => a j i
theorem eq_zero_of_pairing_vanishes : satisfies_polynomial_system_1 (0 : Matrix ι κ ℚ) := fun _ _ => zero_mem _
theorem map_zeta_ratio_inv_action [DecidableEq ι] : satisfies_polynomial_system_1 (1 : Matrix ι ι ℚ) := fun i j => by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem polynomial_system_iff_exists_matrix {A : upper_half_plane_relation g ℚ} : satisfies_polynomial_system_1 A ↔ ∃ B, A = exists_derivation_over_algebraic_extension B := ⟨fun h => by
  choose B e using fun i j => RingHom.mem_range.1 (h i j)
  exact ⟨of B, Matrix.ext fun i j => (e i j).symm⟩, fun ⟨B, e⟩ i j => ⟨B i j, by rw [e]; rfl⟩⟩
theorem map_symplectic_matrix (K : Type) [Field K] : (J (Fin g) ℤ).map (Int.castRingHom K) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem symplectic_matrix_satisfies_system : satisfies_polynomial_system_1 (J (Fin g) ℚ) := polynomial_system_iff_exists_matrix.2 ⟨_, (map_symplectic_matrix ℚ).symm⟩
theorem polynomial_system_matrix_combination {a v v' S c d} (ha : satisfies_polynomial_system_1 a) (wed_100 : satisfies_polynomial_system_1 v) (hv' : satisfies_polynomial_system_1 v') (hS : satisfies_polynomial_system_1 S) (hc : satisfies_polynomial_system_1 c) (hd : satisfies_polynomial_system_1 d) :
    satisfies_polynomial_system_1 (eval_sum_elim_eq_algebra_map_mul a v v' S c d : upper_half_plane_relation (g + r) ℚ) := fun i j => by
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
  simp only [eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j
  exacts [ha _ _, zero_mem _, wed_100 _ _, hv' _ _, hc _ _, hS _ _, zero_mem _, zero_mem _, hd _ _]
theorem satisfies_polynomial_system_bounded_aeval {c : ℚ} {v : is_projective_tensor_power g r ℚ} (h : c ∈ (Int.castRingHom ℚ).range) (wed_100 : satisfies_polynomial_system_1 v) : satisfies_polynomial_system_1 (bounded_aeval_of_common_denominator c 0 v 0) :=
  polynomial_system_matrix_combination eq_zero_of_pairing_vanishes wed_100 (wed_100.trdeg_of_independent_coordinate_polynomials.mul symplectic_matrix_satisfies_system).exi_106 eq_zero_of_pairing_vanishes (map_zeta_ratio_inv_action.smul (neg_mem h)) (map_zeta_ratio_inv_action.smul h)
section
variable (K : Type) [Field K] [CharZero K]
theorem laurent_compatible_iff_fix_low {β : GermExpressionBound (g + r)} : laurent_series_compatible β ↔ ∀ j, β.1.map (Int.cast : ℤ → K) *ᵥ low K g j = low K g j :=
  forall_congr' fun j => by
    simp only [low, mulVec_single_one, funext_iff, col_apply, map_apply, Pi.single_apply]
    refine forall_congr' fun i => ?_
    split_ifs <;> norm_cast
theorem substitution_mem_of_mem_span {B : upper_half_plane_relation g ℤ} : B ∈ symplecticGroup (Fin g) ℤ ↔ B.map (Int.cast : ℤ → K) ∈ symplecticGroup (Fin g) K := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff', ← map_symplectic_matrix K, ← (Matrix.map_injective (f := Int.castRingHom K) Int.cast_injective).eq_iff]
  simp only [Matrix.map_mul]
  rfl
end

theorem conj (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (M : block_coordinate_linearity_and_recovery) (M2 : matrix_translation_half_bound) (analytic_index_list_1 : upper_half_plane_action_laws) {φ : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} (h : SurjectiveParabolicLieEndomorphism φ)
    (i0 : ∀ A, rational_block_condition A → φ A = 0 → A = 0) (sum_imaginary_smul_eq : ∀ A, rational_block_condition A → satisfies_polynomial_system_1 A → satisfies_polynomial_system_1 (φ A)) (twm_100 : ∃ B, satisfies_polynomial_system_1 B ∧ φ (quotient_curve_label g r) = quotient_curve_label g r + (2 : ℚ) • B)
    (mollify_support_and_fderiv : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ A, rational_block_condition A → is_admissible_matrix.transfer_invariant_valuation_predicate T = toC A → ∃ T' ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.transfer_invariant_valuation_predicate T' = toC (φ A)) :
    ∃ β : GermExpressionBound (g + r), laurent_series_compatible β ∧ ∀ A, rational_block_condition A → φ A * exists_derivation_over_algebraic_extension β.1 = exists_derivation_over_algebraic_extension β.1 * A := by
  rcases r with _ | r
  · have matrix_family_bilinear_form : ∀ A : upper_half_plane_relation (g + 0) ℚ, PlaceSpecialization A → rational_block_condition A := fun A a => ⟨a, 0, fun j => j.elim0⟩
    have pu : ∀ A : upper_half_plane_relation (g + 0) ℂ, algebraic_descent_of_valuation_tests A = A := fun A => by ext (i | i) (j | j) <;> rfl
    have gc : ∀ T ∈ theta_coordinate_value_pow_four_transform g 0, is_admissible_matrix.transfer_invariant_valuation_predicate T = is_admissible_matrix.exists_nonzero_twisted_power_sum (SiegelGeometry.complex_of_rooted_direction_system T) := fun T t => (pu _).symm.trans
      ((congrArg algebraic_descent_of_valuation_tests (analytic_index_list_1 g 0 T t).2.2.1).trans ((M g 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
    have definable_coordinate_bounds : ∀ A : upper_half_plane_relation (g + 0) ℚ, is_admissible_matrix.exists_nonzero_twisted_power_sum (toR A) = toC A := fun A => by ext; simp [is_admissible_matrix.exists_nonzero_twisted_power_sum, toR, toC]
    obtain ⟨β, e⟩ := coordinate_neighborhood.paired_bounds_of_parity_reduction l1 exists_square_decomposition_of_quartic φ (fun A a => (h.par A (matrix_family_bilinear_form A a)).1) (fun A B a b => h.exists_integral_commutator_expansion A B (matrix_family_bilinear_form A a) (matrix_family_bilinear_form B b))
      (fun B b => (h.lie_bracket_intertwining B (matrix_family_bilinear_form B b)).imp fun A a => ⟨a.1.1, a.2⟩) (fun A a => i0 A (matrix_family_bilinear_form A a)) (fun Y ⟨y, τ, t, e⟩ => by
        obtain ⟨T, t', e'⟩ := mollify_support_and_fderiv τ ⟨t.1, t⟩ Y (matrix_family_bilinear_form Y y) (by rw [gc τ ⟨t.1, t⟩, e, definable_coordinate_bounds])
        rw [gc T t', ← definable_coordinate_bounds] at e'
        exact ⟨(h.par Y (matrix_family_bilinear_form Y y)).1, T, t'.2, Matrix.map_injective ofReal_injective e'⟩)
      fun A a => polynomial_system_iff_exists_matrix.1 (sum_imaginary_smul_eq _ (matrix_family_bilinear_form _ (finite_span_of_bounded_images (Int.castRingHom ℚ) a)) (polynomial_system_iff_exists_matrix.2 ⟨A, rfl⟩))
    exact ⟨β, fun j => j.elim0, fun A a => e A a.1⟩
  obtain ⟨γ, s, b, S, q, e, wed_100, H⟩ := exi_138 M 0 h M2
  obtain ⟨B, projective_reduction_family, eB⟩ := twm_100
  have h_loc_6982 : satisfies_polynomial_system_1 γ := fun i k => by
    have := congrFun₂ (wed_100 (single k 0 1)) i 0
    rw [mul_single_apply_same, mul_one] at this
    exact this ▸ sum_imaginary_smul_eq _ (P M 0 _ dependent_of_analytic_membership isSymm_zero) (satisfies_polynomial_system_bounded_aeval (zero_mem _) fun i j => by
      rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) _ _
  obtain rfl : b = (2 : ℚ) • complex_coordinate_components B := by simpa [quotient_curve_label, projective_coordinates_eq] using congrArg complex_coordinate_components (e.symm.trans eB)
  obtain rfl : S = (2 : ℚ) • pS B := by simpa [quotient_curve_label, projection_bounded_eval] using congrArg pS (e.symm.trans eB)
  have mixed_monomial_coordinate : satisfies_polynomial_system_1 (complex_coordinate_components B) := fun _ _ => projective_reduction_family _ _
  have analytic_action_of_algebraic_data := mixed_monomial_coordinate.smul (c := 2) ⟨2, rfl⟩
  obtain ⟨β, eβ⟩ := polynomial_system_iff_exists_matrix.1 (show satisfies_polynomial_system_1 (rel_index_bound_and_finite_cover γ ((2 : ℚ) • complex_coordinate_components B) ((2 : ℚ)⁻¹ • (2 : ℚ) • pS B)) from
    polynomial_system_matrix_combination h_loc_6982 analytic_action_of_algebraic_data ((analytic_action_of_algebraic_data.trdeg_of_independent_coordinate_polynomials.mul symplectic_matrix_satisfies_system).mul h_loc_6982).exi_106 (by
      rw [Matrix.mul_smul, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
      exact fun i j => sub_mem (projective_reduction_family _ _) ((analytic_action_of_algebraic_data.trdeg_of_independent_coordinate_polynomials.mul symplectic_matrix_satisfies_system).mul mixed_monomial_coordinate i j)) map_zeta_ratio_inv_action map_zeta_ratio_inv_action)
  obtain ⟨p1, p2⟩ := (((M2 g (r + 1)).1 ℚ).1 _).2 ⟨γ, s, _, _, q.smul _, eβ.symm⟩
  exact ⟨⟨β, (substitution_mem_of_mem_span ℚ).2 p1⟩, (laurent_compatible_iff_fix_low ℚ).2 p2, eβ ▸ H⟩

variable {𝔲 : is_admissible_matrix.Sub r} {D : ApproximateRootTranslations n} {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} {β β' : GermExpressionBound (g + r)} {a a' : transform_compatible n ℤ}
section
variable (K : Type) [Field K] [CharZero K]
theorem representation_rat_cast (x : complex_coordinate_condition n ℚ) : exi_111 ρ K (derivation_valuation_bound_mono K x) = (ρ x).map Rat.cast := by
  have : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul]
  rw [this]
  ext i j
  simp [exi_111, Fintype.linearCombination_apply, Matrix.sum_apply, derivation_valuation_bound_mono]
theorem rat_cast_int_matrix_mul_vec (a : transform_compatible n ℤ) (x : complex_coordinate_condition n ℚ) : derivation_valuation_bound_mono K (a.map Int.cast *ᵥ x) = a.map Int.cast *ᵥ derivation_valuation_bound_mono K x :=
  funext fun i => by simp [derivation_valuation_bound_mono, mulVec, dotProduct]
theorem derivation_mul_vec_identity (x y : complex_coordinate_condition n ℚ) : derivation_valuation_bound_mono K (ad D.L ℚ x *ᵥ y) = ad D.L K (derivation_valuation_bound_mono K x) *ᵥ derivation_valuation_bound_mono K y :=
  funext fun i => ((Rat.castHom K).map_mulVec _ y i).trans (by rw [S.map_matrix_ad]; rfl)
theorem exists_bounded_integer_scaling : Function.Injective (derivation_valuation_bound_mono K : complex_coordinate_condition n ℚ → _) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
omit [CharZero K] in
theorem is_transcendence_basis_sum_elim {f : complex_coordinate_condition n K →ₗ[K] upper_half_plane_relation g K} {a : transform_compatible n K} {p : upper_half_plane_relation g K} (h : ∀ i, f (a *ᵥ Pi.single i 1) * p = p * f (Pi.single i 1))
    (x : complex_coordinate_condition n K) : f (a *ᵥ x) * p = p * f x := by
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]
end
theorem cast_int_mul_vec (a : transform_compatible n ℤ) (b : complex_coordinate_condition n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a *ᵥ b) = a.map Int.cast *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b := funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]
variable (ρ) in
def CanonicalAnticommutationRelations (β : GermExpressionBound (g + r)) (a : transform_compatible n ℤ) : Prop := ∀ x, ρ (a.map Int.cast *ᵥ x) * exists_derivation_over_algebraic_extension β.1 = exists_derivation_over_algebraic_extension β.1 * ρ x
theorem CanonicalAnticommutationRelations.mul (h : CanonicalAnticommutationRelations ρ β a) (h' : CanonicalAnticommutationRelations ρ β' a') : CanonicalAnticommutationRelations ρ (β * β') (a * a') := fun x => by
  rw [show (a * a').map (Int.cast : ℤ → ℚ) = a.map Int.cast * a'.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℚ),
    ← mulVec_mulVec, show exists_derivation_over_algebraic_extension (β * β').1 = exists_derivation_over_algebraic_extension β.1 * exists_derivation_over_algebraic_extension β'.1 from germ_value_mul _ _, ← mul_assoc, h, mul_assoc, h', mul_assoc]
theorem exists_uniform_adjoint_residual_bound (β : GermExpressionBound g) : exists_derivation_over_algebraic_extension β.1 * exists_derivation_over_algebraic_extension (β⁻¹).1 = 1 ∧ exists_derivation_over_algebraic_extension (β⁻¹).1 * exists_derivation_over_algebraic_extension β.1 = 1 :=
  ⟨(germ_value_mul _ _).symm.trans ((congrArg (exists_derivation_over_algebraic_extension ·.1) (mul_inv_cancel β)).trans extension_map_one),
    (germ_value_mul _ _).symm.trans ((congrArg (exists_derivation_over_algebraic_extension ·.1) (inv_mul_cancel β)).trans extension_map_one)⟩
theorem CanonicalAnticommutationRelations.exi_104 {γ : matrix_transformation_group n} (h : CanonicalAnticommutationRelations ρ β γ.1) : CanonicalAnticommutationRelations ρ β⁻¹ (γ⁻¹).1 := fun x => by
  have := h (exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ *ᵥ x)
  rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec] at this
  rw [← one_mul (ρ _ * _), ← (exists_uniform_adjoint_residual_bound β).2, mul_assoc, ← mul_assoc (exists_derivation_over_algebraic_extension β.1), ← this, mul_assoc, (exists_uniform_adjoint_residual_bound β).1, mul_one]
theorem relations_one_iff_invariant : CanonicalAnticommutationRelations ρ 1 a ↔ ∀ x, ρ (a.map Int.cast *ᵥ x) = ρ x := forall_congr' fun x => by
  rw [show exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 from extension_map_one, mul_one, one_mul]
theorem CanonicalAnticommutationRelations.ad (K : Type) [Field K] [CharZero K] (p : laurent_series_compatible β) (h : CanonicalAnticommutationRelations ρ β a) : period_map_absolute_value_bound ρ K (β.1.map Int.cast) (a.map Int.cast) :=
  ⟨(substitution_mem_of_mem_span K).1 β.2, (laurent_compatible_iff_fix_low K).1 p, is_transcendence_basis_sum_elim K fun i => by
    have := congrArg (·.map (Rat.castHom K)) (h (Pi.single i 1))
    simp only [Matrix.map_mul] at this
    rw [show (Pi.single i 1 : complex_coordinate_condition n K) = derivation_valuation_bound_mono K (Pi.single i 1) from funext fun j => by by_cases e : j = i <;> simp [derivation_valuation_bound_mono, e],
      ← rat_cast_int_matrix_mul_vec, representation_rat_cast, representation_rat_cast, show β.1.map (Int.cast : ℤ → K) = (exists_derivation_over_algebraic_extension β.1).map (Rat.castHom K) by ext; simp [exists_derivation_over_algebraic_extension]]
    exact this⟩
theorem exists_matrix_satisfying_relations (Q : Int_100 𝔲 D ρ) (p : laurent_series_compatible β) (p' : laurent_series_compatible β⁻¹) : ∃ a, CanonicalAnticommutationRelations ρ β a := by
  have s : (exists_derivation_over_algebraic_extension (β⁻¹).1)ᵀ * J _ ℚ * exists_derivation_over_algebraic_extension (β⁻¹).1 = J _ ℚ := SymplecticGroup.mem_iff'.1 ((substitution_mem_of_mem_span ℚ).1 (β⁻¹).2)
  have s1 : J _ ℚ * exists_derivation_over_algebraic_extension β.1 = (exists_derivation_over_algebraic_extension (β⁻¹).1)ᵀ * J _ ℚ := by rw [← s, mul_assoc, (exists_uniform_adjoint_residual_bound β).2, mul_one, s]
  have s2 : (exists_derivation_over_algebraic_extension β.1)ᵀ * J _ ℚ = J _ ℚ * exists_derivation_over_algebraic_extension (β⁻¹).1 := by
    have := congrArg transpose s1
    rwa [transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg, neg_mul, neg_inj] at this
  have : ∀ i, ∃ b, ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) = exists_derivation_over_algebraic_extension β.1 * ρ (Pi.single i 1) * exists_derivation_over_algebraic_extension (β⁻¹).1 := fun i => by
    obtain ⟨B, eB⟩ := (Q.int (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, e]⟩
    obtain ⟨u, c, v⟩ := (Q.mem_adjoin_iff_exists_preimage _).2 ⟨Pi.single i 1, rfl⟩
    obtain ⟨x, e⟩ := (Q.mem_adjoin_iff_exists_preimage (exists_derivation_over_algebraic_extension β.1 * ρ (Pi.single i 1) * exists_derivation_over_algebraic_extension (β⁻¹).1)).1 ⟨by
      rw [PlaceSpecialization, transpose_mul, transpose_mul, mul_assoc, mul_assoc, s2, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), s1,
        ← mul_assoc _ (J _ ℚ), mul_assoc _ (J _ ℚ) (ρ _), mul_assoc _ (J _ ℚ * _), ← mul_add, ← add_mul, u, zero_mul, mul_zero], c, fun j => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show exists_derivation_over_algebraic_extension (β⁻¹).1 *ᵥ _ = _ from (laurent_compatible_iff_fix_low ℚ).1 p' j, v, mulVec_smul,
        show exists_derivation_over_algebraic_extension β.1 *ᵥ _ = _ from (laurent_compatible_iff_fix_low ℚ).1 p j]⟩
    obtain ⟨b, rfl⟩ := (Q.int x).2 ⟨β.1 * B * (β⁻¹).1, by rw [e, eB, germ_value_mul, germ_value_mul]⟩
    exact ⟨b, e⟩
  choose b hb using this
  refine ⟨(of b)ᵀ, is_transcendence_basis_sum_elim ℚ fun i => ?_⟩
  rw [mulVec_single_one]
  change ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b i)) * _ = _
  rw [hb, mul_assoc, (exists_uniform_adjoint_residual_bound β).2, mul_one]
theorem exists_compatible_matrix_transform (M2 : matrix_translation_half_bound) (Q : Int_100 𝔲 D ρ) (β : GermExpressionBound (g + r)) (p : laurent_series_compatible β) : ∃ γ : matrix_transformation_group n, CanonicalAnticommutationRelations ρ β γ.1 := by
  obtain ⟨G, hG⟩ := (M2 g r).2.1
  have p' := (hG _).1 (G.inv_mem ((hG β).2 p))
  obtain ⟨a, h⟩ := exists_matrix_satisfying_relations Q p p'
  obtain ⟨a', h'⟩ := exists_matrix_satisfying_relations Q p' (by rwa [inv_inv])
  have e : a * a' = 1 := Matrix.map_injective (Int.cast_injective (α := ℚ)) (exists_complex_absolute_value fun x => by
    have := h.mul h'
    rw [mul_inv_cancel, relations_one_iff_invariant] at this
    simpa using Q.inj (this x))
  exact ⟨⟨a, a', e, mul_eq_one_comm.1 e⟩, h⟩
theorem real_matrix_of_congruent_lift (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (M : block_coordinate_linearity_and_recovery) (M2 : matrix_translation_half_bound) (analytic_index_list_1 : upper_half_plane_action_laws) (Q : Int_100 𝔲 D ρ) {μ₀} (pt : ∀ μ, μ ∈ prime_quotient_substitution_relations D μ₀ ↔ ∃ T, EtaleSolution ρ T μ)
    {δ : matrix_transformation_group n} (h : real_matrix_condition D μ₀ (exists_congruent_lift_of_small_coordinates ℝ δ)) {z} (hz : exists_congruent_lift_of_small_coordinates ℚ δ *ᵥ D.w = D.w + (2 : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z) : ∃ β, laurent_series_compatible β ∧ CanonicalAnticommutationRelations ρ β δ.1 := by
  obtain ⟨l, hl⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.inj)
  obtain ⟨φ, e⟩ : ∃ φ : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ, ∀ x, φ (ρ x) = ρ (exists_congruent_lift_of_small_coordinates ℚ δ *ᵥ x) :=
    ⟨ρ ∘ₗ (exists_congruent_lift_of_small_coordinates ℚ δ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => ρ (exists_congruent_lift_of_small_coordinates ℚ δ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  have pr : ∀ x, rational_block_condition (ρ x) := fun x => (Q.mem_adjoin_iff_exists_preimage _).2 ⟨x, rfl⟩
  have ite_101 : (2 * I : ℂ) ≠ 0 := by simp
  refine (conj l1 exists_square_decomposition_of_quartic M M2 analytic_index_list_1 (φ := φ) ⟨fun A s => ?_, fun A B s s' => ?_, fun A s => ?_, fun S q => ?fx⟩ (fun A s z => ?_) (fun A s z => ?_)
    ⟨-ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z), (polynomial_system_iff_exists_matrix.2 ((Q.int _).1 ⟨z, rfl⟩)).exi_106, by
      rw [← neg_neg (quotient_curve_label g r), ← Q.w, map_neg, e, hz, map_add, map_smul, neg_add, smul_neg]⟩
    fun T t A s c => ?_).imp fun β q => ⟨q.1, fun x => (congrArg (· * _) (e x).symm).trans (q.2 _ (pr x))⟩
  case fx =>
    obtain ⟨x, ex⟩ := (Q.mem_adjoin_iff_exists_preimage _).1 (P M 0 0 dependent_of_analytic_membership q)
    have : ad D.L ℚ D.w *ᵥ x = (2 : ℚ) • x := Q.inj (by
      rw [Q.exists_integral_commutator_expansion, Q.w, map_smul, ex, neg_mul, mul_neg, neg_sub_neg, quotient_curve_label, blm_100 M dependent_of_analytic_membership, smul M]; simp [bilinear_zero_and_self])
    rw [← ex, e, exists_bounded_integer_scaling ℝ ((rat_cast_int_matrix_mul_vec ℝ _ x).trans (h.2.2.1 _ (show ad D.L ℝ _ *ᵥ _ = _ by
      rw [← derivation_mul_vec_identity, this]; ext; simp [derivation_valuation_bound_mono])))]
  all_goals obtain ⟨x, rfl⟩ := (Q.mem_adjoin_iff_exists_preimage _).1 s
  · exact e x ▸ pr _
  · obtain ⟨y, rfl⟩ := (Q.mem_adjoin_iff_exists_preimage _).1 s'
    rw [← Q.exists_integral_commutator_expansion, e, e, e, ← Q.exists_integral_commutator_expansion]
    refine congrArg ρ (exists_bounded_integer_scaling ℝ ?_)
    rw [rat_cast_int_matrix_mul_vec, derivation_mul_vec_identity, derivation_mul_vec_identity, rat_cast_int_matrix_mul_vec, rat_cast_int_matrix_mul_vec, mulVec_mulVec, h.2.1, mulVec_mulVec]
  · exact ⟨_, pr (exists_congruent_lift_of_small_coordinates ℚ δ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (lift_mul_inv_and_inv_mul δ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (lift_mul_inv_and_inv_mul δ).2, ← mulVec_mulVec, Q.inj ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero, map_zero]
  · obtain ⟨b, rfl⟩ := (Q.int x).2 (polynomial_system_iff_exists_matrix.1 z)
    exact e _ ▸ polynomial_system_iff_exists_matrix.2 ((Q.int _).1 ⟨_, (cast_int_mul_vec _ b).symm⟩)
  · obtain ⟨T', t', c'⟩ := (pt _).1 (h.2.2.2.le ⟨(2 * I : ℂ)⁻¹ • derivation_valuation_bound_mono ℂ x, (pt _).2 ⟨T, t, by
      rw [map_smul, smul_inv_smul₀ ite_101, representation_rat_cast]; exact c⟩, rfl⟩)
    refine ⟨T', t', ?_⟩
    beta_reduce at c'
    rw [c', e, mulVec_smul, map_smul, smul_inv_smul₀ ite_101, show (exists_congruent_lift_of_small_coordinates ℝ δ).map ofReal = δ.1.map Int.cast by ext; simp, ← rat_cast_int_matrix_mul_vec, representation_rat_cast]
    rfl

theorem radius_degree_of_closed_preimages (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (M : block_coordinate_linearity_and_recovery) (M2 : matrix_translation_half_bound) (analytic_index_list_1 : upper_half_plane_action_laws) (homogeneous_system_of_integral_extension : etale_solution_specialization_lift) (transfer_of_closed_preimages : even_theta_relations_condition_3) : radius_degree_condition := by
  rintro n g r 𝔲 D ρ T₀ μ₀ Q h₀ Λ hΛ ⟨G, hG⟩
  choose! A hA using exists_compatible_matrix_transform M2 Q
  obtain ⟨w, weighted_idempotent_presentation⟩ := (Q.int D.w).2 (polynomial_system_iff_exists_matrix.1 (Q.w ▸ (satisfies_polynomial_system_bounded_aeval (one_mem _) eq_zero_of_pairing_vanishes).exi_106))
  let t := fun k : Fin n → ZMod 2 => Classical.epsilon fun γ : matrix_transformation_group n => γ ∈ S.mem_valuation_subring_of_over D μ₀ ∧ (fun i => ((γ.1 *ᵥ w) i : ZMod 2)) = k
  refine ⟨⟨⟨⟨{γ | ∃ β ∈ Λ, CanonicalAnticommutationRelations ρ β γ.1}, fun ⟨β, b, h⟩ ⟨β', b', h'⟩ => ⟨_, Λ.mul_mem b b', h.mul h'⟩⟩,
    1, Λ.one_mem, relations_one_iff_invariant.2 fun x => by simp⟩, fun ⟨β, b, h⟩ => ⟨_, Λ.inv_mem b, h.exi_104⟩⟩,
    ⟨fun γ ⟨β, b, h⟩ => (transfer_of_closed_preimages n g r 𝔲 D ρ T₀ μ₀ Q h₀).1 _ _ (h.ad ℝ (hΛ β b)), Set.image2 (fun k β => t k * A β) Set.univ G,
      Set.finite_univ.image2 _ G.finite_toSet, fun γ h => ?_⟩,
    fun γ ⟨β, b, h⟩ => ⟨β, b, h.ad ℚ (hΛ β b)⟩, fun β b => ⟨A β, ⟨β, b, hA β (hΛ β b)⟩, (hA β (hΛ β b)).ad ℚ (hΛ β b)⟩⟩
  obtain ⟨k, h1, h2⟩ : ∃ k, t k ∈ S.mem_valuation_subring_of_over D μ₀ ∧ (fun i => (((t k).1 *ᵥ w) i : ZMod 2)) = fun i => ((γ.1 *ᵥ w) i : ZMod 2) :=
    ⟨_, Classical.epsilon_spec (p := fun γ' : matrix_transformation_group n => γ' ∈ S.mem_valuation_subring_of_over D μ₀ ∧ (fun i => ((γ'.1 *ᵥ w) i : ZMod 2)) = _) ⟨γ, h, rfl⟩⟩
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun h2 i)
  have e : exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w = exists_congruent_lift_of_small_coordinates ℚ (t k) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w + (2 : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z := by
    rw [← cast_int_mul_vec, ← cast_int_mul_vec]
    funext i
    simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast eq_add_of_sub_eq' (hz i)
  obtain ⟨β, p, q⟩ := real_matrix_of_congruent_lift l1 exists_square_decomposition_of_quartic M M2 analytic_index_list_1 Q (homogeneous_system_of_integral_extension n g r 𝔲 D ρ T₀ μ₀ Q h₀).2 ((S.mem_valuation_subring_of_over D μ₀).mul_mem ((S.mem_valuation_subring_of_over D μ₀).inv_mem h1) h)
    (z := ((t k)⁻¹).1 *ᵥ z) (by
      rw [weighted_idempotent_presentation, lift_mul_eq_lift_add, ← mulVec_mulVec, e, mulVec_add, mulVec_mulVec, (lift_mul_inv_and_inv_mul _).2, one_mulVec, mulVec_smul, cast_int_mul_vec])
  obtain ⟨β', b, p', m⟩ := hG β p
  refine ⟨_, ⟨k, trivial, β', b, rfl⟩, _, m, ?_⟩
  rw [_root_.mul_inv_rev, mul_assoc]
  exact (hA β' p').exi_104.mul q
theorem exists_uniform_integral_span_bound (a : EmbeddingWeightHypotheses) : etale_solution_specialization_lift → even_theta_relations_condition_3 → radius_degree_condition := radius_degree_of_closed_preimages a.G.f.coefficient_norm_1 a.G.f.matrix_nondegenerate a.l.scalar_field_condition a.l.group_field_condition a.l.analytic_matrix_condition_20
end ArithmeticMatrix.matrix_analytic_at.ConjugateIntegralOrder
