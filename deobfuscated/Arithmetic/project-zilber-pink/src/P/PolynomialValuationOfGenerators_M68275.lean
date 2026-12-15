import P.AbsLieMatrixEntryLe_M65984
import P.FgAdjoinAndIsTranscendenceBasis_M77463

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra finite_scale_index.L
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials Gal_100)
open finite_scale_index.IntegralValuations
open fib_100 (representation_sequence_condition rational_matrix_bound_base map_mod_principal surjective_intertwiner_comp_automorphism parabolic_lie_automorphism_transform map_ad_mul_transform assemble_one_eq_one exists_integral_matrix_lift conjugate_period_lattice_iff_local scaled_compatibility_iff_intertwines map_mod_principal_mul map_rat_matrix_one rational_matrix_cast_injective)
theorem polynomial_valuation_of_generators {F : ℕ → ℕ} (G : PolynomialMethods.GradedFractionGenerators F) (transformed_chart_value : PolynomialMethods.M.analytic_regularity_1 F) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition F) : PolynomialMethods.M.multivariate_valuation_condition (PolynomialMethods.mem_succ_of_bounded_iteration F) := fun D 𝔱 R o definable_vector_combination => by
  classical
  have ch := G.exi_103 definable_vector_combination.1.1
  have nR : Fintype.card (Fin D.n) ≤ F R := ((Fintype.card_fin _).trans_le definable_vector_combination.1.2.1.1).trans ch.2.1
  obtain ⟨ρ, -, -, matrix_transform_bound_mono_1, -⟩ := transformed_chart_value D 𝔱 R o definable_vector_combination
  replace matrix_transform_bound_mono_1 : ∀ x y, PolynomialMethods.is_dependent_over_set (F R) (ρ.e x y) := fun x y => matrix_transform_bound_mono_1 x (y, ())
  obtain ⟨E, E', t, i, -, -, odd_box_size_mul_square, dg⟩ := exists_algebraic_projector_frame ρ
  obtain ⟨P, d₀, P', p1, p2, d0, d1, component_mul_projection_apply⟩ := PolynomialMethods.M.exists_bounded_rational_projection G definable_vector_combination.1.1 definable_vector_combination.1.2.1.1 definable_vector_combination.2.2.2
  replace component_mul_projection_apply : fib_100.pairing_condition_of_abs_det_le P' = (d₀ : ℚ) • P := component_mul_projection_apply
  let s := {z : ℂ | PolynomialMethods.is_dependent_over_set (F (F R)) z}
  have h_loc_19501 : ∀ x y, PolynomialMethods.is_dependent_over_set (F R) (E x y) := fun x y => odd_box_size_mul_square x y ▸ matrix_transform_bound_mono_1 _ _
  have h_loc_2057 := G.inst_matrix_inverse_regularity h_loc_19501 i nR
  have quadratic_form_eq_neg_trace := G.valuation_matrix_mul (G.valuation_matrix_mul (E := Eᵀ) (E' := scaled_mul_mem_filtration D.L ℂ) (fun x y => h_loc_19501 y x) (fun x y => PolynomialMethods.AckermannBounds_1.exists_int_eq_coordinate (PolynomialMethods.M.abs_lie_matrix_entry_le G definable_vector_combination.1 x y) (by omega)) nR)
    (E' := E) (fun x y => (h_loc_19501 x y).up) (by omega)
  refine PolynomialMethods.M.analytic_parametrization_mono (PolynomialMethods.M.analytic_parametrization_and (coordinate_bound_of_growth.sum_mul_vec_smul (F (F R))) (PolynomialMethods.M.analytic_parametrization_of_fin_condition (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.eventually_ring_hom_of_subalgebra h_loc_19501) (PolynomialMethods.M.eventually_ring_hom_of_subalgebra h_loc_2057))
    (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.eventually_ring_hom_forall fun x => PolynomialMethods.M.eventually_ring_hom_forall fun y => PolynomialMethods.M.eventually_mem_of_is_algebraic (matrix_transform_bound_mono_1 x y))
      (PolynomialMethods.M.eventually_ring_hom_forall fun x => PolynomialMethods.M.eventually_ring_hom_forall fun y => PolynomialMethods.M.eventually_mem_of_is_algebraic (PolynomialMethods.AckermannBounds_1.dependent_inv (quadratic_form_eq_neg_trace x y)))))))
        fun p v hp exi_138 ⟨sum_mul_vec_smul, ⟨a, a'⟩, definable_eq, coordinate_condition_of_hypersurfaces⟩ u u' j w transcendence_basis_specialization_step => ?_
  replace exi_138 : d₀ < p ∧ 3 < p := by omega
  have ap : ∀ j : ℕ, ∀ x ∈ IntermediateField.adjoin ℚ s, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := fun j => by
    induction j with
    | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
    | succ j r =>
      intro x m m'
      obtain ⟨k, y, q, e⟩ := sum_mul_vec_smul x m m'
      obtain ⟨k', y', q', e'⟩ := r y (Set.mem_of_eq_of_mem (eq_div_of_mul_eq (Nat.cast_ne_zero.2 hp.ne_zero) (by rw [e]; ring))
        (div_mem (sub_mem m (intCast_mem _ k)) (natCast_mem _ p))) q
      exact ⟨k + p * k', y', q', by rw [e, e']; push_cast; ring⟩
  have s1 : ∀ z, PolynomialMethods.is_dependent_over_set (F (F R)) z → z ∈ IntermediateField.adjoin ℚ s := fun z h => IntermediateField.subset_adjoin ℚ s h
  clear ch d1 nR
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ valuation_int_eq_one_of_prime_not_dvd hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have bounded_bilinear_relation_complexity : intermediate_field_of_polynomial_hypotheses P = (d₀ : ℂ)⁻¹ • intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le P') := by
    rw [show pairing_condition_of_abs_det_le P' = _ from component_mul_projection_apply, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have exists_orbit_parameters : (d₀ : ℂ)⁻¹ ∈ v.V := mem_of_valuation_le_one_1 (by simp [un d₀ d0 exi_138.1])
  have relation_term_family : LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses P) := by rw [bounded_bilinear_relation_complexity]; exact (labelled_rows_of_integral_transform P').smul exists_orbit_parameters
  have mem_subfield_of_algebraic_sequence : v.V.valuation 2 = 1 := un 2 two_pos (by omega)
  have is_compatible_lie_extension := pow_pos hp.pos (j + 1)
  have h_loc_21154 : ((p ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have πs : ∀ {x}, ((p ^ (j + 1) : ℕ) : ℂ)⁻¹ * x ∈ v.V → v.V.valuation x < 1 := fun {x} h => by
    have := cont_diff_at_smul_fderiv_apply (mul_mem (pow_mem (natCast_mem _ p) j) h) v.lt
    rwa [← mul_assoc, ← pow_succ', ← Nat.cast_pow, mul_inv_cancel_left₀ h_loc_21154] at this
  replace ap := ap (j + 1)
  rw [← Nat.cast_pow] at ap
  have fin := w.c _ _ is_compatible_lie_extension (pow_dvd_pow p j.le_succ)
  have pj : ∀ {X : transform_compatible D.n ℂ}, inv_smul_labelled_row_array v (p ^ (j + 1) : ℕ) X → inv_smul_labelled_row_array v (p ^ j : ℕ) X := fun h => by
    have := h.smul (natCast_mem _ p)
    rwa [smul_smul, pow_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne_zero)] at this
  generalize p ^ (j + 1) = N at *
  have i' := mul_eq_one_comm.1 i
  have common_divisor_coordinates := fun σ => dg _ _ (ρ.wt σ)
  have normalized_coordinate_ratio : ∀ x ∈ exists_uniform_bound_of_small_sq_integral 𝔱, intermediate_field_of_polynomial_hypotheses P *ᵥ x = x := fun x m => (scalar_extension_image_eq_map (B := 1) (by simpa using p2) x m).trans (by rw [transform_single_one, one_mulVec])
  have exists_witt_lift : ∀ s' : Fin ρ.r → ℂ, (∀ σ, s' σ ∈ IntermediateField.adjoin ℚ s ∧ v.V.valuation (s' σ) = 1 ∧ v.V.valuation (s' σ + 1) = 1) →
      ∃ (d : ℕ) (θ : transform_compatible D.n ℚ) (l : Fin ρ.r → ℂ), d.Coprime p ∧ WeightedPullbackData D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧
        (∀ k, intermediate_field_of_polynomial_hypotheses θ *ᵥ ρ.e k = l k.1 ^ (1 - (k.2.1 : ℤ)) • ρ.e k) ∧ ∀ σ, (N : ℂ)⁻¹ * (l σ - s' σ) ∈ v.V := fun s' h => by
    let x := ∑ σ, ((s' σ - 1) / (s' σ + 1)) • ρ.e (σ, 1)
    choose b y m e using fun k => ap (∑ σ, _ * ρ.e (σ, 1) k) (sum_mem fun σ _ => mul_mem (div_mem (sub_mem (h σ).1 (one_mem _))
      (add_mem (h σ).1 (one_mem _))) (s1 _ ((matrix_transform_bound_mono_1 _ k).up (G.m768693 _)))) (sum_mem fun σ _ =>
        mul_mem (mul_mem (sub_mem (mem_of_valuation_le_one_1 (h σ).2.1.le) (one_mem _)) (mem_of_valuation_le_one_1 (by simp [(h σ).2.2]))) (definable_eq _ _))
    have norm_bound_operator_action := (o.1.2.1 _).1 (p1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))
    obtain ⟨α, z⟩ : ∃ α : Fin ρ.r → ℂ, ∀ k, intermediate_field_of_polynomial_hypotheses (ad D.L ℚ (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)) *ᵥ ρ.e k = (α k.1 * (1 - (k.2.1 : ℂ))) • ρ.e k :=
      ⟨fun σ => ρ.e.repr (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))) (σ, 1), fun k => coeff_add_2 _ ▸ (InvariantTensorStabilizer.tor ρ.wt fun σ => by
        rw [ad_mul_vec_eq_neg_swap, ← coeff_add_2, scalar_extension_image_eq_map (B := 0) (by simpa using norm_bound_operator_action) _ (ρ.tor σ)]; simp).2 k.1 k.2⟩
    have c : ∀ σ, (N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) ∈ v.V := fun σ => by
      have q : intermediate_field_of_polynomial_hypotheses P *ᵥ y = (N : ℂ)⁻¹ • (x - block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))) := by
        rw [commuting_span_involution_bound, ← congrArg (· - _) (normalized_coordinate_ratio x (sum_mem fun σ _ => Submodule.smul_mem _ _ (ρ.tor σ))), ← mulVec_sub, ← mulVec_smul]
        exact congrArg _ (funext fun k => by simp [x, e, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, h_loc_21154])
      have := LabelledRowArray.ad (L := D.L) (relation_term_family.exi_110 m)
      rw [q, dg (ad D.L ℂ ((N : ℂ)⁻¹ • (x - block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))))) (fun k => (N : ℂ)⁻¹ * (((s' k.1 - 1) / (s' k.1 + 1) - α k.1) * (1 - (k.2.1 : ℂ)))) (fun k => by
        simp [ad_smul_of_comm_ring, ad_sub_1, ← coeff_add_2, x, ad_sum_1, smul_mulVec, sub_mulVec, sum_mulVec, z, ρ.wt, smul_smul, ← sub_smul, sub_mul]), row_array_diagonal_iff i a a'] at this
      simpa using this (t.symm (σ, 0))
    have n : ∀ σ, v.V.valuation (1 - α σ) = 1 ∧ v.V.valuation (1 + α σ) = 1 := fun σ => by
      obtain ⟨-, h1, h2⟩ := h σ
      have := ne_zero_of_valuation_one h2
      exact ⟨Eq.trans (congrArg _ (by field_simp; ring)) (valuation_add_eq_one_of_lt_one (x := 2 / (s' σ + 1)) (by simp [h2, mem_subfield_of_algebraic_sequence]) (πs (c σ))),
        Eq.trans (congrArg _ (by field_simp; ring)) (valuation_add_eq_one_of_lt_one (x := 2 * s' σ / (s' σ + 1)) (by simp [h1, h2, mem_subfield_of_algebraic_sequence])
          ((v.V.valuation.map_neg _).trans_lt (πs (c σ))))⟩
    have dt : ∀ (X : transform_compatible D.n ℚ) (l : _ → ℂ), (∀ k, v.V.valuation (l k) = 1) → (∀ k, intermediate_field_of_polynomial_hypotheses X *ᵥ ρ.e k = l k • ρ.e k) → X⁻¹ * X = 1 ∧
        LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses X) ∧ ∀ k, intermediate_field_of_polynomial_hypotheses X⁻¹ *ᵥ ρ.e k = (l k)⁻¹ • ρ.e k := fun X l h q => by
      have r : X⁻¹ * X = 1 := nonsing_inv_mul X (Ne.isUnit fun z => by
        have := (Rat.castHom ℂ).map_det X
        rw [z, map_zero, show (Rat.castHom ℂ).mapMatrix X = _ from dg _ _ q, det_mul_right_comm, i', one_mul, det_diagonal] at this
        exact Finset.prod_ne_zero_iff.2 (fun k _ => ne_zero_of_valuation_one (h _)) this.symm)
      refine ⟨r, dg _ _ q ▸ (row_array_diagonal_iff i a a').2 fun k => mem_of_valuation_le_one_1 (h _).le, fun k => ?_⟩
      rw [eq_inv_smul_iff₀ (ne_zero_of_valuation_one (h k)), ← mulVec_smul, ← q, mulVec_mulVec, ← matrix_lift_mul_2, r, transform_single_one, one_mulVec]
    obtain ⟨r, -, r'⟩ := dt (1 - ad D.L ℚ (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)) (fun k => 1 - α k.1 * (1 - (k.2.1 : ℂ))) (by
      rintro ⟨σ, k⟩
      fin_cases k <;> norm_num [n]) fun k => by
        rw [show intermediate_field_of_polynomial_hypotheses (1 - _) = intermediate_field_of_polynomial_hypotheses 1 - intermediate_field_of_polynomial_hypotheses _ from map_sub (Rat.castHom ℂ).mapMatrix _ _, transform_single_one, sub_mulVec, z, sub_smul, one_mulVec, one_smul]
    have g := cayley_lie_automorphism ρ r
    have f : ∀ a ∈ 𝔱, ((1 - ad D.L ℚ (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))) *ᵥ a = a := fun a m => by
      simpa only [← mulVec_mulVec, add_mulVec, sub_mulVec, norm_bound_operator_action a m, add_zero, sub_zero, one_mulVec] using congrArg (· *ᵥ a) r
    have q : ∀ k, intermediate_field_of_polynomial_hypotheses ((1 - ad D.L ℚ (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))) *ᵥ ρ.e k =
        ((1 + α k.1) / (1 - α k.1)) ^ (1 - (k.2.1 : ℤ)) • ρ.e k := fun k => by
      rw [matrix_lift_mul_2, show intermediate_field_of_polynomial_hypotheses (1 + _) = intermediate_field_of_polynomial_hypotheses 1 + intermediate_field_of_polynomial_hypotheses _ from map_add (Rat.castHom ℂ).mapMatrix _ _, transform_single_one, ← mulVec_mulVec, add_mulVec, z,
        one_mulVec, mulVec_add, mulVec_smul, r', smul_smul, ← add_smul]
      refine congrArg (· • _) ?_
      obtain ⟨σ, k⟩ := k
      fin_cases k <;> norm_num <;> ring
    generalize (1 - ad D.L ℚ (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b)) = θ at g f q
    obtain ⟨r, m1, r'⟩ := dt θ _ (fun k => by simp [n]) q
    obtain ⟨d, e0, e1, A, e2⟩ := exists_coprime_denominator_1 hp m1
    obtain ⟨d', symmetric_shear_conjugation, g1, A', g2⟩ := exists_coprime_denominator_1 hp (dt _ _ (fun k => by simp [n]) r').2.1
    have r1 := mul_eq_one_comm.1 r
    refine ⟨d * d', θ, fun σ => (1 + α σ) / (1 - α σ), e1.mul_left g1, weighted_pullback_self_iff.2 ⟨mul_pos e0 symmetric_shear_conjugation, r1, exists_alg_hom_of_same_relations o.1.1.2.2 g r1 f, exists_alg_hom_of_same_relations o.1.1.2.2 (g.exi_104 r1) r fun a m => by
      conv_lhs => rw [← f a m, mulVec_mulVec, r, one_mulVec], ⟨(d' : ℤ) • A, by rw [matrix_cast_smul, e2, smul_smul, mul_comm d]; push_cast; rfl⟩,
        (d : ℤ) • A', by rw [matrix_cast_smul, g2, smul_smul]; push_cast; rfl⟩, f, q, fun σ => ?_⟩
    have := ne_zero_of_valuation_one (h σ).2.2
    have := ne_zero_of_valuation_one (n σ).1
    rw [show _ * (_ - s' σ) = -((N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) * ((s' σ + 1) / (1 - α σ))) by field_simp; ring]
    exact neg_mem (mul_mem (c σ) (mem_of_valuation_le_one_1 (by simp [n, (h σ).2.2])))
  have fx : ∀ k, rational_matrix_bound_base u *ᵥ fib_100.skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P' *ᵥ Pi.single k 1)) = fib_100.skew_adjoint_of_hermitian_contraction (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P' *ᵥ Pi.single k 1)) := fun k => (fib_100.mul_vec_skew_adjoint_eq w.c).1 (transcendence_basis_specialization_step _ (by
    rw [fib_100.int_mul_vec_cast_rat, component_mul_projection_apply, smul_mulVec]; exact 𝔱.smul_mem _ (p1 _)))
  have mU := labelled_rows_of_integral_transform (S := v.V.toSubring) (u N)
  have c1 : inv_smul_labelled_row_array v N ((intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)) - 1) * intermediate_field_of_polynomial_hypotheses P) := by
    have := (conjugate_lattice_valuation_bound (v := v) (A := u N * P') (B := P') fun x y => by
      simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using (fib_100.residue_transform_compatibility w.c).2 (fx y) N is_compatible_lie_extension x).smul exists_orbit_parameters
    rwa [smul_comm, coordinate_map_mul_vec, matrix_lift_mul_2, ← sub_one_mul, ← mul_smul_comm, ← bounded_bilinear_relation_complexity] at this
  have c2 : ∀ σ, inv_smul_labelled_row_array v N (intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)) * ad D.L ℂ (ρ.e (σ, 1)) - ad D.L ℂ (ρ.e (σ, 1)) * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N))) := fun σ => by
    rw [← normalized_coordinate_ratio _ (ρ.tor σ), bounded_bilinear_relation_complexity, pi_eq_sum_univ' (ρ.e _)]
    simp only [inv_smul_labelled_row_array, mulVec_sum, mulVec_smul, smul_mulVec, ad_sum_1, ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_comm (N : ℂ)⁻¹]
    intro x y
    rw [Matrix.sum_apply]
    refine sum_mem fun k _ => (LabelledRowArray.smul (LabelledRowArray.smul ?_ exists_orbit_parameters) (definable_eq _ _)) x y
    have e : pairing_condition_of_abs_det_le (ad D.L ℤ (P' *ᵥ Pi.single k 1)) = ((1 : ℕ) : ℚ) • ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P' *ᵥ Pi.single k 1)) :=
      (map_matrix_ad (Int.castRingHom ℚ) _).trans (one_smul ℚ _).symm
    have := conjugate_lattice_valuation_bound (v := v) (conjugate_period_lattice_of_smul w.c w.c (by rw [← fib_100.adjoint_reduction_eq, w.h, fx]) e e is_compatible_lie_extension)
    rwa [coordinate_map_mul_vec, coordinate_map_mul_vec, matrix_lift_mul_2, matrix_lift_mul_2, e, Nat.cast_one, one_smul, coeff_add_2, show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P' *ᵥ Pi.single k 1))) = intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le P') *ᵥ Pi.single k 1 from
      funext fun x => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]] at this
  have curve_point_vanishing_of_fiber_hypotheses : inv_smul_labelled_row_array v N ((intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)))ᵀ * scaled_mul_mem_filtration D.L ℂ * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)) - scaled_mul_mem_filtration D.L ℂ) := by
    have := conjugate_lattice_valuation_bound (v := v) ((conjugate_period_lattice_iff_local ((representation_sequence_condition.mul (u := fun N => (u N)ᵀ) (fun _ _ a b x y => w.c _ _ a b y x) (.const (scaled_mul_mem_filtration D.L ℤ))).mul w.c)
      (.const (scaled_mul_mem_filtration D.L ℤ))).2 (by rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, show map_mod_principal (fib_100.pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ)) = _ from (fib_100.filtration_map_mod_principal D.L).symm]; exact w.h.scaled_mul_mem_filtration w.i) N is_compatible_lie_extension)
    rwa [coordinate_map_mul_vec, coordinate_map_mul_vec, matrix_lift_mul_2, matrix_lift_mul_2, integral_matrix_cast_eq (scaled_mul_mem_filtration D.L ℤ)] at this
  have h_loc_11046 : LabelledRowArray (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring (E' * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)) * E) := (LabelledRowArray.mul (fun x y =>
    s1 _ (h_loc_2057 x y)) (labelled_rows_of_integral_transform _)).mul fun x y => s1 _ ((h_loc_19501 x y).up (G.m768693 _))
  have successor_relation_term := (a'.mul mU).mul a
  obtain ⟨X, residue_coordinate_1⟩ : ∃ X, X = E' * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)) * E := ⟨_, rfl⟩
  have log_104 : intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u N)) = E * X * E' := by simp only [residue_coordinate_1, ← mul_assoc, i', one_mul]; rw [mul_assoc, i', mul_one]
  rw [← residue_coordinate_1] at h_loc_11046 successor_relation_term
  have lc : ∀ Y : transform_compatible D.n ℂ, E' * (E * Y) = Y := fun Y => by rw [← mul_assoc, i, one_mul]
  have x1 : ∀ x y, (t y).2 = 1 → (N : ℂ)⁻¹ * (X - 1) x y ∈ v.V := fun x y h => by
    have q : ∀ z, (intermediate_field_of_polynomial_hypotheses P * E) z y = E z y := fun z => by
      simp only [mul_apply, odd_box_size_mul_square]
      exact congrFun (normalized_coordinate_ratio _ (h ▸ ρ.tor (t y).1 : ρ.e ((t y).1, (t y).2) ∈ _)) z
    have := ((c1.q a').r a) x y
    rw [← mul_assoc, mul_assoc _ _ E, Matrix.smul_apply, mul_apply] at this
    simp only [q] at this
    rwa [← mul_apply, mul_sub, sub_mul, ← residue_coordinate_1, mul_one, i] at this
  have deformed_anticommutator : inv_smul_labelled_row_array v N (X - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    · simp [n]
    by_cases h : (t y).2 = 1
    · simpa [n] using x1 x y h
    have := (((c2 (t y).1).q a').r a) x y
    rw [common_divisor_coordinates, log_104] at this
    simp only [mul_sub, sub_mul, mul_assoc, lc, i, mul_one, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ n,
      sub_zero, Function.comp] at this ⊢
    rw [mul_comm _ (X x y), ← mul_sub, ← smul_mul_assoc] at this
    refine mem_of_valuation_le_one_1 (Eq.trans_le (Eq.symm ((map_mul ..).trans (mul_right_eq_self₀.2 (.inl ?_)))) (diagonal_exponent_le_add_one this))
    have n' := t.injective.ne n
    generalize t x = x', t y = y' at *
    obtain ⟨τ, x'⟩ := x'
    obtain ⟨σ, y'⟩ := y'
    by_cases e : σ = τ <;> fin_cases x' <;> fin_cases y' <;> simp [e] at h n' ⊢ <;> norm_num [mem_subfield_of_algebraic_sequence]
  have vK := (LabelledRowArray.mul (M := Eᵀ) (fun x y => a y x) labelled_rows_of_lie_transform).mul a
  have eigenvalue_valuation_eq_of_integral_left_mul : LabelledRowArray v.V.toSubring (diagonal fun x => X x x) := fun x y => by rw [diagonal_apply]; split_ifs; exacts [successor_relation_term x x, zero_mem _]
  have cubic_parameter_bound := (((curve_point_vanishing_of_fiber_hypotheses.q (A := Eᵀ) fun x y => a y x).r a).fg_adjoin_and_is_transcendence_basis ((inv_smul_labelled_row_array.r (X := (X - diagonal fun x => X x x)ᵀ) (fun x y => deformed_anticommutator y x) vK).r successor_relation_term)).fg_adjoin_and_is_transcendence_basis
    (deformed_anticommutator.q (eigenvalue_valuation_eq_of_integral_left_mul.mul vK))
  rw [show Eᵀ * (_ - scaled_mul_mem_filtration D.L ℂ) * E = Xᵀ * (Eᵀ * scaled_mul_mem_filtration D.L ℂ * E) * X - Eᵀ * scaled_mul_mem_filtration D.L ℂ * E by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, log_104]; simp only [mul_assoc, i, mul_one, transpose_mul],
    transpose_sub, diagonal_transpose] at cubic_parameter_bound
  have exists_unimodular_congr_lower_bound_of_diag : ∀ σ, (Eᵀ * scaled_mul_mem_filtration D.L ℂ * E) (t.symm (σ, 0)) (t.symm (σ, 2)) ≠ 0 := fun σ z => by
    refine mt (det_eq_zero_of_row_eq_zero (A := Eᵀ * scaled_mul_mem_filtration D.L ℂ * E) (t.symm (σ, 0))) (by
      simp [det_ne_zero_of_left_inverse i, killing_det_ne_zero D.mem]) (t.symm.surjective.forall.2 fun ⟨τ, k⟩ => ?_)
    have := congrArg (fun Y => (Eᵀ * Y * E) (t.symm (σ, 0)) (t.symm (τ, k))) (ad_skew_adjoint_1 (L := D.L) (ρ.e (σ, 1)))
    simp only [mul_add, add_mul, ← mul_assoc, ← transpose_mul] at this
    rw [common_divisor_coordinates, mul_assoc _ E', mul_assoc _ _ E, mul_assoc _ _ E, mul_assoc _ E', i, mul_one, transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc Eᵀ,
      ← mul_assoc _ E] at this
    generalize Eᵀ * scaled_mul_mem_filtration D.L ℂ * E = K at *
    by_cases e : σ = τ <;> fin_cases k <;> first | simpa [e] using this | simpa [e] using z
  generalize Eᵀ * scaled_mul_mem_filtration D.L ℂ * E = K at *
  rw [show ∀ d : transform_compatible D.n ℂ, Xᵀ * K * X - K - (Xᵀ - d) * K * X - d * K * (X - d) = d * K * d - K from fun d => by noncomm_ring] at cubic_parameter_bound
  obtain ⟨l, el⟩ : ∃ l : _ → ℂ, ∀ k, l k = X (t.symm k) (t.symm k) := ⟨_, fun _ => rfl⟩
  have delta_le_initial_mul_pow_two : ∀ σ, (N : ℂ)⁻¹ * (l (σ, 0) * l (σ, 2) - 1) ∈ v.V := fun σ => by
    have := exists_unimodular_congr_lower_bound_of_diag σ
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (cubic_parameter_bound (t.symm (σ, 0)) (t.symm (σ, 2))) (coordinate_condition_of_hypersurfaces (t.symm (σ, 0)) (t.symm (σ, 2))))
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, ← el, smul_eq_mul]
    field_simp
  have lv : ∀ k, l k ∈ v.V := fun k => el k ▸ successor_relation_term _ _
  have root_system_element : ∀ σ, v.V.valuation (l (σ, 0)) = 1 := fun σ => (diagonal_exponent_le_add_one (lv _)).eq_of_not_lt fun h =>
    (cont_diff_at_smul_fderiv_apply (lv (σ, 2)) h).ne (by simpa using valuation_add_eq_one_of_lt_one (map_one _) (πs (delta_le_initial_mul_pow_two σ)))
  choose k shifted_commutator_sandwich_eq_zero mul_106 using fun σ => show ∃ k : ℕ, (0 < k ∧ k < 3) ∧ v.V.valuation (l (σ, 0) / k + 1) = 1 by
    by_cases h : v.V.valuation (l (σ, 0) + 1) < 1
    · exact ⟨2, by omega, Eq.trans (congrArg _ (by push_cast; ring)) (valuation_add_eq_one_of_lt_one (x := 2⁻¹) (by simp [mem_subfield_of_algebraic_sequence]) (cont_diff_at_smul_fderiv_apply (x := 2⁻¹) (mem_of_valuation_le_one_1 (by simp [mem_subfield_of_algebraic_sequence])) h))⟩
    · exact ⟨1, by omega, by simpa using (diagonal_exponent_le_add_one (add_mem (lv _) (one_mem _))).eq_of_not_lt h⟩
  have det_is_unit_1 : ∀ σ, v.V.valuation (k σ) = 1 := fun σ => un _ (shifted_commutator_sandwich_eq_zero σ).1 (by have := shifted_commutator_sandwich_eq_zero σ; omega)
  obtain ⟨d, θ, μ, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := exists_witt_lift (k ·) fun σ => ⟨natCast_mem _ _, det_is_unit_1 σ, Nat.cast_succ (R := ℂ) _ ▸ un _ (k σ).succ_pos (by have := shifted_commutator_sandwich_eq_zero σ; omega)⟩
  obtain ⟨d', θ', μ', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := exists_witt_lift (fun σ => l (σ, 0) / k σ) fun σ => ⟨div_mem (el _ ▸ h_loc_11046 _ _) (natCast_mem _ _), by simp [root_system_element, det_is_unit_1], mul_106 σ⟩
  have m1 : ∀ σ, v.V.valuation (μ' σ) = 1 := fun σ => by simpa using valuation_add_eq_one_of_lt_one (x := l (σ, 0) / k σ) (by simp [root_system_element, det_is_unit_1]) (πs (polynomial_bound_of_joint_filtration σ))
  have dot_product_singleton_words : ∀ σ, (N : ℂ)⁻¹ * (μ σ * μ' σ - l (σ, 0)) ∈ v.V := fun σ => by
    have := ne_zero_of_valuation_one (det_is_unit_1 σ)
    convert add_mem (mul_mem (integral_polynomial_hypothesis_of_aux_conditions σ) (mem_of_valuation_le_one_1 (m1 σ).le)) (mul_mem (polynomial_bound_of_joint_filtration σ) (natCast_mem _ (k σ))) using 1
    field_simp; ring
  have z : inv_smul_labelled_row_array v N (diagonal ((fun k => (μ k.1 * μ' k.1) ^ (1 - (k.2.1 : ℤ))) ∘ t) - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    swap
    · simp [n]
    obtain ⟨⟨σ, k⟩, rfl⟩ := t.symm.surjective y
    have ad_cube_apply_eq_ad_apply : v.V.valuation (μ σ * μ' σ) = 1 := by simpa using valuation_add_eq_one_of_lt_one (root_system_element σ) (πs (dot_product_singleton_words σ))
    have := ne_zero_of_valuation_one ad_cube_apply_eq_ad_apply
    have number_field_polynomial_data_2 := dot_product_singleton_words σ
    simp only [n, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp, t.apply_symm_apply, ← el, smul_eq_mul]
    generalize μ σ * μ' σ = y at *
    fin_cases k
    · simpa using number_field_polynomial_data_2
    · simpa [← el, ← mul_neg] using neg_mem (x1 (t.symm (σ, 1)) (t.symm (σ, 1)) (by simp))
    · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mul_mem (add_mem (delta_le_initial_mul_pow_two σ) (mul_mem number_field_polynomial_data_2 (lv (σ, 2)))) (mem_of_valuation_le_one_1 (x := y⁻¹) (by simp [ad_cube_apply_eq_ad_apply]))))
      norm_num; field_simp; ring
  have z' := ((z.fg_adjoin_and_is_transcendence_basis deformed_anticommutator).q a).r a'
  rw [sub_sub_sub_cancel_right, mul_sub, sub_mul, ← log_104, ← dg (intermediate_field_of_polynomial_hypotheses (θ * θ')) _ fun k => by
    rw [matrix_lift_mul_2, ← mulVec_mulVec, level_subgroup_of_matrix_and_polynomial, mulVec_smul, finite_prime_condition_of_max_valuation_diff, smul_smul, mul_zpow, mul_comm]] at z'
  obtain ⟨c, c0, cp, B, eB⟩ := exists_coprime_denominator_1 (v := v) hp (α := (p ^ j : ℚ)⁻¹ • (θ * θ' - pairing_condition_of_abs_det_le (u (p ^ j)))) (by
    have := (pj z').fg_adjoin_and_is_transcendence_basis (conjugate_lattice_valuation_bound fin)
    rw [sub_sub_sub_cancel_right] at this
    exact fun x y => by simpa using this x y)
  refine ⟨d * d' * c, θ * θ', ((d * d' : ℕ) : ℤ) • B, (e1.mul_left g1).mul_left cp, mul_one (θ * θ') ▸ weighted_pullback_comp (weighted_pullback_comp e2 g2) (weighted_pullback_self c0),
    fun a m => by rw [← mulVec_mulVec, lift_compatibility_of_intertwining a m, spe_100 a m], ?_⟩
  rw [matrix_cast_smul, eB, smul_smul, smul_smul, smul_smul]
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  congr 1; push_cast; field_simp

end finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
