import P.FgAdjoinAndIsTranscendenceBasis_M44485
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)
open SiegelGeometry.CompatibleRealComplexCoordinates
open SiegelGeometry.holds_for_admissible_forms (EquivariantAnalyticProjection)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)} {Γ : Subgroup (GermExpressionBound G)}

theorem lattice_stable_under_conjugation (eventually_det_norm_controls_sum : holds_for_admissible_forms.analytic_regularity_hypothesis) (ht : kronecker_sum_representation_condition) (scaled_product_le_scaled_sq : holds_for_admissible_forms.intermediate_field_analyticity_2) (hc : InvariantPrincipalOpenData h S Γ) (cn : IsConnected S) (X : EquivariantAnalyticProjection S Γ g)
    (Λ : Set (HomogeneousDerivationPolynomial g ℤ)) (hΛ : ∀ γ : Γ, ∀ y ∈ Λ, germ_derivation_polynomial (X.π γ) * y * germ_derivation_polynomial (X.π γ)⁻¹ ∈ Λ) : ∀ p ∈ S, ∀ q ∈ S,
      Stab (DomainScaleBound (lift_paired_indices (X.pr p.2.1) - lift_paired_indices (X.pr q.2.1)) (lift_paired_indices (X.pr p.2.1) - lift_paired_indices (X.pr q.2.1))) Λ := by
  intro p hp q hq
  obtain ⟨R, r1, r2⟩ := eventually_det_norm_controls_sum g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (coordinate_linear_map_2 g) (coordinate_linear_map_2 g)
  replace r1 : ∀ γ, R.ρ γ = germ_derivation_polynomial γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (kronecker_mul_vec_apply_1 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.mal_100 a = is_term_add a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := kronecker_mul_vec_apply_1 (.refl _) a 1 (of (Function.curry x))
    have v := kronecker_mul_vec_apply_1 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((coordinate_linear_map_2 g × coordinate_linear_map_2 g) × coordinate_linear_map_2 g × coordinate_linear_map_2 g → ℝ) →ₗ[ℝ] HomogeneousDerivationPolynomial g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => span_scalar_tower _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := scaled_product_le_scaled_sq G d e h S Γ hc cn g X _ R'
    (.span ℤ ((fun (y : HomogeneousDerivationPolynomial g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => span_scalar_tower (mulVecLin (R'.ρ (X.π γ))) hb (by
      rintro _ ⟨y, hy, rfl⟩
      have hγ := hΛ γ y hy
      generalize X.π γ = δ at hγ ⊢
      refine Submodule.subset_span ⟨_, hγ, (kronecker_mul_vec_apply_1 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [germ_derivation_polynomial, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  generalize X.pr p.2.1 = v₁ at k ⊢
  generalize X.pr q.2.1 = v₂ at k ⊢
  replace k := span_scalar_tower (p := real_span_of_lattice Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ real_span_of_lattice Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  generalize lift_paired_indices v₁ - lift_paired_indices v₂ = a at k ⊢
  have u := kronecker_mul_vec_apply_1 s (is_term_add a) 1 (etale_solution_span_pow y)
  have v := kronecker_mul_vec_apply_1 s 1 (-is_term_add a) (etale_solution_span_pow y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-is_term_add a)ᵀ.submatrix s s = is_term_add a by ext x z; simp [is_term_add, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (is_term_add a * etale_solution_span_pow y) (etale_solution_span_pow y * is_term_add a)).symm.subst (motive := (· ∈ real_span_of_lattice Λ)) k

theorem exists_fixed_period_matrix (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (mon : holds_for_admissible_forms.lattice_pair_integral_polynomial_condition) (analytic_family_continuity : holds_for_admissible_forms.germ_subgroup_scalar_extension) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (hc : InvariantPrincipalOpenData h S Γ) (cn : IsConnected S)
    (X : EquivariantAnalyticProjection S Γ g) : ∃ Z : upper_half_plane_relation g ℝ, (∀ γ : Γ, period_relation_action ℝ (X.π γ) Z = Z) ∧
      ∀ p ∈ S, holds_for_admissible_forms.is_automorphic_at X.π.range (lift_paired_indices (X.pr p.2.1) - Z) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ weight_submonoid g := fun p a => (X.ana_103 p a).2
  obtain ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := mon G d e h S Γ hc cn g X
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := count_le_succ_height_mul_pi g 𝔫 (sym (X.pr p.2.1))
    ⟨hH p hp, n1, fun a ha => eight_mul_sq_le_add_three_cube _ ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show complex_of_rooted_direction_system (sym (X.pr p.2.1)) = lift_paired_indices (X.pr p.2.1) from rfl] at a2
  replace power_growth_estimate_of_le_pow : ∀ q ∈ S, ∀ q' ∈ S, lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1) ∈ derivation_residue_set 𝔫 := fun q a q' b => power_growth_estimate_of_le_pow _ ⟨q, a, rfl⟩ _ ⟨q', b, rfl⟩
  have mv : ∀ γ : Γ, ∀ q ∈ S, lift_paired_indices (X.pr (exists_rational_matrix_polynomials γ.1 q.2).1) = upper_half_plane_endomorphism ℝ (X.π γ) (lift_paired_indices (X.pr q.2.1)) := fun γ q a =>
    (congrArg lift_paired_indices (X.modular_action_equivariance γ q a)).trans (((tensor_valuation_bound g).2.2 _).2 _ (hH q a))
  have st : ∀ γ : Γ, ∀ Y ∈ derivation_residue_set 𝔫, upper_half_plane_endomorphism ℝ (X.π γ) Y ∈ derivation_residue_set 𝔫 := fun γ Y => action_mem_real_span (X.π γ) fun x hx => by
    refine polynomial_bound_by_sixth_power (𝔫.comap (upper_half_plane_endomorphism ℚ (X.π γ)).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := action_mem_real_span (X.π γ)⁻¹ (U' := {x | upper_half_plane_endomorphism ℚ (X.π γ) x ∈ 𝔫}) (fun x hx => by
      have := upper_half_plane_endomorphism_inv_apply ℚ (X.π γ)⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (power_growth_estimate_of_le_pow _ (hc.der_100 γ.1 γ.2 q b) _ (hc.der_100 γ.1 γ.2 q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, upper_half_plane_endomorphism_inv_apply] at this
    exact this
  refine ⟨lift_paired_indices (X.pr p.2.1) - A, fun γ => sub_eq_zero.1 (nd (upper_half_plane_endomorphism ℝ (X.π γ) (lift_paired_indices (X.pr p.2.1) - A) - (lift_paired_indices (X.pr p.2.1) - A)) ?_ fun W w => ?_),
    fun q hq => exists_simultaneous_valuation_witness (fun a ha => ((analytic_family_continuity g _).2 a (mixed_sum_le_cube a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (power_growth_estimate_of_le_pow _ (hc.der_100 γ.1 γ.2 p hp) p hp) (sub_mem (st γ A a1) a1)
  · rw [sub_mul, trace_sub, trace_action_inverse, (a2 W w).2, ← map_inv, (a2 _ (st γ⁻¹ W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (power_growth_estimate_of_le_pow q hq p hp) a1

theorem separation_of_mutual_dependence (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (pulled_back_operator_condition : analytic_differential_principle) (eventually_det_norm_controls_sum : holds_for_admissible_forms.analytic_regularity_hypothesis) (ht : kronecker_sum_representation_condition) (scaled_product_le_scaled_sq : holds_for_admissible_forms.intermediate_field_analyticity_2) (mon : holds_for_admissible_forms.lattice_pair_integral_polynomial_condition)
    (analytic_family_continuity : holds_for_admissible_forms.germ_subgroup_scalar_extension) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (hc : InvariantPrincipalOpenData h S Γ) (cn : IsConnected S) (X : EquivariantAnalyticProjection S Γ (g + g)) (ρ : Bool → Γ →* GermExpressionBound g)
    (block_diagonal_adjoint : (∀ p ∈ S, ∃ v, X.pr p.2.1 = pair_invariant_forms v) ∧ ∀ γ : Γ, (X.π γ).1 = combine_period_blocks fun j => (ρ j γ).1)
    (lie_bracket_matrix_intertwine : ∀ γ : Γ, congruent_at_prime 4 (X.π γ).1 1) : Inv_100 ρ ((fun p j => sym (invariant_form_block j (X.pr p.2.1))) '' S) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ weight_submonoid (g + g) := fun p a => (X.ana_103 p a).2
  obtain ⟨evr_100, -, blm_100, b⟩ := pulled_back_operator_condition g
  choose π hπ using evr_100
  have weighted_polynomial_degree : ∀ j, Function.Injective (mul_vec_mem_ideal j : coordinate_linear_map_2 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (initial_term_injective.1 e).2, fun _ _ e => (initial_term_injective.1 e).2⟩
  have complex_coordinate_components : ∀ p ∈ S, (X.pr p.2.1) = pair_invariant_forms fun j => invariant_form_block j (X.pr p.2.1) := fun p a => by
    obtain ⟨v, x⟩ := block_diagonal_adjoint.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => blm_100 j (hH p a)
  have upper_half_plane_value_1 : ∀ p ∈ S, ∀ j, matrix_reindex_condition (mul_vec_mem_ideal j) (lift_paired_indices (X.pr p.2.1)) (complex_of_rooted_direction_system (sym (invariant_form_block j (X.pr p.2.1)))) := fun p a j =>
    ((congrArg lift_paired_indices (complex_coordinate_components p a)).trans (B p a).2.1).symm ▸ combined_period_blocks_reindex (fun j => lift_paired_indices (invariant_form_block j (X.pr p.2.1))) j
  have h_loc_25101 : ∀ (γ : Γ) j, matrix_reindex_condition (mul_vec_mem_ideal j) (X.π γ).1 (ρ j γ).1 := fun γ j => (block_diagonal_adjoint.2 γ).symm ▸ combined_period_blocks_reindex _ j
  have bi : ∀ (γ : Γ) j, matrix_reindex_condition (mul_vec_mem_ideal j) ((X.π γ)⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => by
    rw [← map_inv, ← map_inv]; exact h_loc_25101 γ⁻¹ j
  have h_loc_15100 : ∀ (γ : Γ) j, matrix_reindex_condition (mul_vec_mem_ideal j) (integral_matrix_over_ring ℝ (X.π γ)) (integral_matrix_over_ring ℝ (ρ j γ)) := fun γ j => by
    rw [integral_matrix_over_ring, block_diagonal_adjoint.2 γ, exists_quartic_binary_map Int.cast Int.cast_zero]; exact combined_period_blocks_reindex _ j
  have extend_rational_matrix_algebra : ∀ (γ : Γ) j Z, (period_relation_action ℝ (X.π γ) Z).submatrix (mul_vec_mem_ideal j) (mul_vec_mem_ideal j) = period_relation_action ℝ (ρ j γ) (Z.submatrix (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) := fun γ j Z => by
    rw [period_relation_action, period_relation_action, ← map_inv, ← map_inv, ← (h_loc_15100 γ j).matrix_evaluations_eq_on_domain (weighted_polynomial_degree j), ← (h_loc_15100 γ⁻¹ j).r (weighted_polynomial_degree j)]
  have evr_100 : ∀ j, matrix_reindex_condition (mul_vec_mem_ideal j) (1 : upper_half_plane_relation (g + g) ℝ) 1 := fun j => (block_embedding_alg_hom g ℝ).map_one ▸ combined_period_blocks_reindex 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun j => ?_), fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact blm_100 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.der_100 γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (arithmetic_action_sym deriv_eq_sub_base_value _ (blm_100 j (hH p a))).symm⟩
    exact (congrArg (invariant_form_block j) ((X.modular_action_equivariance γ p a).trans ((congrArg _ (complex_coordinate_components p a)).trans ((B p a).2.2.1 _ _ (block_diagonal_adjoint.2 γ))))).trans ((b _).1 j)
  · simp only [← hπ]
    exact ((invariant_form_coordinates_1 g).continuous_of_finiteDimensional.comp (π j).continuous).comp_continuousOn fun p a =>
      (ContinuousAt.comp (f := fun p : conjugate_point_condition G d e => p.2.1) (X.ana_103 p a).1.continuousAt (by fun_prop)).continuousWithinAt
  · simpa [← (h_loc_25101 γ j).1, Matrix.one_apply, (weighted_polynomial_degree j).eq_iff] using lie_bracket_matrix_intertwine γ (mul_vec_mem_ideal j p) (mul_vec_mem_ideal j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have ite_101 := fun j => (weighted_polynomial_degree j).prodMap (weighted_polynomial_degree j)
    have bounded_aeval_int := fun j => ((((upper_half_plane_value_1 p hp j).fg_adjoin_and_is_transcendence_basis (upper_half_plane_value_1 q hq j)).exists_bounded_integer_kernel_generators (evr_100 j)).fg_adjoin_and_is_transcendence_basis ((evr_100 j).exists_bounded_integer_kernel_generators ((upper_half_plane_value_1 p hp j).fg_adjoin_and_is_transcendence_basis (upper_half_plane_value_1 q hq j)).T))
    let Ψ : HomogeneousDerivationPolynomial (g + g) ℝ →ₗ[ℝ] HomogeneousDerivationPolynomial g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) (Prod.map (mul_vec_mem_ideal i) (mul_vec_mem_ideal i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => span_scalar_tower _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : HomogeneousDerivationPolynomial (g + g) ℤ, y'.submatrix (Prod.map (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) (Prod.map (mul_vec_mem_ideal i) (mul_vec_mem_ideal i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) (Prod.map (mul_vec_mem_ideal i) (mul_vec_mem_ideal i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((ite_101 j).prodMap (ite_101 i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (real_span_of_lattice Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (lattice_stable_under_conjugation eventually_det_norm_controls_sum ht scaled_product_le_scaled_sq hc cn X {y | y.submatrix (Prod.map (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) (Prod.map (mul_vec_mem_ideal i) (mul_vec_mem_ideal i)) ∈ Λ} (fun γ y c => by
        have := hΛ γ _ c
        rw [← map_inv, germ_derivation_polynomial, germ_derivation_polynomial, ← ((h_loc_25101 _ j).exists_bounded_integer_kernel_generators (bi _ j).T).matrix_evaluations_eq_on_domain (ite_101 j), ← ((h_loc_25101 _ i).exists_bounded_integer_kernel_generators (bi _ i).T).r (ite_101 i)] at this
        rw [← map_inv]
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((bounded_aeval_int j).matrix_evaluations_eq_on_domain (ite_101 j) _ _) ((bounded_aeval_int i).r (ite_101 i) _ _)).subst (motive := (· ∈ real_span_of_lattice Λ)) k
  · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_fixed_period_matrix tensor_valuation_bound mon analytic_family_continuity count_le_succ_height_mul_pi hc cn X
    refine ⟨Z.submatrix (mul_vec_mem_ideal j) (mul_vec_mem_ideal j), fun γ => by rw [← extend_rational_matrix_algebra, map_zeta_ratio_inv_action γ], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := determinant_product_equations_of_fintype p hp
    let Ψ : upper_half_plane_relation (g + g) ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := ⟨⟨fun t => t.submatrix (mul_vec_mem_ideal j) (mul_vec_mem_ideal j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := combined_period_blocks_reindex (fun _ => x) j
    have k : Ψ _ ∈ U := (v (combine_period_blocks fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _ (by
      obtain ⟨δ, rfl⟩ := u γ a
      exact ((extend_rational_matrix_algebra δ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (upper_half_plane_value_1 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (weighted_polynomial_degree j) _ _) (t.matrix_evaluations_eq_on_domain (weighted_polynomial_degree j) _ _)).subst (motive := (· ∈ U)) k

end is_admissible_matrix.galois_equivariant_correspondence_growth
