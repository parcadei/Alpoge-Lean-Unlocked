import P.ChainOfInjectiveReindexing_M43144
import P.LatticeStableUnderConjugation_M54242
import P.PolynomialOrbitCondition_M62042
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)
open SiegelGeometry.CompatibleRealComplexCoordinates
open SiegelGeometry.holds_for_admissible_forms (EquivariantAnalyticProjection)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def polynomial_sum_range_bound {R : Type} [Zero R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + m)) (Fin (n + n)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
section
variable {R R' : Type} [CommRing R] [CommRing R'] {m n k : ℕ}
theorem block_product_mul_1 (A B : Matrix (Fin m) (Fin n) R) (C D : Matrix (Fin n) (Fin k) R) : polynomial_sum_range_bound A B * polynomial_sum_range_bound C D = polynomial_sum_range_bound (A * C) (B * D) := by
  simp [polynomial_sum_range_bound, fromBlocks_multiply]
theorem block_diagonal_one : polynomial_sum_range_bound (1 : Matrix (Fin m) (Fin m) R) 1 = 1 := by simp [polynomial_sum_range_bound]
theorem analytic_parametrization_comp (A B : Matrix (Fin m) (Fin n) R) (f : R → R') (h : f 0 = 0) : (polynomial_sum_range_bound A B).map f = polynomial_sum_range_bound (A.map f) (B.map f) := by
  rw [polynomial_sum_range_bound, polynomial_sum_range_bound, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h]
theorem transpose_matrix_sum_1 (A B : Matrix (Fin m) (Fin n) R) : (polynomial_sum_range_bound A B)ᵀ = polynomial_sum_range_bound Aᵀ Bᵀ := by simp [polynomial_sum_range_bound, fromBlocks_transpose]
theorem polynomial_sum_bound_add (A B C D : Matrix (Fin m) (Fin n) R) : polynomial_sum_range_bound A B + polynomial_sum_range_bound C D = polynomial_sum_range_bound (A + C) (B + D) := by
  ext a b
  simp only [polynomial_sum_range_bound, Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem polynomial_sum_bound_smul (c : R) (A B : Matrix (Fin m) (Fin n) R) : c • polynomial_sum_range_bound A B = polynomial_sum_range_bound (c • A) (c • B) := by
  ext a b
  simp only [polynomial_sum_range_bound, Matrix.smul_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem neg_block_sum (A B : Matrix (Fin m) (Fin n) R) : -polynomial_sum_range_bound A B = polynomial_sum_range_bound (-A) (-B) := by
  simpa using polynomial_sum_bound_smul (-1) A B
theorem inv_block_sum {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (polynomial_sum_range_bound A B)⁻¹ = polynomial_sum_range_bound A⁻¹ B⁻¹ :=
  inv_eq_right_inv (by rw [block_product_mul_1, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit), block_diagonal_one])
end
theorem reindex_cast_add (j : Bool) (i : Fin g) : reindex_sigma_of_admissible j (Fin.castAdd r i) = Fin.castAdd (r + r) (exists_map_of_aeval_eq_zero_iff j i) := by
  cases j <;> simp [reindex_sigma_of_admissible, cone_add_add_swap, exists_map_of_aeval_eq_zero_iff]
theorem reindex_nat_add (j : Bool) (i : Fin r) : reindex_sigma_of_admissible j (Fin.natAdd g i) = Fin.natAdd (g + g) (exists_map_of_aeval_eq_zero_iff j i) := by
  cases j <;> simp [reindex_sigma_of_admissible, cone_add_add_swap, exists_map_of_aeval_eq_zero_iff]
theorem injective_sigma_reindex (j : Bool) : Function.Injective (reindex_sigma_of_admissible (g := g) (r := r) j) := fun a b h => by
  cases j <;> simpa [reindex_sigma_of_admissible] using h
theorem reindexed_block_entry (A B : WittCoordinateLift (g + r)) (i j : Bool) (a b : Fin (g + r)) :
    polynomial_sum_bound A B (reindex_sigma_of_admissible i a) (reindex_sigma_of_admissible j b) = if i = j then cond j B A a b else 0 := by
  cases i <;> cases j <;> simp [polynomial_sum_bound, reindex_sigma_of_admissible]
theorem eq_block_diagonal_of_entries {R : Type} [Zero R] {m n : ℕ} {M : Matrix (Fin (m + m)) (Fin (n + n)) R} {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ i j a b, M (exists_map_of_aeval_eq_zero_iff i a) (exists_map_of_aeval_eq_zero_iff j b) = if i = j then cond j B A a b else 0) : M = polynomial_sum_range_bound A B := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [polynomial_sum_range_bound, submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  exacts [h false false a b, h false true a b, h true false a b, h true true a b]
theorem local_lift_preserves_composition (A B : WittCoordinateLift (g + r)) : local_component_lifting (polynomial_sum_bound A B) = polynomial_sum_range_bound (local_component_lifting A) (local_component_lifting B) := eq_block_diagonal_of_entries fun i j a b => by
  rw [local_component_lifting, submatrix_apply, ← reindex_cast_add, ← reindex_cast_add, reindexed_block_entry]; cases j <;> rfl
theorem adjoint_of_block_diagonal_sum {A B : WittCoordinateLift (g + r)} (hA : A ∈ theta_coordinate_value_pow_four_transform g r) (hB : B ∈ theta_coordinate_value_pow_four_transform g r) : is_semisimple_ad_of_commuting (polynomial_sum_bound A B) = polynomial_sum_range_bound (is_semisimple_ad_of_commuting A) (is_semisimple_ad_of_commuting B) := by
  have e1 : adjoint_conjugate_bracket_coordinates (polynomial_sum_bound A B) = polynomial_sum_range_bound (adjoint_conjugate_bracket_coordinates A) (adjoint_conjugate_bracket_coordinates B) := eq_block_diagonal_of_entries fun i j a b => by
    rw [adjoint_conjugate_bracket_coordinates, submatrix_apply, ← reindex_cast_add, ← reindex_nat_add, reindexed_block_entry]; cases j <;> rfl
  have e2 : (polynomial_sum_bound A B).submatrix (Fin.natAdd (g + g)) (Fin.natAdd (g + g)) =
      polynomial_sum_range_bound (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) (B.submatrix (Fin.natAdd g) (Fin.natAdd g)) := eq_block_diagonal_of_entries fun i j a b => by
    rw [submatrix_apply, ← reindex_nat_add, ← reindex_nat_add, reindexed_block_entry]; cases j <;> rfl
  have spe_100 : exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (polynomial_sum_bound A B)).toRows₂ = polynomial_sum_range_bound (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter A).toRows₂) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter B).toRows₂) := by
    simp only [elliptic_quotient_parameter, toRows₂_fromRows]
    rw [local_lift_preserves_composition, e1, analytic_parametrization_comp _ _ im rfl, analytic_parametrization_comp _ _ im rfl, inv_block_sum (A := (local_component_lifting A).map im) (B := (local_component_lifting B).map im) hA.2.2 hB.2.2,
      block_product_mul_1, neg_block_sum, exists_nonzero_twisted_power_sum, analytic_parametrization_comp _ _ ofReal rfl]
    rfl
  rw [is_semisimple_ad_of_commuting, e1, e2, spe_100, transpose_matrix_sum_1, transpose_matrix_sum_1, block_product_mul_1, block_product_mul_1, polynomial_sum_bound_add, polynomial_sum_bound_smul, polynomial_sum_bound_add]
  rfl
theorem upper_map_submatrix (lam : ℝ) (T : WittCoordinateLift ((g + g) + (r + r))) (j : Bool) :
    (up lam T).submatrix (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j) = up lam (T.submatrix (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j)) :=
  matrix_ext_blocks_1 (fun i b => by simp [up, reindex_cast_add]) (fun i b => by simp [up, reindex_cast_add]) fun a b => by
    simp [up, reindex_nat_add, Matrix.one_apply, initial_term_injective]
theorem block_diagonal_entry_1 {R : Type} [Zero R] (A B : upper_half_plane_relation (g + r) R) (i j : Bool) (p q : power_series_order_ideal (g + r)) :
    sum_root_multiplicity_eq_degree A B (Sum.map (reindex_sigma_of_admissible i) (reindex_sigma_of_admissible i) p) (Sum.map (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j) q) = if i = j then cond j B A p q else 0 := by
  cases i <;> cases j <;> rcases p with p | p <;> rcases q with q | q <;> simp [sum_root_multiplicity_eq_degree, reindex_sigma_of_admissible]
theorem paired_matrix_action_compatibility (A : Bool → upper_half_plane_relation (g + r) ℤ) : algebraic_descent_of_valuation_tests (sum_root_multiplicity_eq_degree (A false) (A true)) = combine_period_blocks fun j => algebraic_descent_of_valuation_tests (A j) :=
  matrix_ext_block_entries fun i j p q => by
    have e : ∀ (j : Bool) (p : coordinate_linear_map_2 g), Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (mul_vec_mem_ideal j p) =
        Sum.map (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) p) := by
      rintro j (p | p) <;> simp [reindex_cast_add]
    rw [combine_period_blocks_single, algebraic_descent_of_valuation_tests, submatrix_apply, e, e, block_diagonal_entry_1]; cases j <;> rfl
theorem normalized_inverse_combine {B : ℝ} (h0 : 0 ≤ B) {A A' : upper_half_plane_relation (g + r) ℂ} (h : has_normalized_inverse_data B A) (h' : has_normalized_inverse_data B A') : has_normalized_inverse_data B (sum_root_multiplicity_eq_degree A A') := by
  have : has_normalized_inverse_data B (fromBlocks A 0 0 A') := by
    rintro (p | p) (q | q)
    exacts [h p q, norm_zero.trans_le h0, norm_zero.trans_le h0, h' p q]
  exact fun _ _ => this _ _
theorem congruence_submatrix {G G' N : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {A : upper_half_plane_relation G ℤ} (h : congruent_at_prime N A 1) :
    congruent_at_prime N (A.submatrix (Sum.map ι ι) (Sum.map ι ι)) 1 := fun p q => by
  simpa [Matrix.one_apply, (Sum.map_injective.2 ⟨hι, hι⟩).eq_iff] using h (Sum.map ι ι p) (Sum.map ι ι q)

def reindexed_term_comparison {G G' : ℕ} (ι : Fin G' → Fin G) (w : invariant_forms_submodule G) : invariant_forms_submodule G' := scalar_tower_polynomial_comparison ((sym w).submatrix ι ι)
theorem sym_apply_comm {G : ℕ} (w : invariant_forms_submodule G) : (sym w).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_reindex {G G' : ℕ} (ι : Fin G' → Fin G) (w : invariant_forms_submodule G) : sym (reindexed_term_comparison ι w) = (sym w).submatrix ι ι :=
  sym_of_symmetric ((sym_apply_comm w).submatrix ι)
theorem analytic_at_reindex {G G' : ℕ} (ι : Fin G' → Fin G) (w : invariant_forms_submodule G) : AnalyticAt ℂ (reindexed_term_comparison ι) w := by
  refine AnalyticAt.pi fun a => ?_
  simp only [reindexed_term_comparison, scalar_tower_polynomial_comparison, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : holds_for_admissible_forms.right_index_finset G => ℂ) _).analyticAt w
theorem maps_to_weight_submonoid {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) : Set.MapsTo (reindexed_term_comparison ι) (weight_submonoid G) (weight_submonoid G') :=
  fun w hw => by show sym _ ∈ exi_130 G'; rw [sym_reindex]; exact submatrix_mem_cone hι hw
theorem continuous_sym {G : ℕ} : Continuous (sym : invariant_forms_submodule G → WittCoordinateLift G) := (invariant_form_coordinates_1 G).continuous_of_finiteDimensional
def rescale_invariant_form (lam : ℝ) (w : invariant_forms_submodule (g + r)) : invariant_forms_submodule (g + r) := w + scalar_tower_polynomial_comparison (idempotent_glue_mul g (((lam : ℂ) * I) • (1 : WittCoordinateLift r)))
theorem sym_rescale_invariant_form (lam : ℝ) (w : invariant_forms_submodule (g + r)) : sym (rescale_invariant_form lam w) = up lam (sym w) :=
  ((invariant_form_coordinates_1 _).map_add _ _).trans (congrArg (sym w + ·) (sym_of_symmetric (symmetric_block_extension (scalar_identity_is_symm _))))

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)} {Γ : Subgroup (GermExpressionBound G)}
theorem analytic_bound_of_invariant_principal_open (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (eventually_det_norm_controls_sum : holds_for_admissible_forms.analytic_regularity_hypothesis) (ht : kronecker_sum_representation_condition) (scaled_product_le_scaled_sq : holds_for_admissible_forms.intermediate_field_analyticity_2) (mon : holds_for_admissible_forms.lattice_pair_integral_polynomial_condition) (analytic_family_continuity : holds_for_admissible_forms.germ_subgroup_scalar_extension) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy)
    (hc : InvariantPrincipalOpenData h S Γ) (cn : IsConnected S) (X : EquivariantAnalyticProjection S Γ g) (lie_bracket_matrix_intertwine : ∀ γ : Γ, congruent_at_prime 4 (X.π γ).1 1) :
    Inv_100 (fun _ => X.π) ((fun p _ => sym (X.pr p.2.1)) '' S) := by
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun _ => continuous_sym.comp_continuousOn fun p a =>
    (ContinuousAt.comp (f := fun p : conjugate_point_condition G d e => p.2.1) (X.ana_103 p a).1.continuousAt (by fun_prop)).continuousWithinAt),
    fun _ => lie_bracket_matrix_intertwine, fun _ _ Λ hΛ => ?_, fun _ => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ _; exact (X.ana_103 p a).2
  · rintro γ _ ⟨p, a, rfl⟩
    exact ⟨_, hc.der_100 γ γ.2 p a, funext fun _ => (congrArg sym (X.modular_action_equivariance γ p a)).trans (arithmetic_action_sym deriv_eq_sub_base_value _ (X.ana_103 p a).2).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact lattice_stable_under_conjugation eventually_det_norm_controls_sum ht scaled_product_le_scaled_sq hc cn X Λ hΛ p hp q hq
  · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_fixed_period_matrix tensor_valuation_bound mon analytic_family_continuity count_le_succ_height_mul_pi hc cn X
    refine ⟨Z, map_zeta_ratio_inv_action, ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := determinant_product_equations_of_fintype p hp
    refine (v x).symm.subst (motive := (· ∈ U)) (sum_mem fun γ a => Submodule.smul_mem _ _ ?_)
    obtain ⟨δ, rfl⟩ := u γ a
    exact hU δ x hx
end

theorem sum_conjugate_transforms {Γ : Subgroup (GermExpressionBound (g + r))} {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ)
    (γ : Fin n → GermExpressionBound (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, rational_block_condition Y → A * Y - Y * A = ∑ i, c i • (exists_derivation_over_algebraic_extension (γ i).1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1 - Y))
    {D : upper_half_plane_relation (g + r) ℂ} (hD : D ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y, rational_block_condition Y →
      D * is_admissible_matrix.toC Y - is_admissible_matrix.toC Y * D = ∑ i, c i • is_admissible_matrix.toC (exists_derivation_over_algebraic_extension (γ i).1.1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1.1 - Y) := by
  let Ψ : upper_half_plane_relation (g + r) ℂ →ₗ[ℂ] {Y : upper_half_plane_relation (g + r) ℚ // rational_block_condition Y} → upper_half_plane_relation (g + r) ℂ :=
    .pi fun Y => LinearMap.mulRight ℂ (is_admissible_matrix.toC Y.1) - LinearMap.mulLeft ℂ (is_admissible_matrix.toC Y.1)
  let φ : Γ → {Y : upper_half_plane_relation (g + r) ℚ // rational_block_condition Y} → upper_half_plane_relation (g + r) ℂ := fun γ Y => is_admissible_matrix.toC (exists_derivation_over_algebraic_extension γ.1.1 * Y.1 * exists_derivation_over_algebraic_extension γ⁻¹.1.1 - Y.1)
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 (span_scalar_tower (p := .span ℂ (Set.range φ)) Ψ hD (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨n, c, γ, u, v⟩ := h A hA
    have : Ψ (is_admissible_matrix.toC A) = ∑ i, (c i : ℂ) • φ ⟨γ i, u i⟩ := funext fun Y => by
      have := congrArg (Rat.castHom ℂ).mapMatrix (v Y.1 Y.2)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      refine this.trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b
      exact Rat.cast_mul _ _
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  choose γ hγ using fun i => (y i).2
  refine ⟨n, c, γ, fun Y hY => (congrFun e ⟨Y, hY⟩).symm.trans ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← hγ i]; rfl

theorem analytic_action_of_specialization (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (G : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ exi_130 G, ∀ τ' ∈ exi_130 G, ∀ (α α' κ : GermExpressionBound G) (B K : ℝ),
    1 ≤ K → has_normalized_inverse_data B (complex_of_rooted_direction_system (arithmeticAction_1 α.1 τ)) → has_normalized_inverse_data B (complex_of_rooted_direction_system (arithmeticAction_1 α'.1 τ')) → Eqv K τ' (arithmeticAction_1 κ.1 τ) → has_normalized_inverse_data (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, hC, E⟩ := valuation_aeval_eq_one_map G
  have am : ∀ (γ : GermExpressionBound G), ∀ τ ∈ exi_130 G, arithmeticAction_1 γ.1 τ ∈ exi_130 G := fun γ τ h => by
    rw [(exists_square_decomposition_of_quartic G).1]; exact (((exists_square_decomposition_of_quartic G).2.2.2 _ ((exists_square_decomposition_of_quartic G).2.1 γ).1).2 τ h).1
  refine ⟨C, hC, fun τ h τ' h' α α' κ B K hK evr_100 blm_100 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (integral_matrix_over_ring ℝ (α' * κ * α⁻¹)) (by linarith) evr_100 blm_100 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (integral_matrix_over_ring ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← integral_matrix_mul_2, mul_inv_cancel, real_matrix_map_one, one_mulVec] at a1
  rw [integral_matrix_mul_2, integral_matrix_mul_2, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : norm_kernel_descent τ' _ ≤ K * norm_kernel_descent (arithmeticAction_1 κ.1 τ) _ := (e (integral_matrix_over_ring ℝ κ *ᵥ integral_matrix_over_ring ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_kernel_nonneg τ h _))

end is_admissible_matrix.galois_equivariant_correspondence_growth
