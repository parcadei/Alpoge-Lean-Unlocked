import P.IntermediateFieldOfPolynomialHypothese_M42461
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.G
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 (period_point_functional L rel_101 intertwining_condition integral_block_form block_matrix_data assemble_complex_blocks matrix_index_list_1 lie_word_functional_list prime_dvd_of_deriv_eq_zero_of_residue_eq_zero siegel_lattice_integrality com_124 prime_ideal_matrix_lift adjoint_orbit_functions conjugate_period_lattice_iff_local matrix_congruent_iff_map_eq approximate_translations_of_small_range galois_level_compatibility_iff WeightedIrreducibilityBounds has_normalized_inverse_data index_matrix analytic_index_matrix symplectic_form_chart)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : WittCoordinateLift (g + r)} {u : ℕ → upper_half_plane_relation (g + r) ℤ}
variable {g₁ r₁ : ℕ}

def exists_ring_hom_extension_of_integral_2 (r : ℕ) (n : Fin g → ℤ) : Fin (g + r) → ℤ := Fin.addCases n fun _ => 0
theorem term_complex_cast (T : WittCoordinateLift (g + r)) (y : power_series_order_ideal (g + r) → ℚ) : exists_bounded_rational_witness T y = ∑' n, number_field_prime_condition_16.term T (fun i => (y i : ℂ)) (exists_ring_hom_extension_of_integral_2 r n) := by
  refine tsum_congr fun n => ?_
  have : (fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (exists_ring_hom_extension_of_integral_2 r n) - (fun i => (y i : ℂ)) ∘ .inr := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [exists_ring_hom_extension_of_integral_2, number_field_prime_condition_16.int_family_apply, sub_eq_add_neg]
  simp only [this, number_field_prime_condition_16.term]
  congr 1
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (exists_ring_hom_extension_of_integral_2 r n) - _ = w
  simp [dotProduct, sub_eq_add_neg, neg_div]
theorem summable_norm_of_series_terms (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal (g + r) → ℂ) : Summable fun n => ‖number_field_prime_condition_16.term T y (exists_ring_hom_extension_of_integral_2 r n)‖ := by
  have : ∀ z n, number_field_prime_condition_16.theta_summand_3 T z (exists_ring_hom_extension_of_integral_2 r n) = number_field_prime_condition_16.theta_summand_3 (local_component_lifting T) (z ∘ Fin.castAdd r) n := fun z n => by
    simp [number_field_prime_condition_16.theta_summand_3, dotProduct, mulVec, Fin.sum_univ_add, exists_ring_hom_extension_of_integral_2, local_component_lifting, number_field_prime_condition_16.int_family_apply]
  simp only [number_field_prime_condition_16.coefficient_product_eq_indicator_mul hT.1, norm_mul, this]; exact (number_field_prime_condition_16.summable_norm_theta_terms hT.2 _).mul_left _
def block_sum_equiv (g₁ r₁ g r : ℕ) : power_series_order_ideal (g₁ + r₁) ⊕ power_series_order_ideal (g + r) ≃ power_series_order_ideal ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((cone_add_add_swap g₁ r₁ g r).sumCongr (cone_add_add_swap g₁ r₁ g r))
theorem block_matrix_entry {R : Type} [Zero R] (A : upper_half_plane_relation (g₁ + r₁) R) (B : upper_half_plane_relation (g + r) R) (p q) :
    sum_root_multiplicity_eq_degree A B (block_sum_equiv g₁ r₁ g r p) (block_sum_equiv g₁ r₁ g r q) = fromBlocks A 0 0 B p q := by
  change fromBlocks A 0 0 B ((block_sum_equiv g₁ r₁ g r).symm _) ((block_sum_equiv g₁ r₁ g r).symm _) = _
  simp
theorem block_equivalence_left_left (i) : block_sum_equiv g₁ r₁ g r (.inl (.inl i)) = .inl (cone_add_add_swap g₁ r₁ g r (.inl i)) := rfl
theorem block_sum_equiv_inl_inr (i) : block_sum_equiv g₁ r₁ g r (.inl (.inr i)) = .inr (cone_add_add_swap g₁ r₁ g r (.inl i)) := rfl
theorem block_equivalence_right_left (i) : block_sum_equiv g₁ r₁ g r (.inr (.inl i)) = .inl (cone_add_add_swap g₁ r₁ g r (.inr i)) := rfl
theorem block_sum_equiv_inr_inr (i) : block_sum_equiv g₁ r₁ g r (.inr (.inr i)) = .inr (cone_add_add_swap g₁ r₁ g r (.inr i)) := rfl
theorem witness_of_cone_sum_swap {s : WittCoordinateLift (g₁ + r₁)} (hs : s ∈ theta_coordinate_value_pow_four_transform g₁ r₁) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal ((g₁ + g) + (r₁ + r)) → ℚ) :
    exists_bounded_rational_witness (polynomial_sum_bound s T) y = exists_bounded_rational_witness s (fun i => y (block_sum_equiv g₁ r₁ g r (.inl i))) * exists_bounded_rational_witness T fun i => y (block_sum_equiv g₁ r₁ g r (.inr i)) := by
  rw [term_complex_cast, term_complex_cast, term_complex_cast, tsum_mul_tsum_of_summable_norm (summable_norm_of_series_terms hs _) (summable_norm_of_series_terms hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have e1 : ∀ i, exists_ring_hom_extension_of_integral_2 (r₁ + r) (Fin.appendEquiv g₁ g n) (cone_add_add_swap g₁ r₁ g r (.inl i)) = exists_ring_hom_extension_of_integral_2 r₁ n.1 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [exists_ring_hom_extension_of_integral_2, cone_add_add_swap]
  have e2 : ∀ i, exists_ring_hom_extension_of_integral_2 (r₁ + r) (Fin.appendEquiv g₁ g n) (cone_add_add_swap g₁ r₁ g r (.inr i)) = exists_ring_hom_extension_of_integral_2 r n.2 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [exists_ring_hom_extension_of_integral_2, cone_add_add_swap]
  simp only [number_field_prime_condition_16.term, ← number_field_prime_condition_16.determinant_product_equations_add, dotProduct, mulVec, ← (cone_add_add_swap g₁ r₁ g r).sum_comp, Fintype.sum_sum_type, polynomial_sum_bound,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.sub_apply, number_field_prime_condition_16.int_family_apply,
    Function.comp, e1, e2, block_equivalence_left_left, block_sum_equiv_inl_inr, block_equivalence_right_left, block_sum_equiv_inr_inr]
  congr 1; ring
theorem block_sum_preserves_congruence {N : ℕ} {A A' : upper_half_plane_relation (g₁ + r₁) ℤ} {B B' : upper_half_plane_relation (g + r) ℤ} (h : congruent_at_prime N A A') (h' : congruent_at_prime N B B') :
    congruent_at_prime N (sum_root_multiplicity_eq_degree A B) (sum_root_multiplicity_eq_degree A' B') := fun p q => by
  obtain ⟨p | p, rfl⟩ := (block_sum_equiv g₁ r₁ g r).surjective p <;> obtain ⟨q | q, rfl⟩ := (block_sum_equiv g₁ r₁ g r).surjective q <;>
    rw [Matrix.sub_apply, block_matrix_entry, block_matrix_entry]
  exacts [h p q, by simp, by simp, h' p q]
theorem block_diagonal_reindex (A : upper_half_plane_relation (g₁ + r₁) ℤ) (B : upper_half_plane_relation (g + r) ℤ) :
    sum_root_multiplicity_eq_degree A B = (fromBlocks A 0 0 B).submatrix (block_sum_equiv g₁ r₁ g r).symm (block_sum_equiv g₁ r₁ g r).symm := rfl
theorem block_product_mul (A A' : upper_half_plane_relation (g₁ + r₁) ℤ) (B B' : upper_half_plane_relation (g + r) ℤ) : sum_root_multiplicity_eq_degree A B * sum_root_multiplicity_eq_degree A' B' = sum_root_multiplicity_eq_degree (A * A') (B * B') := by
  rw [block_diagonal_reindex, block_diagonal_reindex, block_diagonal_reindex, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem transpose_matrix_sum (A : upper_half_plane_relation (g₁ + r₁) ℤ) (B : upper_half_plane_relation (g + r) ℤ) : (sum_root_multiplicity_eq_degree A B)ᵀ = sum_root_multiplicity_eq_degree Aᵀ Bᵀ := by simp [sum_root_multiplicity_eq_degree, fromBlocks_transpose]
theorem scaled_symplectic_matrix_block_decomposition (k : ℤ) : k • J (Fin ((g₁ + g) + (r₁ + r))) ℤ = sum_root_multiplicity_eq_degree (k • J (Fin (g₁ + r₁)) ℤ) (k • J (Fin (g + r)) ℤ) := by
  ext p q
  obtain ⟨p, rfl⟩ := (block_sum_equiv g₁ r₁ g r).surjective p
  obtain ⟨q, rfl⟩ := (block_sum_equiv g₁ r₁ g r).surjective q
  rw [block_matrix_entry]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [J, block_equivalence_left_left, block_sum_equiv_inl_inr, block_equivalence_right_left, block_sum_equiv_inr_inr, one_apply, -zsmul_eq_mul]
theorem matrix_sum_growth_bound (l1 : coefficientNorm_1) (card_budget_le : analytic_continuation_condition_4) (evr_100 : vector_submodule_of_matrix) (m : ConjugateLiftConditions σ T T' u) {s s' : WittCoordinateLift (g₁ + r₁)} {u₁ : ℕ → upper_half_plane_relation (g₁ + r₁) ℤ}
    (m₁ : ConjugateLiftConditions σ s s' u₁) : ConjugateLiftConditions σ (polynomial_sum_bound s T) (polynomial_sum_bound s' T') fun N => sum_root_multiplicity_eq_degree (u₁ N) (u N) := by
  have a := ((card_budget_le g₁ r₁ g r).1 s T).1.2 ⟨m₁.src, m.src⟩
  have b := ((card_budget_le g₁ r₁ g r).1 s' T').1.2 ⟨m₁.tgt, m.tgt⟩
  obtain ⟨κ, hκ, V⟩ := m.val
  obtain ⟨κ₁, hκ₁, V₁⟩ := m₁.val
  refine conjugate_lift_conditions_of_matrix_data l1 evr_100 a b (uniformized_map_torsion evr_100 a b (fun N N' p q => block_sum_preserves_congruence (m₁.cyclotomic_exponents_compatible N N' p q) (m.cyclotomic_exponents_compatible N N' p q)) (fun N j => ?_)
    (fun N hN => ?_) ⟨κ₁ * κ, mul_ne_zero hκ₁ hκ, fun N N' p q y => ?_⟩)
  · have e1 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = block_sum_equiv g₁ r₁ g r (.inl (.inr (Fin.natAdd g₁ j))) :=
      fun j => by simp [block_sum_equiv_inl_inr, cone_add_add_swap]
    have e2 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = block_sum_equiv g₁ r₁ g r (.inr (.inr (Fin.natAdd g j))) :=
      fun j => by simp [block_sum_equiv_inr_inr, cone_add_add_swap]
    ext x
    obtain ⟨x, rfl⟩ := (block_sum_equiv g₁ r₁ g r).surjective x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [e1, block_matrix_entry]; rcases x with x | x <;> simp [m₁.row, Pi.single_apply]
    · rw [e2, block_matrix_entry]; rcases x with x | x <;> simp [m.row, Pi.single_apply]
  · obtain ⟨k, h1, h2⟩ := m.mul N hN
    obtain ⟨k₁, h3, h4⟩ := m₁.mul N hN
    refine ⟨k, h1, ?_⟩
    rw [scaled_symplectic_matrix_block_decomposition k, ← one_smul ℤ (J (Fin ((g₁ + g) + (r₁ + r))) ℤ), scaled_symplectic_matrix_block_decomposition, one_smul, one_smul, transpose_matrix_sum, block_product_mul, block_product_mul]
    exact block_sum_preserves_congruence (conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 h4).trans (by
      rw [number_field_prime_condition_16.lie_representation_zsmul, number_field_prime_condition_16.lie_representation_zsmul, number_field_prime_condition_16.zmod_eq_of_exponential_eq hN (h3.symm.trans h1)]))) h2
  · rw [witness_of_cone_sum_swap m₁.src m.src, witness_of_cone_sum_swap m₁.tgt m.tgt, map_mul, V₁ N N' p q fun i => y (block_sum_equiv g₁ r₁ g r (.inl i)),
      V N N' p q fun i => y (block_sum_equiv g₁ r₁ g r (.inr i)), mul_mul_mul_comm]
    congr 3 <;> ext i <;>
      simp only [mulVec, dotProduct, ← (block_sum_equiv g₁ r₁ g r).sum_comp, block_matrix_entry, Fintype.sum_sum_type (α₁ := power_series_order_ideal (g₁ + r₁)),
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
theorem integer_condition_of_span_reduction (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (card_budget_le : analytic_continuation_condition_4) (evr_100 : vector_submodule_of_matrix) : analytic_polynomial_condition_54 := by
  refine fun g r => ⟨fun σ T T' u m => ⟨?_, fun σ' T'' u' m' => conjugate_lift_conditions_of_matrix_data l1 evr_100 m.src m'.tgt ?_,
    fun _ _ _ _ _ m₁ => matrix_sum_growth_bound l1 card_budget_le evr_100 m m₁, fun _ D => exists_compatible_descent_lift l1 ad_cube_apply_eq_ad_apply evr_100 m D⟩,
    fun γ a b _ hT => conjugate_lift_refl l1 exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply evr_100 γ a b hT⟩
  · obtain ⟨W, a, b⟩ := (homogeneous_relation_matrix evr_100 m).exi_104 (approximate_translations_of_small_range l1 m.pure.tgt)
    refine ⟨_, reindex_block_matrix l1 evr_100 m.tgt m.src a, fun N hN => congruent_map_iff.1 (conjugate_period_lattice_iff_local.2 ?_)⟩
    rw [block_projection_mul, reindex_roundtrip, map_mul, (b N hN).1, mul_vec_eq_zero_of_det_ne_zero, submatrix_one_equiv, map_one]
  · simp only [block_projection_mul]
    exact ⟨(homogeneous_relation_matrix evr_100 m).am.trans (homogeneous_relation_matrix evr_100 m').am, fun N j => (((homogeneous_relation_matrix evr_100 m').row N).mul _ j).trans ((homogeneous_relation_matrix evr_100 m).row N j)⟩

end is_admissible_matrix.G
