import P.DifferentialGeneratingSystem_M53067
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def double_block_equiv (g r : ℕ) : power_series_order_ideal (g + r) ⊕ power_series_order_ideal (g + r) ≃ power_series_order_ideal ((g + g) + (r + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((cone_add_add_swap g r g r).sumCongr (cone_add_add_swap g r g r))
def embed_doubled_index (s : Bool) (a : power_series_order_ideal (g + r)) : power_series_order_ideal ((g + g) + (r + r)) := double_block_equiv g r (cond s (.inr a) (.inl a))
section
variable {R : Type}
def exists_subst_hom_preserving_constant (s t : Bool) (Y : upper_half_plane_relation ((g + g) + (r + r)) R) : upper_half_plane_relation (g + r) R := Y.submatrix (embed_doubled_index s) (embed_doubled_index t)
def par_102 (Y : Bool → Bool → upper_half_plane_relation (g + r) R) : upper_half_plane_relation ((g + g) + (r + r)) R :=
  reindex (double_block_equiv g r) (double_block_equiv g r) (fromBlocks (Y false false) (Y false true) (Y true false) (Y true true))
theorem substitution_parameter_entry (s t : Bool) (Y : Bool → Bool → upper_half_plane_relation (g + r) R) : exists_subst_hom_preserving_constant s t (par_102 Y) = Y s t := by
  ext a b; cases s <;> cases t <;> simp [exists_subst_hom_preserving_constant, par_102, embed_doubled_index]
theorem ext_substitution {Y Z : upper_half_plane_relation ((g + g) + (r + r)) R} (h : ∀ s t, exists_subst_hom_preserving_constant s t Y = exists_subst_hom_preserving_constant s t Z) : Y = Z := by
  ext a b
  obtain ⟨a, rfl⟩ := (double_block_equiv g r).surjective a
  obtain ⟨b, rfl⟩ := (double_block_equiv g r).surjective b
  rcases a with a | a <;> rcases b with b | b
  exacts [congrFun (congrFun (h false false) a) b, congrFun (congrFun (h false true) a) b,
    congrFun (congrFun (h true false) a) b, congrFun (congrFun (h true true) a) b]
variable [CommRing R]
def lie_comparison_of_root_relations (A : Bool → upper_half_plane_relation (g + r) R) : upper_half_plane_relation ((g + g) + (r + r)) R := sum_root_multiplicity_eq_degree (A false) (A true)
theorem block_diagonal_entry (s t : Bool) (A : Bool → upper_half_plane_relation (g + r) R) : exists_subst_hom_preserving_constant s t (lie_comparison_of_root_relations A) = if s = t then A s else 0 :=
  substitution_parameter_entry s t fun s t => if s = t then A s else 0
theorem subst_mul_3 (s t : Bool) (Y Z : upper_half_plane_relation ((g + g) + (r + r)) R) :
    exists_subst_hom_preserving_constant s t (Y * Z) = exists_subst_hom_preserving_constant s false Y * exists_subst_hom_preserving_constant false t Z + exists_subst_hom_preserving_constant s true Y * exists_subst_hom_preserving_constant true t Z := by
  ext a b
  simp only [exists_subst_hom_preserving_constant, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← (double_block_equiv g r).sum_comp, Fintype.sum_sum_type]; rfl
theorem subst_block_mul (s t : Bool) (A : Bool → upper_half_plane_relation (g + r) R) (Y) : exists_subst_hom_preserving_constant s t (lie_comparison_of_root_relations A * Y) = A s * exists_subst_hom_preserving_constant s t Y := by
  rw [subst_mul_3, block_diagonal_entry, block_diagonal_entry]; cases s <;> simp
theorem block_mul_diagonal (s t : Bool) (A : Bool → upper_half_plane_relation (g + r) R) (Y) : exists_subst_hom_preserving_constant s t (Y * lie_comparison_of_root_relations A) = exists_subst_hom_preserving_constant s t Y * A t := by
  rw [subst_mul_3, block_diagonal_entry, block_diagonal_entry]; cases t <;> simp
def block_projection (s t : Bool) : upper_half_plane_relation ((g + g) + (r + r)) R →ₗ[R] upper_half_plane_relation (g + r) R := ⟨⟨exists_subst_hom_preserving_constant s t, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem substitution_sub (s t : Bool) (Y Z : upper_half_plane_relation ((g + g) + (r + r)) R) : exists_subst_hom_preserving_constant s t (Y - Z) = exists_subst_hom_preserving_constant s t Y - exists_subst_hom_preserving_constant s t Z := rfl
theorem substitution_map_add (s t : Bool) (Y Z : upper_half_plane_relation ((g + g) + (r + r)) R) : exists_subst_hom_preserving_constant s t (Y + Z) = exists_subst_hom_preserving_constant s t Y + exists_subst_hom_preserving_constant s t Z := rfl
theorem substitution_map_smul (s t : Bool) (c : R) (Y : upper_half_plane_relation ((g + g) + (r + r)) R) : exists_subst_hom_preserving_constant s t (c • Y) = c • exists_subst_hom_preserving_constant s t Y := rfl
theorem map_mem_differential_space {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A : Bool → upper_half_plane_relation (g + r) R) :
    (lie_comparison_of_root_relations A).map f = lie_comparison_of_root_relations fun j => (A j).map f := ext_substitution fun s t => by
  change (exists_subst_hom_preserving_constant s t (lie_comparison_of_root_relations A)).map f = _
  rw [block_diagonal_entry, block_diagonal_entry]; split_ifs
  · rfl
  · exact Matrix.map_zero f h
theorem standard_form_eq_constant_family : J (Fin ((g + g) + (r + r))) R = lie_comparison_of_root_relations fun _ => J (Fin (g + r)) R := ext_substitution fun s t => by
  rw [block_diagonal_entry]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [exists_subst_hom_preserving_constant, embed_doubled_index, double_block_equiv, J, one_apply]
theorem double_matrix_eq_block_diagonal : eventually_bounded_family_relation_of_mem_adjoin (g + g) (r + r) R = lie_comparison_of_root_relations fun _ => eventually_bounded_family_relation_of_mem_adjoin g r R := ext_substitution fun s t => by
  have h1 : ∀ a, exists_continuous_polynomial_divided_difference (g + g) (r + r) R (cone_add_add_swap g r g r (.inl a)) = exists_continuous_polynomial_divided_difference g r R a := fun a => by
    induction a using Fin.addCases <;> simp [cone_add_add_swap, exists_continuous_polynomial_divided_difference]
  have h2 : ∀ a, exists_continuous_polynomial_divided_difference (g + g) (r + r) R (cone_add_add_swap g r g r (.inr a)) = exists_continuous_polynomial_divided_difference g r R a := fun a => by
    induction a using Fin.addCases <;> simp [cone_add_add_swap, exists_continuous_polynomial_divided_difference]
  rw [block_diagonal_entry]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [exists_subst_hom_preserving_constant, embed_doubled_index, double_block_equiv, eventually_bounded_family_relation_of_mem_adjoin, diagonal_apply, h1, h2]
theorem scaled_block_entry {c : R} {Y : upper_half_plane_relation ((g + g) + (r + r)) R} : ArithmeticAnalyticParametrization c Y ↔ ∀ s t,
    (exists_subst_hom_preserving_constant t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * exists_subst_hom_preserving_constant s t Y = 0 ∧
      exists_subst_hom_preserving_constant s t Y * eventually_bounded_family_relation_of_mem_adjoin g r R = c • if s = t then eventually_bounded_family_relation_of_mem_adjoin g r R else 0 := by
  have e1 : ∀ s t, exists_subst_hom_preserving_constant s t (Yᵀ * J _ R + J _ R * Y) = (exists_subst_hom_preserving_constant t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * exists_subst_hom_preserving_constant s t Y :=
    fun s t => by rw [standard_form_eq_constant_family, substitution_map_add, subst_block_mul, block_mul_diagonal]; rfl
  have e2 : ∀ s t, exists_subst_hom_preserving_constant s t (Y * eventually_bounded_family_relation_of_mem_adjoin _ _ R) = exists_subst_hom_preserving_constant s t Y * eventually_bounded_family_relation_of_mem_adjoin g r R := fun s t => by rw [double_matrix_eq_block_diagonal, block_mul_diagonal]
  have spe_100 : ∀ s t, exists_subst_hom_preserving_constant s t (c • eventually_bounded_family_relation_of_mem_adjoin (g + g) (r + r) R) = c • if s = t then eventually_bounded_family_relation_of_mem_adjoin g r R else 0 := fun s t => by
    rw [double_matrix_eq_block_diagonal, substitution_map_smul, block_diagonal_entry]
  exact ⟨fun h s t => ⟨by rw [← e1, h.1]; rfl, by rw [← e2, h.2, spe_100]⟩,
    fun h => ⟨ext_substitution fun s t => by rw [e1, (h s t).1]; rfl, ext_substitution fun s t => by rw [e2, spe_100, (h s t).2]⟩⟩
theorem analytic_parametrization_of_family {c : R} {A : Bool → upper_half_plane_relation (g + r) R} (h : ∀ j, ArithmeticAnalyticParametrization c (A j)) : ArithmeticAnalyticParametrization c (lie_comparison_of_root_relations A) := scaled_block_entry.2 fun s t => by
  by_cases e : s = t
  · subst e; simp only [block_diagonal_entry, if_true]; exact h s
  · simp [block_diagonal_entry, e, Ne.symm e]
theorem ArithmeticAnalyticParametrization.exists_subst_hom_preserving_constant {c : R} {Y : upper_half_plane_relation ((g + g) + (r + r)) R} (h : ArithmeticAnalyticParametrization c Y) (s : Bool) : ArithmeticAnalyticParametrization c (exists_subst_hom_preserving_constant s s Y) := by
  have := scaled_block_entry.1 h s s
  rwa [if_pos rfl] at this
theorem projection_difference_neg_identity : ArithmeticAnalyticParametrization (-1 : R) (pp g r R - eventually_bounded_family_relation_of_mem_adjoin g r R) :=
  ⟨by rw [PlaceSpecialization, transpose_sub, transpose_pp, transpose_adjoined_matrix, mul_sub, symplectic_matrix_intertwining, symplectic_intertwining]; noncomm_ring, by rw [sub_mul, projection_mul_extension_eq_zero, constant_extension_identity]; simp⟩
end
theorem DifferentialGeneratingSystem.invariant_block_sum (F : DifferentialGeneratingSystem) {T : Bool → WittCoordinateLift (g + r)} (h : ∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) :
    polynomial_sum_bound (T false) (T true) ∈ theta_coordinate_value_pow_four_transform (g + g) (r + r) ∧ transfer_invariant_valuation_predicate (polynomial_sum_bound (T false) (T true)) = lie_comparison_of_root_relations fun j => transfer_invariant_valuation_predicate (T j) :=
  have k := (F.card_budget_le g r g r).1 (T false) (T true)
  ⟨k.1.2 ⟨h _, h _⟩, k.2.2 (k.1.2 ⟨h _, h _⟩)⟩
section
variable {G : Type} [Group G] {ρ : Bool → G →* GermExpressionBound (g + r)} {π : Bool → G →* GermExpressionBound g} {𝒯 : Set (Bool → WittCoordinateLift (g + r))}
theorem base_change_difference_bound (F : DifferentialGeneratingSystem) (M : PairedSiegelActions ρ π 𝒯) {T T'} (h : T ∈ 𝒯) (h' : T' ∈ 𝒯) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G),
    ∀ Y, rational_block_condition Y → ∀ s t, (transfer_invariant_valuation_predicate (T s) - transfer_invariant_valuation_predicate (T' s)) * arithmetic_analytic_parametrization_base_change ℂ (exists_subst_hom_preserving_constant s t Y) - arithmetic_analytic_parametrization_base_change ℂ (exists_subst_hom_preserving_constant s t Y) * (transfer_invariant_valuation_predicate (T t) - transfer_invariant_valuation_predicate (T' t)) =
      ∑ i, c i • (integral_matrix_over_ring ℂ (ρ s (γ i)) * arithmetic_analytic_parametrization_base_change ℂ (exists_subst_hom_preserving_constant s t Y) * integral_matrix_over_ring ℂ (ρ t (γ i))⁻¹ - arithmetic_analytic_parametrization_base_change ℂ (exists_subst_hom_preserving_constant s t Y)) := by
  obtain ⟨n, c, γ, k⟩ := M.mon T h T' h'
  refine ⟨n, c, γ, fun Y hY s t => ?_⟩
  have := congrArg (block_projection s t) (k Y hY)
  rw [map_sum, (F.invariant_block_sum (M.mem T h)).2, (F.invariant_block_sum (M.mem T' h')).2] at this
  refine .trans ?_ (this.trans (Finset.sum_congr rfl fun i _ => ?_))
  · change _ = exists_subst_hom_preserving_constant s t _
    simp only [sub_mul, mul_sub, substitution_sub, subst_block_mul, block_mul_diagonal]; rfl
  · change c i • arithmetic_analytic_parametrization_base_change ℂ (exists_subst_hom_preserving_constant s t ((lie_comparison_of_root_relations fun j => (ρ j (γ i)).1).map (Int.cast : ℤ → ℚ) * Y *
      (lie_comparison_of_root_relations fun j => ((ρ j (γ i))⁻¹).1).map (Int.cast : ℤ → ℚ) - Y)) = _
    rw [map_mem_differential_space _ Int.cast_zero, map_mem_differential_space _ Int.cast_zero, substitution_sub, block_mul_diagonal, subst_block_mul, matrix_base_change_sub, matrix_condition_base_change_mul, matrix_condition_base_change_mul,
      ← integral_matrix_base_change (K := ℂ), ← integral_matrix_base_change (K := ℂ)]
    rfl

theorem lie_compatible_of_orthogonal_splitting (F : DifferentialGeneratingSystem) (M : PairedSiegelActions ρ π 𝒯) {𝔲 : Sub r} (u : OrthogonalMatrixSplitting 𝔲) {s} (hs : s ∈ 𝒯) :
    ∀ T ∈ 𝒯, is_admissible_matrix.lie_subspace_compatible (lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true))) (T true) := fun T hT => by
  have le : lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true)) ≤ arithmetic_lie_lift 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, one_action_apply_2] at this
  have st : ∀ γ, ∀ A ∈ lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true)), period_relation_action ℚ (ρ true γ) A ∈ lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true)) :=
    fun γ A h δ => by rw [← period_action_map_mul, ← map_mul]; exact h _
  have shifted_commutator_sandwich_eq_zero : ∀ T ∈ 𝒯, ∀ A ∈ lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true)), (transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (s true)) * arithmetic_analytic_parametrization_base_change ℂ A -
      arithmetic_analytic_parametrization_base_change ℂ A * (transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (s true)) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true))) := fun T hT A hA => by
    obtain ⟨n, c, γ, k⟩ := base_change_difference_bound F M hT hs
    obtain ⟨d, hd⟩ := theta_elimination_iff.1 (commutator_stability_of_lift.1 (le hA)).2
    have := k (lie_comparison_of_root_relations fun _ => A) (theta_elimination_iff.2 ⟨d, analytic_parametrization_of_family fun _ => hd⟩) true true
    rw [block_diagonal_entry, if_pos rfl] at this
    rw [this]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (base_change_mem_complex_lie hA))
    have := base_change_mem_complex_lie (st (γ i) A hA)
    rwa [base_change_period_action] at this
  refine ⟨M.mem T hT _, fun A hA => (commutator_stability_of_lift.1 (le hA)).2, fun A hA => ?_⟩
  have mul_106 : transfer_invariant_valuation_predicate (s true) * arithmetic_analytic_parametrization_base_change ℂ A - arithmetic_analytic_parametrization_base_change ℂ A * transfer_invariant_valuation_predicate (s true) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true))) :=
    mem_complexification_iff.2 fun l γ => by
      rw [← map_period_relation_action]
      refine mem_complexification_iff.1 ?_ l
      rw [period_action_bracket, ← base_change_period_action, ← (F.arithmetic_action_invariant_transform (M.mem s hs _) (M.admissible_on_group true γ).1).2]
      convert add_mem (linear_map_mem_of_span le (shifted_commutator_sandwich_eq_zero _ (M.trace_span_of_paired_scalars γ s hs) _ (st γ A hA)))
        ((F.exists_spanning_field_generators (F.arithmetic_lie_lift_small_range (M.mem s hs _) u)).2.2 _ (hA γ)) using 1
      change _ = _ + (_ * arithmetic_analytic_parametrization_base_change ℂ _ - arithmetic_analytic_parametrization_base_change ℂ _ * _)
      noncomm_ring
  convert add_mem (shifted_commutator_sandwich_eq_zero T hT A hA) mul_106 using 1
  change _ * arithmetic_analytic_parametrization_base_change ℂ _ - arithmetic_analytic_parametrization_base_change ℂ _ * _ = _
  noncomm_ring
end
theorem homogeneous_triple_comparison (F : DifferentialGeneratingSystem) : local_number_field_condition_2 := fun _ _ _ _ ρ _ _ 𝔲 M u s hs => ⟨lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true)), fun _ => Iff.rfl,
  lie_compatible_of_orthogonal_splitting F M u hs, fun _ hT => F.lie_lift_subset_witt_lift (M.mem s hs _) u ⟨hT.1, linear_map_mem_of_span (fun A h => by
    have := h 1
    rwa [map_one, one_action_apply_2] at this) hT.2⟩, fun _ => F.mem_lift_of_mem_normalizer (M.mem s hs _) u⟩

section
variable {A : Type} [Ring A] [Algebra ℂ A] {p q : A} (pp : p * p = p) (qq : q * q = q) (exists_coordinate_slice_degree_lt_three : p * q = 0) (qp : q * p = 0)
theorem associated_of_dvd_of_support_subset {a b c : A} (h : a * b = c) (z : A) : a * (b * z) = c * z := by rw [← mul_assoc, h]
include pp qq exists_coordinate_slice_degree_lt_three qp
theorem paired_projection_decomposition {u D₁ D₂ : A} {c : ℂ} (paired_splitting_comparison : u * q = c • q) (pu : p * u = -(c • p)) (hu : u = u * p + q * u - q * u * p)
    (d₁ : D₁ * q = 0 ∧ p * D₁ = 0) (d₂ : D₂ * q = 0 ∧ p * D₂ = 0) {n : ℕ} (μ : Fin n → ℂ) (a a' b b' : Fin n → A)
    (h : ∀ i, (a i * q = q ∧ p * a i = p) ∧ (a' i * q = q ∧ p * a' i = p) ∧ (b i * q = q ∧ p * b i = p) ∧
      b' i * q = q ∧ p * b' i = p)
    (h_loc_5274 : D₁ * (p - q) - (p - q) * D₁ = ∑ i, μ i • (a i * (p - q) * a' i - (p - q)))
    (h_loc_5346 : D₂ * (p - q) - (p - q) * D₂ = ∑ i, μ i • (b i * (p - q) * b' i - (p - q)))
    (h21 : D₂ * (1 - p - q) - (1 - p - q) * D₁ = ∑ i, μ i • (b i * (1 - p - q) * a' i - (1 - p - q)))
    (h12 : D₁ * (p + q - 1) - (p + q - 1) * D₂ = ∑ i, μ i • (a i * (p + q - 1) * b' i - (p + q - 1))) :
    (D₂ - D₁) * u - u * (D₂ - D₁) = ∑ i, μ i • (b i * a' i * u * (a i * b' i) - u) := by
  have e1 : (D₂ - D₁) * (u * p + q * u - q * u * p) - (u * p + q * u - q * u * p) * (D₂ - D₁) =
      (D₂ * (1 - p - q) - (1 - p - q) * D₁) * (u * p) - q * u * (D₁ * (p + q - 1) - (p + q - 1) * D₂)
      - c • (D₂ * (p - q) - (p - q) * D₂) - c • (D₁ * (p - q) - (p - q) * D₁)
      + q * u * (D₁ * (p - q) - (p - q) * D₁) - (D₁ * (p - q) - (p - q) * D₁) * (u * p) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, exists_coordinate_slice_degree_lt_three, qp, paired_splitting_comparison, pu, associated_of_dvd_of_support_subset pp, associated_of_dvd_of_support_subset qq,
      associated_of_dvd_of_support_subset exists_coordinate_slice_degree_lt_three, associated_of_dvd_of_support_subset qp, associated_of_dvd_of_support_subset paired_splitting_comparison, associated_of_dvd_of_support_subset pu, d₁.1, d₁.2, d₂.1, d₂.2, associated_of_dvd_of_support_subset d₁.1, associated_of_dvd_of_support_subset d₁.2, associated_of_dvd_of_support_subset d₂.1, associated_of_dvd_of_support_subset d₂.2, mul_zero,
      zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [← hu, h_loc_5274, h_loc_5346, h21, h12] at e1
  rw [e1]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, le_one_sub_inv_mul⟩, ⟨iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩, a7, iterate_ack_six_le_ack_eight⟩ := h i
  conv_rhs => rw [hu]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, exists_coordinate_slice_degree_lt_three, qp, paired_splitting_comparison, pu, associated_of_dvd_of_support_subset pp, associated_of_dvd_of_support_subset qq,
    associated_of_dvd_of_support_subset exists_coordinate_slice_degree_lt_three, associated_of_dvd_of_support_subset qp, associated_of_dvd_of_support_subset paired_splitting_comparison, associated_of_dvd_of_support_subset pu, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, associated_of_dvd_of_support_subset a1, associated_of_dvd_of_support_subset a2, associated_of_dvd_of_support_subset a3, associated_of_dvd_of_support_subset le_one_sub_inv_mul, associated_of_dvd_of_support_subset iterate_two_pow_le_ack, associated_of_dvd_of_support_subset iterate_ack_le_higher_ack,
    associated_of_dvd_of_support_subset a7, associated_of_dvd_of_support_subset iterate_ack_six_le_ack_eight, mul_zero, zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  module
theorem double_eq_commutator_expression {y w : A} (h_loc_16677 : y * q = 0) (filtered_coefficient_height_estimate : p * y = 0) (hy : y = y * p + q * y - q * y * p) (exists_homogeneous_auxiliary_family : w * q = -q)
    (exists_uniform_valuation_bound_of_is_algebraic : p * w = p) (hw : w = w * p + q * w - q * w * p) :
    (2 : ℂ) • y = (3 : ℂ) • (y * w - w * y) - ((y * w - w * y) * w - w * (y * w - w * y)) := by
  rw [hy, hw]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pp, qq, exists_coordinate_slice_degree_lt_three, qp, h_loc_16677, filtered_coefficient_height_estimate, exists_homogeneous_auxiliary_family, exists_uniform_valuation_bound_of_is_algebraic, associated_of_dvd_of_support_subset pp, associated_of_dvd_of_support_subset qq,
    associated_of_dvd_of_support_subset exists_coordinate_slice_degree_lt_three, associated_of_dvd_of_support_subset qp, associated_of_dvd_of_support_subset h_loc_16677, associated_of_dvd_of_support_subset filtered_coefficient_height_estimate, associated_of_dvd_of_support_subset exists_homogeneous_auxiliary_family, associated_of_dvd_of_support_subset exists_uniform_valuation_bound_of_is_algebraic, mul_zero, zero_mul, mul_neg, neg_mul]
  module
end
def principal_block_linear_map (R : Type) [CommRing R] : upper_half_plane_relation (g + r) R →ₗ[R] upper_half_plane_relation g R := ⟨⟨algebraic_descent_of_valuation_tests, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem descent_mul_eq {γ δ : GermExpressionBound (g + r)} {γ₀ δ₀ : GermExpressionBound g} (h : laurent_series_compatible γ) (k : laurent_series_compatible δ) (e : γ₀.1 = algebraic_descent_of_valuation_tests γ.1) (f : δ₀.1 = algebraic_descent_of_valuation_tests δ.1) :
    (γ₀ * δ₀).1 = algebraic_descent_of_valuation_tests (γ * δ).1 := by
  have z : integral_matrix_over_ring ℤ δ = δ.1 := by ext; simp [integral_matrix_over_ring]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, e, f,
    algebraic_descent_mul (X := 1) (Y := 1) (by rw [adjoin_constants_int_eq.1 h, mul_one]) (by rw [← z, projection_mul_integral_matrix k, one_mul])]
theorem lie_commutator_criterion {𝔥 : Lie (g + r)} {w : upper_half_plane_relation (g + r) ℚ} (hw : w ∈ 𝔥) (tez_100 : ArithmeticAnalyticParametrization (-1) w) (twm_100 : algebraic_descent_of_valuation_tests w = 0) {y : upper_half_plane_relation (g + r) ℂ}
    (mixed_anticommutator_eq_scaled_delta : ArithmeticAnalyticParametrization 0 y) (y2 : algebraic_descent_of_valuation_tests y = 0) (k : y * arithmetic_analytic_parametrization_base_change ℂ w - arithmetic_analytic_parametrization_base_change ℂ w * y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) : y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 := by
  have analytic_tensor_entry := tez_100.arithmetic_analytic_parametrization_base_change (K := ℂ)
  refine (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_
  rw [double_eq_commutator_expression (projection_projection_eq_inter g r ℂ) (constant_extension_identity g r ℂ) (projection_mul_extension_eq_zero g r ℂ) (projection_mul_inclusion_eq_zero g r ℂ) (by simpa using mixed_anticommutator_eq_scaled_delta.2) (by simpa using mixed_anticommutator_eq_scaled_delta.p) (projector_commutator_eq mixed_anticommutator_eq_scaled_delta y2)
    (by simpa using analytic_tensor_entry.2) (by simpa using analytic_tensor_entry.p) (projector_commutator_eq analytic_tensor_entry (by change arithmetic_analytic_parametrization_base_change ℂ (algebraic_descent_of_valuation_tests w) = 0; rw [twm_100, matrix_base_change_zero]))]
  exact sub_mem (Submodule.smul_mem _ _ k) (commutator_mem_scalar_extension (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ k _ (base_change_mem_complex_lie hw))

theorem abs_val_form_le (F : DifferentialGeneratingSystem) : valued_field_tower_condition_1 := fun g r G _ ρ π 𝒯 𝔲 b M u hb cl s hs exists_alg_equiv_of_fixed_values T hT => by
  have ms' := M.mem s hs true
  have hP := fun j γ => (M.admissible_on_group j γ).1
  have key : ∀ T' ∈ 𝒯, transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (T' true) - (transfer_invariant_valuation_predicate (T false) - transfer_invariant_valuation_predicate (T' false)) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (arithmetic_lie_lift 𝔲 (s true)) := by
    intro T' hT'
    have d : ∀ j, ArithmeticAnalyticParametrization 0 (transfer_invariant_valuation_predicate (T j) - transfer_invariant_valuation_predicate (T' j)) := fun j => by
      simpa using (F.analytic_parametrization_neg_i (M.mem T hT j)).fg_adjoin_and_is_transcendence_basis (F.analytic_parametrization_neg_i (M.mem T' hT' j))
    have x1 : ArithmeticAnalyticParametrization 0 (transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (T' true) - (transfer_invariant_valuation_predicate (T false) - transfer_invariant_valuation_predicate (T' false))) := by simpa using (d true).fg_adjoin_and_is_transcendence_basis (d false)
    have deformed_anticommutator : algebraic_descent_of_valuation_tests (transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (T' true) - (transfer_invariant_valuation_predicate (T false) - transfer_invariant_valuation_predicate (T' false))) =
        exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (T true)) - complex_of_rooted_direction_system (local_component_lifting (T' true)) - (complex_of_rooted_direction_system (local_component_lifting (T false)) - complex_of_rooted_direction_system (local_component_lifting (T' false)))) := by
      simp only [valuation_descent_sub, matrix_transform_sub, F.projection_matrix_compatibility (M.mem T hT _), F.projection_matrix_compatibility (M.mem T' hT' _)]
    have s1 : ∀ y ∈ arithmetic_lie_lift 𝔲 (s true), algebraic_descent_of_valuation_tests y = 0 → (transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (T' true) - (transfer_invariant_valuation_predicate (T false) - transfer_invariant_valuation_predicate (T' false))) * arithmetic_analytic_parametrization_base_change ℂ y -
        arithmetic_analytic_parametrization_base_change ℂ y * (transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (T' true) - (transfer_invariant_valuation_predicate (T false) - transfer_invariant_valuation_predicate (T' false))) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (arithmetic_lie_lift 𝔲 (s true)) := by
      intro y hy frame_residual
      obtain ⟨c, hc⟩ := theta_elimination_iff.1 (commutator_stability_of_lift.1 hy).2
      obtain ⟨n, μ, γ, k⟩ := base_change_difference_bound F M hT hT'
      have shifted_commutator_sandwich_eq_zero := k (lie_comparison_of_root_relations fun _ => pp g r ℚ - eventually_bounded_family_relation_of_mem_adjoin g r ℚ) (theta_elimination_iff.2 ⟨_, analytic_parametrization_of_family fun _ => projection_difference_neg_identity⟩)
      have mul_106 := k (par_102 fun s t => cond s (cond t 0 (1 - pp g r ℚ - eventually_bounded_family_relation_of_mem_adjoin g r ℚ)) (cond t (pp g r ℚ + eventually_bounded_family_relation_of_mem_adjoin g r ℚ - 1) 0))
        (theta_elimination_iff.2 ⟨0, scaled_block_entry.2 fun s t => by
          cases s <;> cases t <;>
            simp [substitution_parameter_entry, transpose_pp, transpose_adjoined_matrix, sub_mul, add_mul, mul_sub, mul_add, symplectic_matrix_intertwining, symplectic_intertwining, projection_mul_extension_eq_zero, constant_extension_identity] <;> abel⟩)
      have h_loc_5274 := shifted_commutator_sandwich_eq_zero false false
      have h_loc_5346 := shifted_commutator_sandwich_eq_zero true true
      have h21 := mul_106 true false
      have h12 := mul_106 false true
      simp only [block_diagonal_entry, substitution_parameter_entry, if_true, cond_true, cond_false, matrix_base_change_sub, matrix_base_change_add, matrix_base_change_one, base_change_pp, map_rational_coordinate_matrix] at h_loc_5274 h_loc_5346 h21 h12
      have c' := hc.arithmetic_analytic_parametrization_base_change (K := ℂ)
      rw [paired_projection_decomposition (projection_projection_eq_inter g r ℂ) (constant_extension_identity g r ℂ) (projection_mul_extension_eq_zero g r ℂ) (projection_mul_inclusion_eq_zero g r ℂ) c'.2 c'.p
        (projector_commutator_eq c' (by change arithmetic_analytic_parametrization_base_change ℂ (algebraic_descent_of_valuation_tests y) = 0; rw [frame_residual, matrix_base_change_zero])) ⟨by simpa using (d false).2, by simpa using (d false).p⟩
        ⟨by simpa using (d true).2, by simpa using (d true).p⟩ μ _ _ _ _ (fun i => ⟨⟨mul_adjoined_constants_eq (hP _ _), projection_mul_integral_matrix (hP _ _)⟩,
          ⟨mul_adjoined_constants_eq (admissible_inv (hP _ _)), projection_mul_integral_matrix (admissible_inv (hP _ _))⟩, ⟨mul_adjoined_constants_eq (hP _ _), projection_mul_integral_matrix (hP _ _)⟩,
          mul_adjoined_constants_eq (admissible_inv (hP _ _)), projection_mul_integral_matrix (admissible_inv (hP _ _))⟩) h_loc_5274 h_loc_5346 h21 h12]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (base_change_mem_complex_lie hy))
      have := (period_action_mem_iff (exists_alg_equiv_of_fixed_values (γ i)) _).1 (base_change_mem_complex_lie hy)
      rwa [period_relation_action, _root_.mul_inv_rev, inv_inv, integral_matrix_mul, integral_matrix_mul] at this
    have com_109 := M.pure.key false true (exists_indicator_witnesses (π true) (π false) Set.univ 1)
      (fun γ => indicator_witness_conjugation (Submonoid.subset_closure trivial)) _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ _ (mem_generated_submodule mem_indicator_witnesses)
    rw [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, ← term_map_sub] at com_109
    obtain ⟨w, wei_121, tez_100, twm_100⟩ := F.exp_coordinate_formula ms'
    have hw : w ∈ arithmetic_lie_lift 𝔲 (s true) := F.witt_splitting_of_transform ms' u ((le_sup_left : is_admissible_matrix.subobject_of_weighted_submodule _ ≤ witt_lie_lift 𝔲 _) wei_121)
    generalize transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (T' true) - (transfer_invariant_valuation_predicate (T false) - transfer_invariant_valuation_predicate (T' false)) = x at *
    generalize complex_of_rooted_direction_system (local_component_lifting (T true)) - complex_of_rooted_direction_system (local_component_lifting (T' true)) - (complex_of_rooted_direction_system (local_component_lifting (T false)) - complex_of_rooted_direction_system (local_component_lifting (T' false))) = x₀ at *
    have mul_vec_eq_zero_of_det_ne_zero : ∀ A ∈ arithmetic_lie_lift 𝔲 (s true), x * arithmetic_analytic_parametrization_base_change ℂ A - arithmetic_analytic_parametrization_base_change ℂ A * x ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (arithmetic_lie_lift 𝔲 (s true)) := fun A hA => by
      obtain ⟨c, hc⟩ := theta_elimination_iff.1 (commutator_stability_of_lift.1 hA).2
      have c' := hc.arithmetic_analytic_parametrization_base_change (K := ℂ)
      have s2 : cont_diff_at_complex_linear_apply (is_term_add x₀) (arithmetic_analytic_parametrization_base_change ℝ (algebraic_descent_of_valuation_tests A)) ∈ extend_matrix_subspace ℝ ((arithmetic_lie_lift 𝔲 (s true)).toSubmodule.map (principal_block_linear_map ℚ)) :=
        map_span_mem_of_generators ⟨⟨fun y => cont_diff_at_complex_linear_apply y (arithmetic_analytic_parametrization_base_change ℝ (algebraic_descent_of_valuation_tests A)), fun _ _ => iterated_transform_add _ _ _⟩, fun _ _ => eval_homogeneous_smul _ _ _⟩ _ (by
          rintro _ ⟨γ, -, rfl⟩
          change cont_diff_at_complex_linear_apply (Matrix.map (germ_derivation_polynomial _ * 1 * germ_derivation_polynomial _) _) _ ∈ _
          rw [mul_one, ← germ_map_mul, eval_period_action_polynomial, ← base_change_period_action, ← descent_period_relation_action hc (germ_condition_mul (hP true γ) (admissible_inv (hP false γ)))
            (descent_mul_eq (hP _ _) (admissible_inv (hP _ _)) (M.admissible_on_group _ _).2 (by simpa only [map_inv] using (M.admissible_on_group false γ⁻¹).2))]
          exact map_mem_matrix_span ⟨_, (intertwine_conj_iff (exists_alg_equiv_of_fixed_values γ) A).1 hA, rfl⟩) _ com_109
      rw [ad_apply_eq_commutator, ← mem_extended_matrix_subspace, matrix_transform_sub, real_matrix_map_mul, real_matrix_map_mul, complexify_real_base_change, ← deformed_anticommutator] at s2
      obtain ⟨A', a1, a2⟩ : _ ∈ (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (arithmetic_lie_lift 𝔲 (s true))).map (principal_block_linear_map ℂ) :=
        map_scalar_extension_mem LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, base_change_mem_complex_lie hB, rfl⟩) _ s2
      obtain ⟨e, he⟩ := exists_arithmetic_analytic_parametrization (fun _ h => (commutator_stability_of_lift.1 h).2) a1
      have a3 := add_mem a1 (Submodule.smul_mem _ e (base_change_mem_complex_lie hw))
      have analytic_tensor_entry := tez_100.arithmetic_analytic_parametrization_base_change (K := ℂ)
      have := lie_commutator_criterion hw tez_100 twm_100 (y := x * arithmetic_analytic_parametrization_base_change ℂ A - arithmetic_analytic_parametrization_base_change ℂ A * x - (A' + e • arithmetic_analytic_parametrization_base_change ℂ w))
        (by simpa using (x1.exists_integral_commutator_expansion c').fg_adjoin_and_is_transcendence_basis (he.add (analytic_tensor_entry.smul e)))
        (by rw [valuation_descent_sub, valuation_descent_sub, descent_add, descent_smul, descent_mul_1 x1 c', descent_mul_1 c' x1, show algebraic_descent_of_valuation_tests A' = _ from a2,
              show algebraic_descent_of_valuation_tests (arithmetic_analytic_parametrization_base_change ℂ w) = arithmetic_analytic_parametrization_base_change ℂ (algebraic_descent_of_valuation_tests w) from rfl, twm_100, matrix_base_change_zero, smul_zero, add_zero]; exact sub_self _)
        (by
          have evr_100 := s1 _ (ad_mem_of_mem_derivation_residue hA hw) (by rw [valuation_descent_sub, descent_mul_1 hc tez_100, descent_mul_1 tez_100 hc, twm_100]; simp)
          have blm_100 := commutator_mem_scalar_extension (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ (s1 w hw twm_100) _ (base_change_mem_complex_lie hA)
          have def_100 := commutator_mem_scalar_extension (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ a3 _ (base_change_mem_complex_lie hw)
          rw [matrix_base_change_sub, matrix_condition_base_change_mul, matrix_condition_base_change_mul] at evr_100
          convert sub_mem (add_mem evr_100 blm_100) def_100 using 1
          generalize A' + e • arithmetic_analytic_parametrization_base_change ℂ w = B
          noncomm_ring)
      simpa using add_mem this a3
    exact mem_complexification_iff.2 fun l => F.mem_lift_of_mem_normalizer ms' u (theta_elimination_iff.2 ⟨_, x1.scaled_det_eq_of_mem_span l⟩) (mem_normalizer_iff_commutator.2 fun A hA => by
      have := mem_complexification_iff.1 (mul_vec_eq_zero_of_det_ne_zero A hA) l
      rwa [map_sub_linear, map_base_change_mul, map_mul_base_change] at this)
  have cc : ∀ j, ContinuousOn (fun τ : Bool → WittCoordinateLift (g + r) => transfer_invariant_valuation_predicate (τ j)) {τ | ∀ j, τ j ∈ theta_coordinate_value_pow_four_transform g r} := fun j =>
    F.continuous_at_of_det_ne_zero.comp (continuous_apply j).continuousOn fun τ h => h j
  have := ((((continuousOn_const.sub (cc true)).sub (continuousOn_const.sub (cc false))) (fun _ => b)
    fun _ => hb).mono M.mem).mem_closure cl key
  rw [(is_admissible_matrix.exists_uniform_bound_of_small_sq_integral _).closed_of_finiteDimensional.closure_eq] at this
  simpa using this

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
