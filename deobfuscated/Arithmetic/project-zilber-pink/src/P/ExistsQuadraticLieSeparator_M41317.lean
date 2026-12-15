import P.ExistsQuarticThetaRelation_M07759
import P.ExistsSubstHomPreservingConstant_M96978
import P.FgAdjoinAndIsTranscendenceBasis_M78870
set_option autoImplicit false
noncomputable section

section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem finite_bounded_integer_matrix_fiber {A : upper_half_plane_relation (g + r) ℚ} (h : rational_block_condition A) :
    A ∈ Submodule.span ℚ {x | rational_block_condition x ∧ ∃ B : upper_half_plane_relation (g + r) ℤ, (∀ i j, |B i j| ≤ 2) ∧ exists_derivation_over_algebraic_extension B = x} := by
  obtain ⟨h1, c, h2⟩ := h
  let W : upper_half_plane_relation (g + r) ℤ := diagonal (Sum.elim 1 (-1))
  have tez_100 : PlaceSpecialization (exists_derivation_over_algebraic_extension W) := by
    ext (i | i) (j | j) <;> simp [W, exists_derivation_over_algebraic_extension, J, diagonal_map, one_apply] <;> split_ifs <;> simp
  have twm_100 : ∀ j, exists_derivation_over_algebraic_extension W *ᵥ low ℚ g j = low ℚ g j := fun j => by simp [W, exists_derivation_over_algebraic_extension, low, diagonal_map]
  have analytic_tensor_entry : ∀ i j, |W i j| ≤ 2 := by
    rintro (i | i) (j | j) <;> simp only [W, diagonal_apply] <;> split_ifs <;> simp
  have theta_pair_condition := J_squared (Fin (g + r)) ℚ
  have automorphy_factor_ne_zero_of_iso : exists_derivation_over_algebraic_extension (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply]
  obtain ⟨s, hs⟩ : ∃ s, J (Fin (g + r)) ℚ * (A - c • exists_derivation_over_algebraic_extension W) = s := ⟨_, rfl⟩
  have s1 : sᵀ = s := by
    rw [← hs, transpose_mul, J_transpose, transpose_sub, transpose_smul, mul_neg, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left tez_100]
    module
  have s2 : ∀ p j, s p (.inl (Fin.natAdd g j)) = 0 := fun p j => by
    have : s *ᵥ low ℚ g j = 0 := by rw [← hs, ← mulVec_mulVec, sub_mulVec, smul_mulVec, h2, twm_100, sub_self, mulVec_zero]
    rw [low, mulVec_single_one] at this
    exact congrFun this p
  have e1 : s = ∑ p, ∑ q, s p q • single p q (1 : ℚ) := (matrix_eq_sum_single s).trans (by simp)
  have e : s + s = ∑ p, ∑ q, s p q • (single p q (1 : ℚ) + single q p 1) := by
    have e2 := congrArg transpose e1
    simp only [transpose_sum, transpose_smul, transpose_single, s1] at e2
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← e1, ← e2]
  have eA : A = c • exists_derivation_over_algebraic_extension W + (-2⁻¹ : ℚ) • (J (Fin (g + r)) ℚ * (s + s)) := by
    rw [← hs, mul_add, ← mul_assoc, theta_pair_condition, neg_mul, one_mul]; module
  rw [eA, e, Finset.mul_sum]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨tez_100, 1, fun j => by rw [twm_100, one_smul]⟩, W, analytic_tensor_entry, rfl⟩))
    (Submodule.smul_mem _ _ (sum_mem fun p _ => ?_))
  rw [Finset.mul_sum]
  refine sum_mem fun q _ => ?_
  rw [mul_smul_comm]
  by_cases z : s p q = 0
  · rw [z, zero_smul]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨?_, 0, fun j => ?_⟩,
    J (Fin (g + r)) ℤ * (single p q 1 + single q p 1), fun a b => ?_, ?_⟩)
  · unfold PlaceSpecialization
    rw [transpose_mul, J_transpose, transpose_add, transpose_single, transpose_single, add_comm (single q p _), mul_assoc,
      neg_mul, theta_pair_condition, ← mul_assoc, theta_pair_condition]
    simp
  · have a : q ≠ .inl (Fin.natAdd g j) := fun e => z (e ▸ s2 p j)
    have b : p ≠ .inl (Fin.natAdd g j) := fun e => z ((congrFun (congrFun s1 p) q).symm.trans (e ▸ s2 q j))
    have z0 : (single p q (1 : ℚ) + single q p 1) *ᵥ low ℚ g j = 0 := by
      rw [low, mulVec_single_one]
      funext x
      simp [single_apply, a, b]
    rw [← mulVec_mulVec, zero_smul, z0, mulVec_zero]
  · have k : ∀ p q, |(J (Fin (g + r)) ℤ * single p q (1 : ℤ) : upper_half_plane_relation (g + r) ℤ) a b| ≤ 1 := fun p q => by
      by_cases e : b = q
      · rw [e, mul_single_apply_same, mul_one]
        rcases a with a | a <;> rcases p with p | p <;> simp [J, one_apply] <;> split_ifs <;> simp
      · simp [e]
    rw [mul_add, Matrix.add_apply]
    linarith [abs_add_le ((J (Fin (g + r)) ℤ * single p q (1 : ℤ) : upper_half_plane_relation (g + r) ℤ) a b)
      ((J (Fin (g + r)) ℤ * single q p (1 : ℤ) : upper_half_plane_relation (g + r) ℤ) a b), k p q, k q p]
  · rw [show exists_derivation_over_algebraic_extension (J (Fin (g + r)) ℤ * (single p q 1 + single q p 1)) = exists_derivation_over_algebraic_extension (J (Fin (g + r)) ℤ) *
      exists_derivation_over_algebraic_extension (single p q 1 + single q p 1) from Matrix.map_mul (f := Int.castRingHom ℚ), automorphy_factor_ne_zero_of_iso]
    congr 1
    ext x y
    simp [exists_derivation_over_algebraic_extension, single_apply, apply_ite (Int.cast : ℤ → ℚ)]
open is_admissible_matrix.galois_equivariant_correspondence_growth.G in
theorem exists_quadratic_lie_separator (l : ComplexMatrixIdentities) (g r : ℕ) : ∃ 𝔥 : Lie ((g + g) + (r + r)), PolynomialExpressionBound 𝔥 2 ∧ (∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound T T)) ∧
    ∀ S ∈ theta_coordinate_value_pow_four_transform g r, ∀ S' ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound S S') → S' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses ⊥ S := by
  obtain ⟨𝔭, p1, p2⟩ := (l.module_condition_1 g r).2.1
  let d : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun a => lie_comparison_of_root_relations fun _ => a, fun a b => ext_substitution fun s t => by simp only [substitution_map_add, block_diagonal_entry]; split_ifs <;> simp⟩,
      fun c a => ext_substitution fun s t => by simp only [substitution_map_smul, block_diagonal_entry]; split_ifs <;> simp⟩
  have mollify_support_and_fderiv : ∀ a b, d (a * b) = d a * d b := fun a b => ext_substitution fun s t => by
    change exists_subst_hom_preserving_constant s t (lie_comparison_of_root_relations fun _ => a * b) = exists_subst_hom_preserving_constant s t ((lie_comparison_of_root_relations fun _ => a) * lie_comparison_of_root_relations fun _ => b)
    rw [subst_block_mul, block_diagonal_entry, block_diagonal_entry]; split_ifs <;> simp
  have gb : ∀ {S S' : WittCoordinateLift (g + r)}, S ∈ theta_coordinate_value_pow_four_transform g r → S' ∈ theta_coordinate_value_pow_four_transform g r →
      polynomial_sum_bound S S' ∈ theta_coordinate_value_pow_four_transform _ _ ∧ transfer_invariant_valuation_predicate (polynomial_sum_bound S S') = lie_comparison_of_root_relations fun j => cond j (transfer_invariant_valuation_predicate S') (transfer_invariant_valuation_predicate S) := fun x y =>
    ⟨((l.analytic_continuity_1 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((l.analytic_continuity_1 _ r _ r).1 _ _).2.2 (((l.analytic_continuity_1 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  refine ⟨lie_of_predicate (fun A => ∃ a ∈ 𝔭, A = d a) ⟨0, zero_mem _, (map_zero d).symm⟩
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (map_add d a b).symm⟩)
    (by rintro c _ ⟨a, h, rfl⟩; exact ⟨_, 𝔭.smul_mem c h, (map_smul d c a).symm⟩)
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨a * b - b * a, 𝔭.lie_mem h k, by rw [map_sub, mollify_support_and_fderiv, mollify_support_and_fderiv]⟩),
    ⟨1, laurent_series_compatible_one, ?_⟩, fun T hT => ⟨(gb hT hT).1, ?_, mem_complexification_iff.2 fun f => ?_⟩, fun S hS S' hS' h => ⟨hS', mem_complexification_iff.2 fun f => ?_⟩⟩
  · rintro _ ⟨a, h, rfl⟩
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap d _)).2 ?_ (finite_bounded_integer_matrix_fiber ((p1 a).1 h)))
    rintro _ ⟨h1, B, h2, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    refine ⟨⟨_, (p1 _).2 h1, rfl⟩, lie_comparison_of_root_relations fun _ => B, fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (G.double_block_equiv g r).surjective x
      obtain ⟨y, rfl⟩ := (G.double_block_equiv g r).surjective y
      have k : ∀ s t x y, |lie_comparison_of_root_relations (fun _ => B) (embed_doubled_index s x) (embed_doubled_index t y)| ≤ (2 : ℕ) := fun s t x y => by
        rw [show lie_comparison_of_root_relations (fun _ => B) (embed_doubled_index s x) (embed_doubled_index t y) = _ from congrFun (congrFun (block_diagonal_entry s t fun _ => B) x) y]
        split_ifs
        exacts [h2 x y, by simp]
      rcases x with x | x <;> rcases y with y | y
      exacts [k false false x y, k false true x y, k true false x y, k true true x y]
    · rw [_root_.inv_one, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound ((g + g) + (r + r))).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
        one_mul, mul_one]
      exact map_mem_differential_space _ Int.cast_zero _
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, hc⟩ := G.theta_elimination_iff.1 ((p1 a).1 h)
    exact (G.theta_elimination_iff (g := g + g) (r := r + r)).2 ⟨c, analytic_parametrization_of_family (A := fun _ => a) fun _ => hc⟩
  · rw [(gb hT hT).2, map_mem_differential_space _ (map_zero f)]
    exact ⟨_, mem_complexification_iff.1 (p2 T hT).1.2.2 f, rfl⟩
  · obtain ⟨a, -, e⟩ := mem_complexification_iff.1 h.2.2 f
    rw [(gb hS hS').2, map_mem_differential_space _ (map_zero f)] at e
    have k : ∀ s, (cond s (transfer_invariant_valuation_predicate S') (transfer_invariant_valuation_predicate S)).map f = a := fun s =>
      ((block_diagonal_entry s s _).trans (if_pos rfl)).symm.trans ((congrArg (exists_subst_hom_preserving_constant s s) e).trans ((block_diagonal_entry s s fun _ => a).trans (if_pos rfl)))
    rw [Matrix.map_sub _ (map_sub f), show (transfer_invariant_valuation_predicate S').map f = a from k true, show (transfer_invariant_valuation_predicate S).map f = a from k false, sub_self]
    exact zero_mem _
theorem bounded_lift_arithmetic_action (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (g r : ℕ) : ∃ N : ℕ, N = 2 ∧ ∀ (𝔲 : Sub r) (γ : GermExpressionBound (g + r)) (X : ℝ), laurent_series_compatible γ →
    N ≤ X → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, bounded_lift_relation 𝔲 X T (arithmeticAction_1 γ.1 T) := by
  obtain ⟨𝔥, hN, a0, hh⟩ := exists_quadratic_lie_separator l g r
  refine ⟨2, rfl, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.analytic_continuity_1 g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [one_matrix_action] at d2
  obtain ⟨h_arg_9587, exists_alg_equiv_of_fixed_values⟩ := exists_rational_local_matrix_data (g := g + g) (r := r + r) local_section_compatible δ 𝔥
  obtain ⟨s1, -, mul_vec_eq_zero_of_det_ne_zero⟩ := transfer_lie_bounds local_section_compatible l d1 exists_alg_equiv_of_fixed_values
  refine ⟨h_arg_9587, 2, hX, d2 T hT T hT ▸ (mul_vec_eq_zero_of_det_ne_zero _ (a0 T hT).1).2.1 (a0 T hT), s1 2 hN, fun T₀ h₀ T'' h1 h => ?_⟩
  have i := admissible_inv l hγ
  have m := matrix_action_mem_of_maps_le local_section_compatible l i h1
  have e := inverse_action_action local_section_compatible l i h1
  rw [inv_inv] at e
  generalize arithmeticAction_1 γ⁻¹.1 T'' = S' at m e
  subst e
  have b := ((transfer_lie_bounds local_section_compatible l (admissible_inv l d1) (rational_and_local_matrix_data_symm δ exists_alg_equiv_of_fixed_values)).2.2 _ h.1).2.1 h
  rw [← d2 T₀ h₀.1 S' m, inverse_action_action local_section_compatible l d1 (((l.analytic_continuity_1 g r g r).1 _ _).1.2 ⟨h₀.1, m⟩)] at b
  refine ((transfer_lie_bounds local_section_compatible l hγ (witt_lift_action_compatible local_section_compatible l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨m, ?_⟩)
  rw [← sub_add_sub_cancel _ (transfer_invariant_valuation_predicate T₀)]
  exact add_mem (mem_complexification_mono bot_le (hh T₀ h₀.1 S' m b).2) (mem_complexification_mono le_sup_right h₀.2)
theorem exists_joint_coordinate_assignment (g r M : ℕ) : ∃ (m : ℕ) (I : ExtendedLieSubalgebraData g r M m), m = 4 * (Fintype.card (is_admissible_complex_matrix g r M) + 1) ∧
    ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : is_admissible_complex_matrix g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (is_admissible_complex_matrix g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩,
    by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem exists_ceiling_power_bound {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, a = ⌈A⌉₊ ∧ 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, rfl, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
end
