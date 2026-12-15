import P.PairedRepresentationBounds_M36061
import P.PolynomialMatrixCriterion_M49751
import P.PolynomialSpecializationConditionHolds_M60207
import P.TrdegOfIndependentCoordinatePolynomial_M56094
import P.GermValueMul_M10471
import P.SubstMul_M12340
import P.ProjCompSmulAdd_M93176
import P.SymmetricMatrixUnitExpansion_M62958
set_option autoImplicit false
noncomputable section
section
set_option linter.deprecated false
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem pointed_submodule_finiteness : PointedDifferentialAlgebra.bounded_integer_kernel_span_and_scaled_solution := by
  intro κ _ R₀ hR hκ
  classical
  obtain ⟨e, projection_relations_vanish, he⟩ := ((sequence_growth_condition_3.analytic_growth_bound_of_local_estimates κ).add (sequence_growth_condition_3.analytic_growth_bound_of_local_estimates (Option κ))).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 0) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨e, projection_relations_vanish, fun ι N A b h => ?_⟩
  have h0 : (analytic_growth_bound_of_local_estimates κ N : ℤ) + analytic_growth_bound_of_local_estimates (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := exists_local_modular_solution A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := exists_local_modular_solution (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [exists_bounded_integer_scaling, dotProduct, hx]) none
      simp [exists_bounded_integer_scaling, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring
end is_admissible_matrix.period_coordinate_list
end
section
set_option linter.deprecated false
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares Ext)
open is_admissible_matrix.period_coordinate_list (rational_matrix_size_bound rational_box_approximation_of_definable_1 matrix_equiv_prod_fun analytic_growth_bound_of_local_estimates exists_bounded_integer_scaling BlockNormalFormConditions SmoothHypersurfaces_1)
variable {g r : ℕ}
theorem growth_condition_iterate {c e : ℕ} {f : ℕ → ℕ} (h : sequence_growth_condition_3 e f) (k : c + 2 ≤ e) (n : ℕ) : sequence_growth_condition_3 (3 ^ n * e) fun N => (F c)^[n] (f N) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have := Nat.le_mul_of_pos_left e (show 0 < 3 ^ n by positivity)
    exact ((sequence_growth_condition_3.const (c + 2)).mul (ih.mul ih)).mono (by rw [pow_succ', mul_assoc]; omega)
theorem group_height_estimate : matrix_height_condition_6 := fun g R₀ hR hg => by
  have c1 : Fintype.card (power_series_order_ideal g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, sequence_growth_condition_3 ((3 ^ 9) ^ S.card * (g + g + 2)) f ∧ ∀ (X : ℕ) (ε : upper_half_plane_relation g ℚ), WeightedIrreducibilityBounds X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, WeightedIrreducibilityBounds (f X) α ∧ WeightedIrreducibilityBounds (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * exi_102 ℚ (fun _ : Fin 1 => j) = t • exi_102 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, sequence_growth_condition_3.analytic_at_matrix_of.mono (by simp), fun X ε a b c => ⟨1, one_mem _, ε, weighted_bounds_of_matrix_size (period_coordinate_list.rational_matrix_size_one.mono a.localized_indicator_weight_sub_eq) a.localized_indicator_weight_sub_eq, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by
        rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
        exact growth_condition_iterate hf (Nat.le_mul_of_pos_left _ (by positivity)) 9, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, abv_100, h7⟩ := ih X ε a b c
      obtain ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, ⟨t, com_109, connected_invariant_open_comparison⟩, card_orthogonal_set_le⟩ : ∃ β β' : upper_half_plane_relation g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ WeightedIrreducibilityBounds ((F (g + g))^[7] (f X)) β ∧ WeightedIrreducibilityBounds ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * exi_102 ℚ (fun _ : Fin 1 => i) = t • exi_102 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * exi_102 ℚ (fun _ : Fin 1 => j) = exi_102 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := exists_symplectic_inverse_pair (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((weighted_bounds_of_matrix_size (period_coordinate_list.rational_matrix_size_one.mono h3.localized_indicator_weight_sub_eq) h3.localized_indicator_weight_sub_eq).fg_adjoin_and_is_transcendence_basis (g + g) h3)
          refine ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 mul_106, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at connected_invariant_open_comparison
            rw [connected_invariant_open_comparison, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact card_orthogonal_set_le j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := exists_symplectic_inverse_pair h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, ⟨1, .inr rfl, by rw [connected_invariant_open_comparison, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; card_orthogonal_set_le j t (fun e => hi (e ▸ hj)) ht⟩
      have h_loc_16044 : ∀ A : upper_half_plane_relation g ℚ, WeightedIrreducibilityBounds (f X) A → WeightedIrreducibilityBounds ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have differential_generating_system_seven : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose shifted_commutator_sandwich_eq_zero
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have differential_generating_system_2 : ∀ M : upper_half_plane_relation g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, mul_106, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [shifted_commutator_sandwich_eq_zero, mul_assoc, mul_106, mul_one])) h1, β * η * β',
        (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.mul c1 (h_loc_16044 _ h2)).up _, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.mul c1 (h_loc_16044 _ h3)).mul c1 (scaled_product_le_scaled_sq.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, differential_generating_system_2]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, shifted_commutator_sandwich_eq_zero, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, differential_generating_system_seven]
        simp only [mul_assoc]
      · simp only [mul_assoc, differential_generating_system_2, abv_100]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, com_109, connected_invariant_open_comparison⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, card_orthogonal_set_le j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← card_orthogonal_set_le j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 mul_106, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  rw [Finset.card_univ] at hf
  obtain ⟨c, nat_matrix_to_real, hc⟩ := ((sequence_growth_condition_3.const (g + g + 2)).mul (hf.mul hf)).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 0) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  replace hc : ∀ N, F (g + g) (f N) ≤ (N + 2) ^ c := hc
  refine ⟨c, nat_matrix_to_real, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, abv_100, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((mul_selection_matrix _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [exi_102, Matrix.one_apply, h] using this
    · have := congrFun₂ ((mul_selection_matrix _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [exi_102, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (exi_102 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((weighted_bounds_of_matrix_size ((rational_relation_size_bound _).mono h2.localized_indicator_weight_sub_eq) h2.localized_indicator_weight_sub_eq).trdeg_of_independent_coordinate_polynomials.mul c1 h2).mono (hc X), ?_⟩
  · rw [transpose_reindex_mul_symplectic, transpose_transpose, mul_assoc, transpose_mul_eq_one_of_injective (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (diagonal_mul_reindex (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, abv_100, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x
end is_admissible_matrix.PointedDifferentialAlgebra
end
section
set_option linter.deprecated false
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares Ext)
open is_admissible_matrix.period_coordinate_list (rational_matrix_size_bound rational_box_approximation_of_definable_1 matrix_equiv_prod_fun analytic_growth_bound_of_local_estimates exists_bounded_integer_scaling BlockNormalFormConditions SmoothHypersurfaces_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem inverse_data_of_derivation (fr : finite_place_chordal_distance_properties.Frame) (pow_100 : paired_rep_number_field_matrix_condition) (g R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg : g ≤ R₀) : ∃ f, sequence_growth_condition_3 (PolynomialMatrix_4.E 4 R₀) f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, polynomial_ideal_point_set_condition D α →
    ∃ γ : GermExpressionBound g, has_normalized_inverse_data (f D) (exists_derivation_over_algebraic_extension γ.1 * α) := by
  obtain ⟨c₀, exi_122, c0, red⟩ := pow_100 g R₀ hR hg
  obtain ⟨c, evr_100, hc, determinant_product_equations_of_pos⟩ := polynomial_matrix_criterion_2 g c₀ c0 _ (hR.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hg) exi_122
  rw [PolynomialMatrix_4.exp_iterate_add] at evr_100
  replace evr_100 := Nat.ceil_le.2 evr_100
  refine ⟨_, ((sequence_growth_condition_3.const (Fintype.card (power_series_order_ideal g))).mul (((sequence_growth_condition_3.const (Fintype.card (power_series_order_ideal g))).mul ((sequence_growth_condition_3.const 1).mul
    (sequence_growth_condition_3.analytic_at_matrix_of.mul (sequence_growth_condition_3.const ⌈c⁻¹⌉₊)))).mul (.const 1))).mono (PolynomialMatrix_4.con_101 (k := 3) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : WittCoordinateLift g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : WittCoordinateLift g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : WittCoordinateLift g) ∈ exi_130 g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := ideal_point_mul_left_right hD γ.1 1
  rw [extension_map_one, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize exists_derivation_over_algebraic_extension γ.1 * α = A at *
  obtain ⟨padic_field_derivation, W, hW⟩ := ideal_point_mul_left_right s2 (J _ ℤ) (J _ ℤ)
  rw [map_symplectic_form_rat_1] at hW
  have tm : ∀ A B : upper_half_plane_relation g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have spe_100 : finite_type_of_open_fiber_point (upper_half_plane_action A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [finite_type_of_open_fiber_point, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show complex_of_rooted_direction_system (I • 1 : WittCoordinateLift g) = J _ ℝ by simp [complex_of_rooted_direction_system, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact galois_equivariant_correspondence_growth.G.matrix_base_change_one), symplectic_block_bound s1,
      ← show toR (J _ ℚ) = J _ ℝ from galois_equivariant_correspondence_growth.G.base_change_symplectic_form g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, tez_100, twm_100, -⟩, -⟩ := determinant_product_equations_of_pos _ hγ
  have analytic_tensor_entry := fun x => ((fr.coefficient_norm_4 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [spe_100] at twm_100 analytic_tensor_entry
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have analytic_bound_of_sum := normalized_inverse_of_scaled_bound (D := 1) one_pos (by simpa using matrix_condition_pow_zero (g := g))
  refine (analytic_bound_of_sum.mul fun x y => ?_).mul analytic_bound_of_sum
  have D1 : (0 : ℝ) < D := by exact_mod_cast padic_field_derivation
  have finite_prime_condition_of_max_valuation_diff : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have evr_100 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have integral_polynomial_hypothesis_of_aux_conditions : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [finite_prime_condition_of_max_valuation_diff, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (analytic_tensor_entry x)
    rw [integral_polynomial_hypothesis_of_aux_conditions] at this ⊢
    exact_mod_cast this
  have blm_100 := fun x => (le_mul_of_one_le_right hc.le (evr_100 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (twm_100 x x)) (sq_nonneg _)))
  have def_100 : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (twm_100 x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (tez_100 (.inr i))).2 (blm_100 (.inr i))
    · exact (le_mul_inv_iff₀ (tez_100 (.inr i))).1 (blm_100 (.inl i))
  have par_102 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← finite_prime_condition_of_max_valuation_diff] at par_102
  have auxiliary_height_bound : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left par_102 (sq_nonneg c)]) D1.le).2
  have polynomial_matrix_data_1 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 auxiliary_height_bound).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast polynomial_matrix_data_1
theorem field_bound_of_power_basis (pow_100 : paired_rep_number_field_matrix_condition) : Ext → number_field_matrix_bound_15 := by
  rintro ⟨fr, -, -, ⟨m1, dot_product_singleton_words, -⟩, -⟩ g r R₀ hR hg hr
  obtain ⟨f, hf, H⟩ := inverse_data_of_derivation fr pow_100 g R₀ hR hg
  have exi_122 := le_refl (PolynomialMatrix_4.E 4 R₀)
  obtain ⟨e, projection_relations_vanish, he⟩ := (sequence_growth_condition_3.analytic_at_matrix_of.mul ((hf.add (.const 1)).add (((sequence_growth_condition_3.const (Fintype.card (power_series_order_ideal g))).mul
    ((sequence_growth_condition_3.const (Fintype.card (power_series_order_ideal g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * (1 * 1) * 1)))))).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 4) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨e, projection_relations_vanish, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((dot_product_singleton_words g r).1 ℚ).1 α).1 hα
  obtain ⟨padic_field_derivation, X, x1, deformed_anticommutator⟩ := ideal_point_iff_exists_matrix_bound.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (ideal_point_iff_exists_matrix_bound.2 ⟨padic_field_derivation, X, x1, ((block_matrix_bound_iff x1).1 deformed_anticommutator).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : is_admissible_matrix.is_projective_tensor_power g r ℤ, has_normalized_inverse_data 1 (b'.map Int.cast + exists_derivation_over_algebraic_extension γ₀.1 * b) :=
    ⟨of fun i j => -round ((exists_derivation_over_algebraic_extension γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (dot_product_singleton_words g r).2.2.2 γ₀ b' _ ((hc.add ((period_coordinate_list.transpose_bilinear_operation (m1 := m1) (v := b'.map Int.cast)
    (v' := exists_derivation_over_algebraic_extension γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, frame_residual, y⟩ := ideal_point_iff_exists_matrix_bound.1 (ideal_point_mul_left_right hD γ.1 1)
  rw [extension_map_one, mul_one] at y
  rw [h3, (((dot_product_singleton_words g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := (block_matrix_bound_iff frame_residual).1 y
  have analytic_bound_of_sum := has_normalized_inverse_data.mul (A := _ᵀ) (fun i j => h2 j i) (normalized_inverse_of_scaled_bound (D := 1) one_pos (by simpa using matrix_condition_pow_zero (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine smod_iff_pow_dvd_sub.2 ⟨D, padic_field_derivation, d1, (block_matrix_bound_iff d1).2 ⟨(matrix_size_bound_of_normalized_inverse mixed_anticommutator_eq_scaled_delta h1).mono (le _ (by omega)), (matrix_size_bound_of_normalized_inverse y2 h2).mono (le _ (by omega)),
    (matrix_size_bound_of_normalized_inverse h_le_4472 fun i j => (abs_neg _).trans_le (analytic_bound_of_sum.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (matrix_size_bound_of_normalized_inverse distinguished_value_2 fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact abs_half_shift_le (h4 i j) (analytic_bound_of_sum.mul h2 i j)
theorem field_bound_of_analytic_extension : Ext → analytic_continuation_condition_4 → number_field_matrix_bound_15 → number_field_matrix_descent := by
  rintro ⟨fr, -, -, ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, -, linear_independence_eq, -⟩, -⟩ card_budget_le exists_bounded_lattice_generators_1 g r R₀ hR hg hr
  obtain ⟨c, exi_122, exists_bounded_lattice_generators_1⟩ := exists_bounded_lattice_generators_1 (g + g) (r + r) _ (hR.E 1) (PolynomialMatrix_4.con_101 (k := 0) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))) (PolynomialMatrix_4.con_101 (k := 0) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  rw [PolynomialMatrix_4.exp_iterate_add] at exi_122
  have k := sequence_growth_condition_3.const (Fintype.card (power_series_order_ideal ((g + g) + (r + r))))
  have p := (sequence_growth_condition_3.analytic_at_matrix_of.add (.const 2)).pow c
  obtain ⟨e, projection_relations_vanish, he⟩ := (k.mul ((k.mul (p.mul .analytic_at_matrix_of)).mul (k.mul ((k.mul ((sequence_growth_condition_3.const 1).mul p)).mul (.const 1))))).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 6) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨e, projection_relations_vanish, fun α α' D 𝔲 Y T T' h h' ⟨padic_field_derivation, Z, int_109⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, power_growth_estimate_of_le_pow, ⟨δ, hδ, polynomial_bound_by_sixth_power⟩, eight_mul_sq_le_add_three_cube⟩ => ?_⟩
  have hμ := projector_formulas_comp h h'
  have h_loc_10896 := period_coordinate_list.is_unit_det_of_group_condition hμ
  have theta_coefficient_1 : ∀ {A : upper_half_plane_relation (g + r) ℚ}, map_matrix_projector_formulas A → is_admissible_matrix.toC A * (is_admissible_matrix.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (period_coordinate_list.is_unit_det_of_group_condition h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, upper_half_plane_action (sum_root_multiplicity_eq_degree α α') (polynomial_sum_bound T T') = polynomial_sum_bound (upper_half_plane_action α T) (upper_half_plane_action α' T') :=
    fun T a T' a' => by
      obtain ⟨evr_100, blm_100, -⟩ := (number_field_polynomial_data_2 g r T a).2.2.2 α h
      obtain ⟨def_100, par_102, -⟩ := (number_field_polynomial_data_2 g r T' a').2.2.2 α' h'
      have c1 := ((card_budget_le g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((card_budget_le g r g r).1 _ _).1.2 ⟨evr_100, def_100⟩
      obtain ⟨auxiliary_height_bound, polynomial_matrix_data_1, -⟩ := (number_field_polynomial_data_2 _ _ _ c1).2.2.2 _ hμ
      refine eq_of_transfer_invariant number_field_polynomial_data_2 auxiliary_height_bound c2 ?_
      rw [polynomial_matrix_data_1, ((card_budget_le g r g r).1 _ _).2.2 c1, ((card_budget_le g r g r).1 _ _).2.2 c2, blm_100, par_102,
        show is_admissible_matrix.toC (sum_root_multiplicity_eq_degree α α') = sum_root_multiplicity_eq_degree (is_admissible_matrix.toC α) (is_admissible_matrix.toC α') from map_matrix_pair (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := sum_root_multiplicity_eq_degree (is_admissible_matrix.toC α)⁻¹ (is_admissible_matrix.toC α')⁻¹) (by rw [block_product_mul, theta_coefficient_1 h, theta_coefficient_1 h', matrix_pair_one_one]), block_product_mul, block_product_mul]
  obtain ⟨hT, hT'⟩ := ((card_budget_le g r g r).1 _ _).1.1 power_growth_estimate_of_le_pow.1
  obtain ⟨h_arg_4013, exists_alg_equiv_of_fixed_values⟩ := period_coordinate_list.exists_local_matrix_data_1 h_loc_10896 𝔮
  have exi_145 : polynomial_ideal_point_set_condition D (sum_root_multiplicity_eq_degree α α') := ⟨padic_field_derivation, sum_root_multiplicity_eq_degree Z Z', (map_matrix_pair (Int.castRingHom ℚ) _ _).trans (by
    erw [int_109, hZ']; rw [block_matrix_entry, block_matrix_entry, up_smul, up_smul, smul_add])⟩
  have hν := projector_formulas_mul hμ ((dot_product_singleton_words _ _).2.2.1 _ (galois_equivariant_correspondence_growth.G.admissible_inv hδ)).1
  obtain ⟨γ, hγ, cont_diff_at_smul_fderiv_apply⟩ := exists_bounded_lattice_generators_1 _ D hν (by simpa only [extension_map_one, one_mul] using ideal_point_mul_left_right exi_145 1 δ⁻¹.1)
  obtain ⟨E, inverse_matrix_relations, -, ib⟩ := smod_iff_pow_dvd_sub.1 (cont_diff_at_smul_fderiv_apply.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨h_arg_4013, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((linear_independence_eq _ _ _ hμ).2.2.2 _ _ exists_alg_equiv_of_fixed_values).2.2 _ power_growth_estimate_of_le_pow.1).2.1 power_growth_estimate_of_le_pow,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← period_coordinate_list.conjugation_inverse_cancel h_loc_10896 A] at hA ⊢
    show period_coordinate_list.lie_expression_transform (sum_root_multiplicity_eq_degree α α') ((sum_root_multiplicity_eq_degree α α')⁻¹ * A * sum_root_multiplicity_eq_degree α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (polynomial_bound_by_sixth_power ((exists_alg_equiv_of_fixed_values _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show sum_root_multiplicity_eq_degree α α' * A * (sum_root_multiplicity_eq_degree α α')⁻¹ ∈ Submodule.span ℚ _
    have decode_assignment : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inverse_matrix_relations.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero decode_assignment decode_assignment)).1 (Submodule.subset_span ⟨h_arg_4013.smul_mem _ ((exists_alg_equiv_of_fixed_values A).1 a1), ?_⟩)
    obtain ⟨B', evr_100, blm_100⟩ := ((ib.mul (period_coordinate_list.rational_matrix_size_bound.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((matrix_condition_pow_zero.mul ib.trdeg_of_independent_coordinate_polynomials).mul matrix_condition_pow_zero).exi_106).mono (he (D + N))
    refine ⟨B', evr_100, blm_100.trans ?_⟩
    have h_loc_20604 := period_coordinate_list.is_unit_det_of_group_condition ((dot_product_singleton_words _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← symplectic_block_bound (projector_formulas_mul ((dot_product_singleton_words _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, period_coordinate_list.inverse_matrix_mul_self, period_coordinate_list.inverse_matrix_mul_self, inv_inv,
      ← period_coordinate_list.inverse_matrix_mul_self δ]
    show _ = _ * ((E * E : ℚ) • (sum_root_multiplicity_eq_degree α α' * A * (sum_root_multiplicity_eq_degree α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ h_loc_20604]
  · rw [← (((linear_independence_eq _ _ _ h).2.2.2 _ _ ((linear_independence_eq _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨evr_100, -, blm_100⟩ := (number_field_polynomial_data_2 g r T₁ h1).2.2.2 _ (linear_independence_eq _ _ _ h').1
    have def_100 := blm_100 _ h'
    rw [mul_nonsing_inv _ (period_coordinate_list.is_unit_det_of_group_condition h'), ((fr.hL2 _).2.2.1 _).1] at def_100
    rw [def_100, ← (((linear_independence_eq _ _ _ h').2.2.2 _ _ ((linear_independence_eq _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, eight_mul_sq_le_add_three_cube T₀ h0 _ evr_100 ?_, rfl⟩
    have par_102 := (((linear_independence_eq _ _ _ (linear_independence_eq _ _ _ hμ).1).2.2.2 _ _ (period_coordinate_list.rational_and_local_matrix_data_symm h_loc_10896 exists_alg_equiv_of_fixed_values)).2.2 _ ad.1).2.1 ad
    rwa [def_100, ← act _ h0.1 _ evr_100, ← ((number_field_polynomial_data_2 _ _ _ (((card_budget_le g r g r).1 _ _).1.2 ⟨h0.1, evr_100⟩)).2.2.2 _ hμ).2.2 _ (linear_independence_eq _ _ _ hμ).1,
      nonsing_inv_mul _ h_loc_10896, ((fr.hL2 _).2.2.1 _).1] at par_102
end is_admissible_matrix.PointedDifferentialAlgebra
end
section
set_option linter.deprecated false
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares Ext)
open is_admissible_matrix.period_coordinate_list (rational_matrix_size_bound rational_box_approximation_of_definable_1 matrix_equiv_prod_fun analytic_growth_bound_of_local_estimates exists_bounded_integer_scaling BlockNormalFormConditions SmoothHypersurfaces_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem cardinality_product_estimate {𝔰 : Lie g} (h : ∀ A, A ∈ 𝔰 ↔ PlaceSpecialization A) :
    BlockNormalFormConditions 𝔰.toSubmodule (Fintype.card (power_series_order_ideal g) * (1 * 1) + Fintype.card (power_series_order_ideal g) * (1 * 1)) := by
  refine ⟨{l | ∃ x y : power_series_order_ideal g, l = entryLinearMap ℚ ℚ x y ∘ₗ (LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ))}, ?_, fun A => (h A).trans ⟨?_, fun k =>
      Matrix.ext fun x y => k _ ⟨x, y, rfl⟩⟩⟩
  · rintro _ ⟨x, y, rfl⟩
    exact period_coordinate_list.bounded_matrix_iff.2 fun i j => period_coordinate_list.bounded_matrix_iff.1 (((period_coordinate_list.rational_size_single_one i j).trdeg_of_independent_coordinate_polynomials.mul matrix_condition_pow_zero).add (matrix_condition_pow_zero.mul (period_coordinate_list.rational_size_single_one i j))) x y
  · rintro k _ ⟨x, y, rfl⟩
    exact congrFun (congrFun k x) y
theorem exists_reduced_period_function (fr : finite_place_chordal_distance_properties.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) (R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (exi_122 : c₀⁻¹ ≤ PolynomialMatrix_4.E 1 R₀) : ∃ f, sequence_growth_condition_3 (PolynomialMatrix_4.E 10 R₀) f ∧ ∀ τ : WittCoordinateLift g, Med_100 c₀ τ →
    ∀ D P, witt_matrix_condition (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', evr_100, hc', determinant_product_equations_of_pos⟩ := polynomial_matrix_criterion_2 g c₀ c0 _ (hR.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hg) exi_122
  rw [PolynomialMatrix_4.exp_iterate_add] at evr_100
  have hc := lt_min hc' one_pos
  obtain ⟨C, blm_100, det_102⟩ := polynomial_specialization_condition_holds_6 (power_series_order_ideal g × Fin r) _ (pow_pos hc 2) _ (hR.E 4) (PolynomialMatrix_4.con_101 (k := 3) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))) (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 3) hR
    ((PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (PolynomialMatrix_4.inv_min_le evr_100 (hR.E 3).inv_one_le_of_contains_special_linear) (by positivity)).abs_le_iterate_inv_pow PolynomialMatrix_4.Le.exists_exponential_counting_parameters))
  rw [PolynomialMatrix_4.exp_iterate_add] at blm_100
  replace blm_100 := Nat.ceil_le.2 blm_100
  refine ⟨_, ((sequence_growth_condition_3.const ⌈C⌉₊).mul ((sequence_growth_condition_3.analytic_at_matrix_of.mul (sequence_growth_condition_3.analytic_at_matrix_of.mul (.const (Fintype.card (power_series_order_ideal g × Fin r))))).add (.const 1))).mono (PolynomialMatrix_4.con_101 (k := 9) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.root_relations _ (Fin r) _ _ _ hc ((fr.root_relations _ (Fin r) _ _ _ hc' (determinant_product_equations_of_pos τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (finite_type_of_open_fiber_point τ) (1 : Matrix (Fin r) (Fin r) ℝ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ) from kronecker_one _] at w
  have u : IsUnit (norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ)).det := isUnit_det_of_right_inverse (B := norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ)⁻¹) (by
    rw [← subst_mul_3, mul_nonsing_inv _ (by rw [((fr.coefficient_norm_4 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), subst_one_eq_map])
  have tm : ∀ A B : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ, real_matrix_of_int (A * B) = real_matrix_of_int A * real_matrix_of_int B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg real_matrix_of_int h.2.1
  have h3 := congrArg real_matrix_of_int h.2.2.1
  have h4 : norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ) * MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P) = MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P) * norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ) := h.2.2.2
  rw [show MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P) = real_matrix_of_int P by ext; simp [MatrixSubmoduleGeometry.exists_positive_trace_ratio, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le, real_matrix_of_int]] at h4
  rw [tm, show real_matrix_of_int ((D : ℤ) • P) = (D : ℝ) • real_matrix_of_int P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show real_matrix_of_int (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℝ) from (subst_map _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show real_matrix_of_int Pᵀ = (real_matrix_of_int P)ᵀ from rfl] at h3
  have h5 : (real_matrix_of_int P)ᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ) * real_matrix_of_int P := by
    rw [finite_type_of_open_fiber_point, matrix_transform_neg, subst_mul_3, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have padic_field_derivation : (0 : ℝ) < D := by exact_mod_cast h.1
  have abv_100 := trace_eq_nat_le_finrank (e := (D : ℝ)⁻¹ • real_matrix_of_int P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ padic_field_derivation.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ padic_field_derivation] at abv_100
  have := det_102 _ _ (D * (D * Fintype.card (power_series_order_ideal g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left abv_100 padic_field_derivation.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
theorem matrix_bound_of_power_basis (pow_100 : paired_rep_number_field_matrix_condition) : Ext → number_field_matrix_condition_39 := by
  rintro ⟨fr, -⟩ g r R₀ hR hg hr
  obtain ⟨c₀, exi_122, c0, red⟩ := pow_100 g R₀ hR hg
  obtain ⟨f, hf, H⟩ := exists_reduced_period_function fr g r c0 R₀ hR hg hr exi_122
  have evr_100 := le_refl (PolynomialMatrix_4.E 10 R₀)
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, exists_affine_fourth_power_repr, -⟩ := fr.exponential_coordinates g
  obtain ⟨f', hf', H'⟩ : ∃ f', sequence_growth_condition_3 (PolynomialMatrix_4.E 10 R₀) f' ∧ ∀ U N, BlockNormalFormConditions U N → finite_index_span_condition (U ⊓ 𝔰.toSubmodule) (f' N) :=
    ⟨_, ((sequence_growth_condition_3.analytic_growth_bound_of_local_estimates (power_series_order_ideal g × power_series_order_ideal g)).comp (sequence_growth_condition_3.analytic_at_matrix_of.add (.const (Fintype.card (power_series_order_ideal g) * (1 * 1) + Fintype.card (power_series_order_ideal g) * (1 * 1))))).mono
      (PolynomialMatrix_4.con_101 (k := 9) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))), fun _ _ hU => period_coordinate_list.finite_index_span_of_local_estimate (hU.log_quadratic_bound (cardinality_product_estimate s1))⟩
  have k := sequence_growth_condition_3.const (Fintype.card (power_series_order_ideal g))
  obtain ⟨e, projection_relations_vanish, he⟩ := ((hf'.comp ((k.mul ((sequence_growth_condition_3.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((sequence_growth_condition_3.analytic_growth_bound_of_local_estimates (power_series_order_ideal g × Fin r)).comp (hf.add (sequence_growth_condition_3.analytic_at_matrix_of.mul (.const 1))))).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 10) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨e, projection_relations_vanish, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := witt_matrix_of_period_cone fr.hL2 hτ h γ
  have finite_type_countable_fibre_relations : ∀ A B : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le (A * B) = MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le A * MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have analytic_action_of_algebraic_data : ∀ A : upper_half_plane_relation g ℤ, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le (norm_sq_mul_pow_le_sum_of_squares (Fin r) A) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension A) := fun A => subst_map A (Int.castRingHom ℚ)
  have ist_101 : norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension γ⁻¹.1) * norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension γ.1) = 1 := by
    rw [← subst_mul_3, ← period_coordinate_list.inverse_matrix_mul_self, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), subst_one_eq_map]
  have ite_101 : ∀ w, ThetaLevelHypotheses D (norm_sq_mul_pow_le_sum_of_squares (Fin r) γ.1 * P * norm_sq_mul_pow_le_sum_of_squares (Fin r) γ⁻¹.1) (exists_derivation_over_algebraic_extension γ.1 * w) ↔ ThetaLevelHypotheses D P w := fun w => by
    rw [ThetaLevelHypotheses, ThetaLevelHypotheses, ← mul_vec_flatten_1, mulVec_mulVec, finite_type_countable_fibre_relations, finite_type_countable_fibre_relations, analytic_action_of_algebraic_data, analytic_action_of_algebraic_data, mul_assoc, ist_101, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension γ⁻¹.1)), ist_101, one_mulVec] using this
  generalize norm_sq_mul_pow_le_sum_of_squares (Fin r) γ.1 * P * norm_sq_mul_pow_le_sum_of_squares (Fin r) γ⁻¹.1 = P' at h' ite_101
  have ib : rational_matrix_size_bound (f D) (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_affine_fourth_power_repr (Set.range fun p : Fin r × Fin r => (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  let ψ : is_admissible_matrix.is_projective_tensor_power g r ℚ →ₗ[ℚ] (power_series_order_ideal g × Fin r → ℚ) := toLin' (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P' - (D : ℚ) • 1) ∘ₗ (matrix_equiv_prod_fun ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ ThetaLevelHypotheses D P' w := fun w => by
    show (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P' - (D : ℚ) • 1) *ᵥ valuation_nat_eq_one_of_comap_eq w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ThetaLevelHypotheses]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    period_coordinate_list.finite_index_span_condition_mono (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : power_series_order_ideal g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (map_zeta_ratio_inv_action A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    period_coordinate_list.finite_index_span_condition_mono (period_coordinate_list.finite_index_span_of_local_estimate ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (ite_101 w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(determinant_product_equations_of_fintype _).2 ((commutes_with_blocks _ (MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P'))).1 h'.2.2.2), (s2 _).2 ((fr.coefficient_norm_4 g).1 _ hγ.1).2.1⟩
  · rw [ThetaLevelHypotheses, ← mul_vec_flatten_1, mulVec_mulVec, ← (commutes_with_blocks _ _).2 ((map_zeta_ratio_inv_action a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact period_coordinate_list.bounded_matrix_iff.2 fun i j => period_coordinate_list.bounded_matrix_iff.1 (((period_coordinate_list.rational_size_single_one i j).mul (ib.sub' (·, p.1) (·, p.2))).fg_adjoin_and_is_transcendence_basis
      ((ib.sub' (·, p.1) (·, p.2)).mul (period_coordinate_list.rational_size_single_one i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine period_coordinate_list.bounded_matrix_iff.2 fun i j => (period_coordinate_list.bounded_matrix_iff.1 (ib.fg_adjoin_and_is_transcendence_basis (period_coordinate_list.rational_matrix_size_one.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P' - (D : ℚ) • 1) *ᵥ valuation_nat_eq_one_of_comap_eq (single i j 1)) p
    rw [show valuation_nat_eq_one_of_comap_eq (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [valuation_nat_eq_one_of_comap_eq, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff
end is_admissible_matrix.PointedDifferentialAlgebra
end
section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]
theorem submodule_bound_of_coefficient_norm (l1 : coefficientNorm_1) : bounded_witt_subspace_presentation := fun g r R₀ hR hg hr => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (power_series_order_ideal g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, by rw [← hn]; exact (PolynomialMatrix_4.con_101 (k := 0) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))), fun τ hτ B Y hB blo_104 => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, evr_100, blm_100, def_100⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : is_admissible_matrix.is_projective_tensor_power g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := def_100.setFinite.fintype
  have norm_lt_one_of_trace_bounds : Fintype.card b ≤ n := def_100.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun l : b => (evr_100 l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (power_series_order_ideal g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = valuation_nat_eq_one_of_comap_eq (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq, hC, ← determinant_product_equations_of_fintype, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = valuation_nat_eq_one_of_comap_eq w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, blm_100]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg valuation_nat_eq_one_of_comap_eq h)
  have curve_point_vanishing_of_fiber_hypotheses : ∀ y ∈ extend_matrix_subspace ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = valuation_nat_eq_one_of_comap_eq y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => curve_point_vanishing_of_fiber_hypotheses _ (blo_104 _ (evr_100 l.2).1)
  have e : (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := definite_matrix_restriction (E := norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) (j := norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← kronecker_identity_mul_vec_apply]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 def_100
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((kronecker_identity_mul_vec_apply (complex_of_rooted_direction_system τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq, mul_apply, hC, ← determinant_product_equations_of_fintype, exists_positive_trace_ratio, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (abs_mul_entry_le (abs_mul_entry_le (A := Cᵀ) (B := norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (map_zeta_ratio_inv_action _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (map_zeta_ratio_inv_action _ _ _))
  generalize (Cᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ) * C).det = d at d0 shifted_commutator_sandwich_eq_zero dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at shifted_commutator_sandwich_eq_zero
  have padic_field_derivation := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨padic_field_derivation, by rw [← Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, Matrix.smul_mul], mul_106, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le norm_lt_one_of_trace_bounds).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) norm_lt_one_of_trace_bounds)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * MatrixSubmoduleGeometry.exists_positive_trace_ratio _ = MatrixSubmoduleGeometry.exists_positive_trace_ratio _ * _
    rwa [show MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [ThetaLevelHypotheses, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [shifted_commutator_sandwich_eq_zero]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ valuation_nat_eq_one_of_comap_eq w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ valuation_nat_eq_one_of_comap_eq w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 padic_field_derivation.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (evr_100 l.2).1
end is_admissible_matrix.PointedDifferentialAlgebra
end
section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix SiegelGeometry
theorem integer_field_condition : symmetric_matrix_trace_reduction := fun r R₀ hR hr => by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ (IteratedIdealBounds r ℚ) = n := ⟨_, rfl⟩
  have exi_122 : n ≤ PolynomialMatrix_4.E 1 R₀ := by
    rw [← hn, Module.finrank_matrix, Module.finrank_self]; exact (PolynomialMatrix_4.con_101 (k := 0) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  obtain ⟨e, evr_100, he⟩ := period_coordinate_list.pointed_submodule_finiteness (Fin n × Fin n) _ (hR.E 2) (PolynomialMatrix_4.con_101 (k := 1) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  rw [PolynomialMatrix_4.exp_iterate_add] at evr_100
  refine ⟨2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2), (PolynomialMatrix_4.con_101 (k := 3) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))), fun L Y hL hY => ?_⟩
  obtain ⟨f, h1, h2⟩ := hn ▸ complex_span_of_rational_vectors.exists_spanning_family_of_finrank {A ∈ L | ∃ B : IteratedIdealBounds r ℤ, (∀ i j, |B i j| ≤ Y) ∧ B.map (Int.cast : ℤ → ℚ) = A}
    ⟨L.zero_mem, 0, by simp, by simp⟩
  choose h3 β h4 h5 using h1
  have abv_100 : ∀ l, (β l).IsSymm := fun l => Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((h5 l ▸ hL _ (h3 l) :
    ((β l).map (Int.cast : ℤ → ℚ)).IsSymm).apply i j)
  have h7 : ∀ m k, (β m * β k).trace = ∑ p : Fin r × Fin r, β m p.1 p.2 * β k p.1 p.2 := fun m k => by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, (abv_100 k).apply]
  have combine_algebra_blocks : ∀ {a b x y : ℤ}, |a| ≤ x → |b| ≤ y → |a * b| ≤ x * y := fun ha hb =>
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have frame_residual : (0 : ℤ) ≤ Y := Int.natCast_nonneg Y
  obtain ⟨q, z, q0, bracket_quadratic_form_le, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (he ((Fin r × Fin r) × Fin n) (r * r * (Y * Y) * Y + Y)
    (fun a p => (β p.2 * β a.2).trace * β p.1 a.1.1 a.1.2) (fun a => β a.2 a.1.1 a.1.2) fun a =>
      ⟨(h4 _ _ _).trans (by push_cast; exact le_add_of_nonneg_left (by positivity)), fun p => by
        refine (combine_algebra_blocks (x := r * r * (Y * Y)) ?_ (h4 _ _ _)).trans (by push_cast; linarith)
        rw [h7]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          combine_algebra_blocks (h4 _ _ _) (h4 _ _ _)).trans_eq (by simp))⟩).2 (by
      obtain ⟨Z, int_109⟩ := exists_gram_generalized_inverse (of fun (a : Fin r × Fin r) l => (β l a.1 a.2 : ℝ))
      refine ⟨fun p => Z p.1 p.2, fun a => Eq.trans ?_ (congrFun₂ int_109 a.1 a.2)⟩
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h7, Matrix.mul_apply, transpose_apply, of_apply, Int.cast_mul, Int.cast_sum]
      ring)
  have exi_122 : ∀ a : ℕ, a ≤ (Y + 2) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  have evr_100 : (r * r * (Y * Y) * Y + Y + 2) ^ e ≤ (Y + 2) ^ ((r * r + 3 + 3) * e) := by
    rw [pow_mul, pow_add _ (r * r + 3)]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (exi_122 _))) e
    generalize r * r = R
    nlinarith [Nat.zero_le (R * Y * Y), Nat.zero_le (R * Y), Nat.zero_le (Y * Y * Y), Nat.zero_le (Y * Y)]
  have blm_100 : (2 + 2 * (n * n)) * ((r * r * (Y * Y) * Y + Y + 2) ^ e * (Y + 2) ^ 2) ≤
      (Y + 2) ^ (2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2)) := by
    rw [pow_add _ (2 + 2 * (n * n)), pow_add _ ((r * r + 3 + 3) * e)]
    exact Nat.mul_le_mul (exi_122 _) (Nat.mul_le_mul_right _ evr_100)
  have map_zeta_ratio_inv_action : ∀ p, |z p| ≤ ((r * r * (Y * Y) * Y + Y + 2) ^ e : ℕ) := fun p => by exact_mod_cast map_zeta_ratio_inv_action p
  generalize (r * r * (Y * Y) * Y + Y + 2) ^ e = W at bracket_quadratic_form_le map_zeta_ratio_inv_action blm_100
  have def_100 : q ≤ W * (Y + 2) ^ 2 := bracket_quadratic_form_le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨2 * q, fun i j => (q : ℤ) • (single i j 1 + single j i 1) - ∑ p : Fin n × Fin n, (2 * z p * β p.1 i j) • β p.2,
    by omega, (Nat.mul_le_mul (Nat.le_add_right _ _) def_100).trans blm_100, fun i j => ⟨?_, ?_, fun a b => ?_, fun S hS => ?_⟩,
    fun K _ _ s hs => ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_smul, transpose_add, transpose_single, transpose_sum, (abv_100 _).eq,
      add_comm (single j i (1 : ℤ))]
  · simp only [add_comm (single j i (1 : ℤ)), fun l => (abv_100 l).apply i j]
  · refine le_trans ?_ (by exact_mod_cast blm_100 : ((2 + 2 * (n * n)) * (W * (Y + 2) ^ 2) : ℤ) ≤ _)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, mul_comm (2 : ℤ) (W * _)]
    refine (abs_sub _ _).trans (add_le_add (combine_algebra_blocks (by rw [Nat.abs_cast]; exact_mod_cast def_100) ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        combine_algebra_blocks (combine_algebra_blocks (combine_algebra_blocks abs_two.le (map_zeta_ratio_inv_action p)) ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two)))
          ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two))).trans_eq (by simp; ring))))
    rw [Matrix.add_apply, single_apply, single_apply]
    split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h2 (hY hS))
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, symmetric_matrix_unit_expansion β q z i j _ (hL _ (h3 k)), ← h5]
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have := congrArg (fun x : ℤ => 2 * (x : ℚ)) (determinant_product_equations_of_fintype ((i, j), k))
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum] at this
    rw [mul_assoc, Matrix.map_apply, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((β p.2).map (Int.cast : ℤ → ℚ) * (β k).map (Int.cast : ℤ → ℚ)).trace = ((β p.2 * β k).trace : ℤ) by
      simp [trace, Matrix.mul_apply]]
    ring
  · rw [show ((2 * q : ℕ) : K) • s - _ = ∑ p : Fin n × Fin n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) •
        (f p.1).map (Rat.cast : ℚ → K) from Matrix.ext fun i j => by
      rw [Matrix.sub_apply, of_apply, symmetric_matrix_unit_expansion β q z i j s hs]
      simp [Matrix.sum_apply, ← h5]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 _, rfl⟩)
end is_admissible_matrix.PointedDifferentialAlgebra
end
