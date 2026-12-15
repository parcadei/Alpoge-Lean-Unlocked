import P.IterateGrowthBounds_M33989
import P.TendstoOfFlatValuationTransfer_M25015
import P.TensorCoordinateEquiv_M27806
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ArithmeticFunctionFamilies.W
open MvPolynomial IntermediateField Set Module UniformPoints_1.W
open UniformBounds_1 (PairedRepresentationBounds ThetaAdditionLaw ht dot_one_pos_of_nonneg log_height_monomials_le_1 exists_valuation_eq_height one_le_height)
open ValuedFieldExtensions_6 (Over)
open Fintype (card)
open scoped Classical
theorem scale_separation_estimates_1 {a R W B : ℕ → ℕ} (ha : ∀ s, a s ≤ E (100 ^ 1) s) (hR : ∀ s, R s ≤ E (100 ^ 1) s) (hW : ∀ s, W s ≤ E (100 ^ 1) s) (hB : ∀ s, B s ≤ E (100 ^ 5) s) (s : ℕ) :
    ∃ c₁ s₁ s₂ s₃ s₄, (s + 2 + a s) * (a s + 1) = c₁ ∧ s * c₁ + s = s₁ ∧ s + 2 + a s + R s₁ = s₂ ∧ s * (c₁ * (W s₂ + 1)) + s = s₃ ∧ W s₂ + s₃ + R s₃ + 1 = s₄ ∧ B s₄ ≤ E (100 ^ 6) s := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have evr_100 : has_normalized_inverse_data 7 100 s (a s) := has_normalized_inverse_data.mono (ha s)
  have n1 : has_normalized_inverse_data 7 102 s (s + 2 + a s) := .add (.resolution_step_of_smooth .measure_singleton_eq_zero) evr_100.mono
  have c1 : has_normalized_inverse_data 7 103 s ((s + 2 + a s) * (a s + 1)) := .mul n1 (.resolution_step_of_smooth evr_100.mono)
  generalize (s + 2 + a s) * (a s + 1) = c₁ at c1 ⊢
  have s1 : has_normalized_inverse_data 7 105 s (s * c₁ + s) := .add (.mul .measure_singleton_eq_zero c1) .measure_singleton_eq_zero
  have r1 : has_normalized_inverse_data 7 205 s (R (s * c₁ + s)) := has_normalized_inverse_data.mono (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (hR _) s1)
  have s2 : has_normalized_inverse_data 7 206 s (s + 2 + a s + R (s * c₁ + s)) := .add n1.mono r1
  generalize s + 2 + a s + R (s * c₁ + s) = s₂ at s2 ⊢
  have w : has_normalized_inverse_data 7 306 s (W s₂) := has_normalized_inverse_data.mono (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (hW _) s2)
  have mul_vec_eq_zero_of_det_ne_zero : has_normalized_inverse_data 7 310 s (s * (c₁ * (W s₂ + 1)) + s) := .add (.mul .measure_singleton_eq_zero (.mul c1.mono (.resolution_step_of_smooth w))) .measure_singleton_eq_zero
  generalize s * (c₁ * (W s₂ + 1)) + s = s₃ at mul_vec_eq_zero_of_det_ne_zero ⊢
  have add_le_mul_add_div : has_normalized_inverse_data 7 410 s (R s₃) := has_normalized_inverse_data.mono (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (hR _) mul_vec_eq_zero_of_det_ne_zero)
  have determinant_product_equations_of_pos : has_normalized_inverse_data 7 413 s (W s₂ + s₃ + R s₃ + 1) := .resolution_step_of_smooth (.add (.add w.mono mul_vec_eq_zero_of_det_ne_zero.mono) add_le_mul_add_div.mono)
  exact has_normalized_inverse_data.mono (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (hB _) determinant_product_equations_of_pos)
section
variable {k K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem exists_witness_of_auxiliary_minor {s s' l c : ℕ} {z : ι → K} {x : κ → K} {u : K} (h : tuple_valuation_approximation_condition D s l z u) (d : auxiliary_matrix_minor k z c x) (c0 : 0 < c) (e : s * c ≤ s') : ∃ u', tuple_valuation_approximation_condition D s' (l * c) x u' := by
  obtain ⟨analytic_at_of_local_condition, u0, is_unit_det_of_mem_group, v⟩ := h
  obtain ⟨φ, base_change_morphism, hφ⟩ := d
  refine ⟨φ * u ^ c, Nat.mul_pos analytic_at_of_local_condition c0, mul_ne_zero base_change_morphism (pow_ne_zero _ u0), ValuedSpecialization_1.g_of_lefschetz_and_symmetric_operators is_unit_det_of_mem_group φ c fun O o => ?_, fun j eventually_eq_of_equal_invariants => ?_⟩
  · rw [inv_pow, mul_inv_le_iff₀ (pow_pos (dot_one_pos_of_nonneg z O) c), mul_comm, le_mul_inv_iff₀ (dot_one_pos_of_nonneg x O)]
    exact hφ O o
  · rw [mul_assoc]
    refine (v _ (Nat.mul_pos c0 eventually_eq_of_equal_invariants)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ e
theorem adjoin_bound_of_polynomial_relation {n s : ℕ} {z : Fin (n + 1) → K} (exists_bezout_on_zero_locus : n ≤ s) (tb : IsTranscendenceBasis k (z ∘ Fin.succ)) (top : adjoin k (range z) = ⊤) {P : MvPolynomial (Fin (n + 1)) k} (P0 : P ≠ 0)
    (Ps : P.totalDegree ≤ s) (compatible_residue_maps : aeval z P = 0) : UniformPoints_1.W.bounded_transcendence_basis_and_generators k s (z ∘ Fin.succ) (z 0) ∅ := by
  have t : adjoin k (insert (z 0) (range (z ∘ Fin.succ))) = ⊤ := (congrArg (adjoin k) (Fin.range_fin_succ z).symm).trans top
  obtain ⟨f, φ, base_change_morphism, h⟩ := hyp tb.1 t P0 Ps compatible_residue_maps
  refine ⟨exists_bezout_on_zero_locus, tb, t, f, Nat.zero_le _, Finset.notMem_empty _, fun τ m => ⟨φ, base_change_morphism, fun O o => ?_⟩⟩
  obtain rfl : τ = z 0 := (Finset.mem_insert.1 m).resolve_right (Finset.notMem_empty _)
  obtain ⟨a, b⟩ := h O _ fun q e => ValuedSpecialization_1.valuation_aeval_le_height_pow o (z ∘ Fin.succ) e
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := exists_valuation_eq_height ![z 0] O
  · rwa [← e, map_one, mul_one]
  · rwa [← e, Matrix.cons_val_fin_one]
theorem smooth_exterior_expression (uniform_points_principle : iterate_growth_valuation_restriction_condition) [CharZero k] {n B : ℕ} (z : Fin (n + 1) → K) (Ξ : Finset K) (h : ∀ ξ ∈ Ξ, auxiliary_matrix_minor k (z ∘ Fin.succ) B ![ξ]) : ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → K),
    card ι = n + 2 + Ξ.card ∧ 1 ∈ range ξ ∧ range z ⊆ range ξ ∧ (Ξ : Set K) ⊆ range ξ ∧ auxiliary_matrix_minor k z (card ι * (B + 1)) ξ := by
  refine ⟨Option (Fin (n + 1)) ⊕ Ξ, inferInstance, Sum.elim (·.elim 1 z) Subtype.val, by simp, ⟨.inl none, rfl⟩, range_subset_iff.2 fun i => ⟨.inl (some i), rfl⟩,
    fun a m => ⟨.inr ⟨a, m⟩, rfl⟩, ((uniform_points_principle k K _ _ z _ (B + 1) 0).2.2.1 fun i => ?_).1⟩
  have o : ∀ a ∈ insert 1 (range z), auxiliary_matrix_minor k z (B + 1) ![a] := fun a m =>
    ((uniform_points_principle k K _ _ z ![a] 1 (B + 1)).2.1 ((uniform_points_principle k K _ _ z ![a] 0 0).1 (range_subset_iff.2 fun i => by rwa [Matrix.cons_val_fin_one]))).1 (Nat.le_add_left 1 B)
  rcases i with (_ | i) | ⟨a, m⟩
  · exact o _ (.inl rfl)
  · exact o _ (.inr ⟨i, rfl⟩)
  · exact ((uniform_points_principle k K _ _ z ![a] (1 * B) (B + 1)).2.1 (((uniform_points_principle k K _ _ z (z ∘ Fin.succ) 1 B).2.1 ((uniform_points_principle k K _ _ z _ 0 0).1
      ((range_comp_subset_range _ z).trans (subset_insert _ _)))).2.2 _ _ (h a m))).1 (by omega)
end
theorem valuation_condition_of_bounded_hypersurface (uniform_points_principle : UniformPoints_1.W.iterate_growth_valuation_restriction_condition) (analytic_estimate_of_homogeneous_cone : UniformPoints_1.W.valued_field_extension_condition) (intermediate_valuation_of_ideal_extension : UniformPoints_1.W.bounded_correspondence_of_valuation_approximation) (uniform_finite_bound_of_valuation : UniformPoints_1.W.valuation_over_condition) (core : UniformPoints_1.W.bounded_hypersurface_condition_2) : UniformPoints_1.W.valuation_extension_condition_13 := by
  obtain ⟨a, bounded_aeval_int, ha⟩ := analytic_estimate_of_homogeneous_cone
  obtain ⟨R, h_loc_15100, hR⟩ := intermediate_valuation_of_ideal_extension
  obtain ⟨W, auxiliary_coefficient_bound, hW⟩ := uniform_finite_bound_of_valuation
  obtain ⟨B, add_le_of_power_bounds, hB⟩ := core
  refine ⟨_, fun _ => le_rfl, ?_⟩
  rintro s K _ _ - n exists_bezout_on_zero_locus z D l u n0 exists_valuation_comparison_family top ⟨P, P0, Ps, compatible_residue_maps⟩ v integral_field_realization_norm_of_coords
  obtain ⟨c₁, s₁, s₂, s₃, s₄, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, fin⟩ := scale_separation_estimates_1 bounded_aeval_int h_loc_15100 auxiliary_coefficient_bound add_le_of_power_bounds s
  obtain ⟨Ξ, h_loc_16337, h_arg_7705, commuting_span_involution_bound⟩ := ha s n ℂ K _ _ _ (adjoin_bound_of_polynomial_relation exists_bezout_on_zero_locus exists_valuation_comparison_family.tb top P0 Ps compatible_residue_maps)
  obtain ⟨ι, _, ξ, h_loc_7631, def_101, h_arg_1220, h_arg_2294, d1⟩ := smooth_exterior_expression uniform_points_principle z Ξ h_arg_7705
  have c0 : 0 < c₁ := e1 ▸ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have cn : card (Fin n) ≤ s := (Fintype.card_fin n).trans_le exists_bezout_on_zero_locus
  replace d1 : auxiliary_matrix_minor ℂ z c₁ ξ := ((uniform_points_principle ℂ K _ _ z ξ _ c₁).2.1 d1).1 (e1 ▸ Nat.mul_le_mul_right _ (by omega))
  have sum_vanishes_iff_on_uniqueness_sets : ∀ {T : Set K}, range z ⊆ T → adjoin ℂ T = ⊤ := fun h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ h))
  obtain ⟨u₁, v₁⟩ := exists_witness_of_auxiliary_minor v d1 c0 (Nat.le.intro e2)
  obtain ⟨M, valuation_polynomial_data_1, x, h_loc_21930, d2, tm⟩ := hW s₂ ℂ K exists_valuation_comparison_family.fg _ _ D exists_valuation_comparison_family ι ξ (sum_vanishes_iff_on_uniqueness_sets h_arg_1220) (by omega) def_101
    (ValuedSpecialization_1.rel (hR s₁ ℂ K exists_valuation_comparison_family.fg _ _ D exists_valuation_comparison_family ι ξ (sum_vanishes_iff_on_uniqueness_sets h_arg_1220) (by omega) _ _ v₁) (by omega) subset_rfl le_rfl) fun O o => by
      obtain ⟨A, β, h, p, q, r⟩ := commuting_span_involution_bound O o
      rw [Finset.coe_empty] at r
      exact ⟨A, β, h, p.trans h_arg_2294, q, r⟩
  have d3 : auxiliary_matrix_minor ℂ z (c₁ * (W s₂ + 1)) x := ((uniform_points_principle ℂ K _ _ z ξ c₁ _).2.1 d1).2.2 _ x (((uniform_points_principle ℂ K _ _ ξ x _ _).2.1 d2).1 (Nat.le_succ _))
  have curve_point_vanishing_of_fiber_hypotheses : 0 < c₁ * (W s₂ + 1) := Nat.mul_pos c0 (Nat.succ_pos _)
  generalize c₁ * (W s₂ + 1) = c₃ at d3 curve_point_vanishing_of_fiber_hypotheses finite_prime_condition_of_max_valuation_diff
  obtain ⟨u₃, v₃⟩ := exists_witness_of_auxiliary_minor v d3 curve_point_vanishing_of_fiber_hypotheses (Nat.le.intro finite_prime_condition_of_max_valuation_diff)
  obtain ⟨u₄, h_loc_2331⟩ := exists_witness_of_auxiliary_minor (s' := s₄) v d3 curve_point_vanishing_of_fiber_hypotheses (by omega)
  refine (Nat.le_mul_of_pos_right l curve_point_vanishing_of_fiber_hypotheses).trans (le_trans (hB s₄ ℂ K exists_valuation_comparison_family.fg _ _ D exists_valuation_comparison_family inferInstance tensor_coordinate_equiv ⟨⟨0, n0⟩⟩ M (by omega) x _ u₄ (h_loc_21930 def_101) (sum_vanishes_iff_on_uniqueness_sets (h_arg_1220.trans h_loc_21930)) tm
    (ValuedSpecialization_1.rel (hR s₃ ℂ K exists_valuation_comparison_family.fg _ _ D exists_valuation_comparison_family _ x (sum_vanishes_iff_on_uniqueness_sets (h_arg_1220.trans h_loc_21930)) (by omega) _ _ v₃) (by omega) subset_rfl le_rfl) h_loc_2331 fun m m0 => ?_) fin)
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := integral_field_realization_norm_of_coords trivial m m0
  exact ⟨g, symmetric_shear_conjugation, fun O o => (hg O o).mono ((pow_le_pow_left' (log_height_monomials_le_1 (h_arg_1220.trans h_loc_21930)) _).trans (pow_le_pow_right' (one_le_height x O) (by omega)))⟩
end UniformPoints_1.ArithmeticFunctionFamilies.W
