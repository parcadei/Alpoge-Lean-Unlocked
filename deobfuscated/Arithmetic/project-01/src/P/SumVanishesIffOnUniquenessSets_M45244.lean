import P.WeightedIrreducibilityBounds_M10298
import P.ExistsResidueSpecialization_M05556
set_option autoImplicit false
open Set Module Matrix
open Fintype (card)
namespace CanonicalHeights_1.P.NumberFieldLattice_1

theorem sum_vanishes_iff_on_uniqueness_sets {Z J : Type} [Fintype J] (f : J → Z → Q) (A B : Set Z) (hA : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ A, g a = 0) → g = 0)
    (hB : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ B, g a = 0) → g = 0) (p : J → Q) : (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0 := by
  have m : (fun z => ∑ j, p j * f j z) ∈ Submodule.span Q (range f) := (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun z => by simp⟩
  exact ⟨fun h z _ => congrFun (hA _ m h) z, fun h z _ => congrFun (hB _ m h) z⟩

theorem local_automorphic_matrix_construction (hk : siegel_uniformization_of_galois_compatibility) {ι : Type} [Fintype ι] {k : LevelFieldConditions} {u v : ι → Q} (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : LocalAutomorphismCompatibility k u) (wed_100 : LocalAutomorphismCompatibility k v) {c : Q} (c0 : c ≠ 0) {a b r : ℕ}
    (j : Fin r → (Fin a → ι) × (Fin b → ι)) : LocalAutomorphismCompatibility k (fun l => c * exists_ring_model_of_product_independence (compare_compatible_matrix_images a u) (compare_compatible_matrix_images b v) (j l)) ∧ ht (fun l => c * exists_ring_model_of_product_independence (compare_compatible_matrix_images a u) (compare_compatible_matrix_images b v) (j l)) ≤ a * ht u + b * ht v := by
  constructor
  · obtain ⟨y, ist_101, d, d0, rfl⟩ := hu
    obtain ⟨y', ite_101, d', h_loc_19278, rfl⟩ := wed_100
    refine ⟨fun l => exists_ring_model_of_product_independence (compare_compatible_matrix_images a y) (compare_compatible_matrix_images b y') (j l), fun l => mul_mem (prod_mem fun s _ => ist_101 _) (prod_mem fun s _ => ite_101 _), c * d ^ a * d' ^ b,
      mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ d0)) (pow_ne_zero _ h_loc_19278), funext fun l => ?_⟩
    simp only [exists_ring_model_of_product_independence, compare_compatible_matrix_images, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have nz : ∀ (e : ℕ) (w : ι → Q), w ≠ 0 → compare_compatible_matrix_images e w ≠ 0 := fun e w h h0 => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) (congrFun h0 fun _ => i)
    have h1 := (hk _ ι (fun l => c * exists_ring_model_of_product_independence (compare_compatible_matrix_images a u) (compare_compatible_matrix_images b v) (j l)) u).2.1 (fun l => exists_ring_model_of_product_independence (compare_compatible_matrix_images a u) (compare_compatible_matrix_images b v) (j l)) ⟨c, c0, rfl⟩
    have h2 := (hk _ _ (exists_ring_model_of_product_independence (compare_compatible_matrix_images a u) (compare_compatible_matrix_images b v)) fun l => exists_ring_model_of_product_independence (compare_compatible_matrix_images a u) (compare_compatible_matrix_images b v) (j l)).2.2.2.2.2.1 fun l => Or.inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩
    rw [(hk _ _ (compare_compatible_matrix_images a u) (compare_compatible_matrix_images b v)).2.2.2.1 (nz _ _ u0) (nz _ _ v0), (hk _ ι u u).2.2.2.2.1, (hk _ ι v v).2.2.2.2.1] at h2
    exact h1.trans_le h2

theorem den (group_bound_of_absolute_bound : dot_product_vanishing_on_add_subgroup_closure) (exists_ratio_generators : prime_distribution_condition_2) {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {L : AdicLiftingConditions ι} (valuation_det_le_of_span : HomogeneousAdditionLaw x L) {S : Set T}
    (dense : ∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (AddSubgroup.closure S)) (e : ℕ) : ∃ W ⊆ BoundedLatticePairs S ((2 * e + 1) ^ card ι), W.Finite ∧ ∀ g ∈ Mie_100 e x, (∀ a ∈ W, g a = 0) → g = 0 := by
  have d : ∀ g ∈ Mie_100 e x, (∀ a ∈ BoundedLatticePairs S ((2 * e + 1) ^ card ι), g a = 0) → g = 0 := fun g hg h => by
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 hg
    have e1 : ∀ a, p ⬝ᵥ compare_compatible_matrix_images e (x a) = (∑ w, p w • fun z => ∏ s, x z (w s)) a := fun a => by simp [dotProduct, compare_compatible_matrix_images]
    have e2 : ∀ a, (fun J => p J.1) ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images e (x a)) (compare_compatible_matrix_images 0 (x a)) = p ⬝ᵥ compare_compatible_matrix_images e (x a) := fun a => by simp [dotProduct, Fintype.sum_prod_type, exists_ring_model_of_product_independence, compare_compatible_matrix_images]
    have := group_bound_of_absolute_bound ι ι T x x L L e 0 (fun J => p J.1) S valuation_det_le_of_span valuation_det_le_of_span fun a ha => by
      rw [e2, e1]
      exact h a (by simpa using ha)
    exact funext fun b => (e1 b).symm.trans (dense b e p fun a ha => (e2 a).symm.trans (this a ha))
  obtain ⟨r, j, z, _, -, m, d0, -, s⟩ := exists_ratio_generators T _ _ _ univ (sum_vanishes_iff_on_uniqueness_sets _ _ univ d fun g _ h => funext fun a => h a trivial)
  refine ⟨range z, range_subset_iff.2 fun i => (m i).1, finite_range z, fun g hg h => funext fun w => ?_⟩
  obtain ⟨c, hc⟩ := s g hg
  have : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero d0 (funext fun i => by
    have := (hc (z i) (Or.inr trivial)).symm.trans (h _ ⟨i, rfl⟩)
    simpa [mulVec, dotProduct, mul_comm] using this)
  simpa [this] using hc w (Or.inr trivial)
end CanonicalHeights_1.P.NumberFieldLattice_1
open CanonicalHeights_1 CanonicalHeights_1.P.NumberFieldLattice_1

theorem CanonicalHeights_1.P.common_zero_arithmetic_estimate (canonical_height_bound : uniform_height_difference_bound) (hk : siegel_uniformization_of_galois_compatibility) (ql : quadratic_scaling_and_torsion_invariance) (mod : uniform_valuative_condition) (height_estimate_of_valuation_family : height_bound_by_coordinate_with_error) (group_bound_of_absolute_bound : dot_product_vanishing_on_add_subgroup_closure) (vanishing_of_monomial_relations : irreducibility_polynomial_measure_condition) (weighted_sum_eq_matrix_trace : prime_decomposition_condition_2) (exists_ratio_generators : prime_distribution_condition_2) (exists_nontrivial_integral_dependence : prime_ramification_condition) (eventually_common_zero_condition : irreducibility_number_field_prime_condition) (sum_normalized_prime_contributions : prime_splitting_condition) : CanonicalHeights_1.one_le_pow_mul_of_weighted_irreducibility_1 := by
  intro ι T D _ _ _ k R β x ξ τ M Z S t U ⟨t0, dedekind_valuation_condition_1, hS, hU⟩ int_109 dense
  obtain ⟨L, G, eq, zero_dependent_over_transport, -⟩ := mod ι T D k R β x ξ τ M
  have h_loc_17374 := ql T _ (height_estimate_of_valuation_family ι T D k R β x ξ τ M L G eq).1.2
  obtain ⟨c₀, arithmetic_analytic_parametrization_base_change, ex⟩ := eq.exact
  have valuation_det_le_of_span : HomogeneousAdditionLaw x (c₀ • L) := M.ext _ ex
  have generated_algebra_1 : ∀ i, GeneratedFunctionAlgebra k ((c₀ • L) i) := fun i j => mul_mem arithmetic_analytic_parametrization_base_change (eq.generated_algebra_1 i j)
  generalize c₀ • L = L' at valuation_det_le_of_span generated_algebra_1
  have finite_projection_reduction : frame_kernel_comparison x (exists_ring_maps_with_nilpotent_images 2 R) := weighted_sum_eq_matrix_trace ι T D k R β x ξ τ M
  have c1 := canonical_height_bound.2.1 2 R
  have curve_point_vanishing_of_fiber_hypotheses := (canonical_height_bound.2.2.1 2 R _ le_rfl).trans (canonical_height_bound.1 (2 + 1) 4 R R (by omega) le_rfl)
  generalize exists_ring_maps_with_nilpotent_images 2 R = C at finite_projection_reduction c1 curve_point_vanishing_of_fiber_hypotheses
  generalize exists_ring_maps_with_nilpotent_images 4 R = exists_small_kernel_vector_3 at curve_point_vanishing_of_fiber_hypotheses ⊢
  have integer_ring_criterion_of_saturation := (exists_admissible_scale_index (by omega)).trans curve_point_vanishing_of_fiber_hypotheses
  clear curve_point_vanishing_of_fiber_hypotheses
  have fd := M.fd
  have le := M.le
  have f1 : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have polynomial_identity_property_1 : 2 ≤ Z := by exact_mod_cast (show (2 : ℝ) ≤ Z by linarith)
  have hermitian_coordinate_derivation : finrank ℚ k ≤ Z := by exact_mod_cast (show (finrank ℚ k : ℝ) ≤ Z by linarith)
  by_contra h
  obtain ⟨ν, J, A, hA, blo_104, hN, hK⟩ := exists_exponential_counting_parameters R C Z (by omega) c1 polynomial_identity_property_1
  have nat_matrix_to_real : card ι ≤ R := by omega
  obtain ⟨matrix_comparison_of_valuative_condition, function_algebra_obstruction⟩ := exists_nontrivial_integral_dependence ι T x univ (C * 4 ^ ν) (A * 4 ^ ν) 1 J valuation_det_le_of_span.ne ⟨0, trivial⟩
  obtain ⟨i, hi, hr⟩ := function_algebra_obstruction one_pos ((Nat.pow_le_pow_right (Nat.succ_pos _) nat_matrix_to_real).trans_lt hN)
  obtain ⟨c, c0, hc⟩ := finite_projection_reduction ν ((i + 1) * A) (C * 4 ^ ν) le_rfl
  rw [show (i + 1) * A * 4 ^ ν + C * 4 ^ ν = C * 4 ^ ν + i * (A * 4 ^ ν) + A * 4 ^ ν by ring] at hc
  have s0 : 0 < 4 ^ ν := by positivity
  have combine_residue_coordinates_with_add_hom : (i + 1) * A ≤ 4 ^ ν := (Nat.mul_le_mul_right A (by omega)).trans blo_104
  generalize 4 ^ ν = s at blo_104 hN hK hr hc s0 combine_residue_coordinates_with_add_hom
  have h_le_4659 : C * s + i * (A * s) + A * s ≤ C * s + J * 1 * (A * s) := by
    have := Nat.mul_le_mul_right (A * s) (show i + 1 ≤ J * 1 from hi)
    rw [add_mul, one_mul] at this
    omega
  generalize C * s + i * (A * s) = k' at hr hc h_le_4659
  obtain ⟨K0, hK0⟩ : ∃ K0, 1 + K0 = k' + A * s := ⟨k' + A * s - 1, by have := Nat.mul_pos (show 0 < A by omega) s0; omega⟩
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := den group_bound_of_absolute_bound exists_ratio_generators valuation_det_le_of_span dense (1 + 65 * (k' + A * s))
  have n1 : (2 ^ ν * (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι) ^ 2 ≤ Z ^ exists_small_kernel_vector_3 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) nat_matrix_to_real)) 2).trans ((hK _ h_le_4659).trans (Nat.pow_le_pow_right (by omega) integer_ring_criterion_of_saturation))
  have n0 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  generalize (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι = DomainScaleBound at tez_100 n1
  generalize 2 ^ ν = n at hc n1 n0
  have power_growth_estimate_of_le_pow : ((n : ℝ) * DomainScaleBound) ^ 2 * t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast n1) t0).trans (not_le.1 h).le
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : AddSubgroup T, ∀ a, a ∈ Γ ↔ LocalAutomorphismCompatibility k (x a) :=
    ⟨{ carrier := {a | LocalAutomorphismCompatibility k (x a)}
       add_mem' := fun a b => ((vanishing_of_monomial_relations ι T x L' valuation_det_le_of_span).2 k generated_algebra_1 _ _ a b).1
       zero_mem' := zero_dependent_over_transport
       neg_mem' := fun a => by
         have := ((vanishing_of_monomial_relations ι T x L' valuation_det_le_of_span).2 k generated_algebra_1 _ _ zero_dependent_over_transport a).2
         rwa [zero_sub] at this }, fun _ => Iff.rfl⟩
  have good : ∀ a ∈ W, ∀ n' ≤ n, LocalAutomorphismCompatibility k (x (n' • a)) ∧ ht (x (n' • a)) ≤ 2 * Z := fun a ha n' hn => by
    have bracket_quadratic_form_le := h_loc_17374.2.2 S DomainScaleBound t t0 (fun b hb => (hS b hb).2) a (tez_100 ha)
    have definable_formula_exists_arrays := h_loc_17374.1 n' a
    rw [natCast_zsmul, Int.cast_natCast] at definable_formula_exists_arrays
    obtain ⟨l, -, hl, rfl⟩ := tez_100 ha
    refine ⟨(hΓ _).1 (Γ.nsmul_mem (Γ.list_sum_mem fun b hb => (hl b hb).elim (fun m => (hΓ _).2 (hS b m).1) fun m => neg_mem_iff.1 ((hΓ _).2 (hS _ m).1)) _), ?_⟩
    have eva_104 : (n' : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have definable_exists_finite_coefficient_data := (mul_le_mul_of_nonneg_left bracket_quadratic_form_le (sq_nonneg (n' : ℝ))).trans (mul_le_mul_of_nonneg_right eva_104 (by positivity))
    rw [← mul_assoc, ← mul_pow] at definable_exists_finite_coefficient_data
    linarith [hU (n' • l.sum)]
  have mollify_support_and_fderiv : BoundedArithmeticTheta x := prime_quotient_substitution_relations M.cont_diff_and_polynomial_of_linear_generators.minimal_relation_of_independent_eval
  obtain ⟨i0, ist_101, ne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < card ι by omega)
  have exists_theta_ne_zero : (fun z => x z i0) ≠ 0 := by simpa using monotone_scale_operator_estimate x M.cont_diff_and_polynomial_of_linear_generators.lin ne.symm 0
  have h_loc_14430 : ∀ d : Q, (fun z => x z ist_101 - d * x z i0) ∈ Mie_100 1 x := fun d => by
    have := (Mie_100 1 x).sub_mem (coordinate_mem_lie_word ist_101) ((Mie_100 1 x).smul_mem d (coordinate_mem_lie_word i0))
    exact this
  obtain ⟨φ, v, wed_100⟩ := exists_complex_absolute_value
  have exists_uniform_valuation_bound_of_is_algebraic := fun d : Q => exists_nonzero_theta_product mollify_support_and_fderiv (h_loc_14430 d) (coordinate_mem_lie_word i0) K0
  rw [hK0] at exists_uniform_valuation_bound_of_is_algebraic
  obtain ⟨p, -, ρ, family_projection_1, eventually_eq_chart_transition, chart_repr_eventually_eq_comp⟩ := scaled_ball_mean_le_integral {a ∈ W | x a i0 ≠ 0} (twm_100.subset fun a m => m.1) (fun a => φ (x a ist_101 / x a i0))
    (fun Y => ∃ g ∈ Mie_100 (k' + A * s) x, g ≠ 0 ∧ ∀ a ∈ Y, g a = 0) (fun Y Y' sub m => m.imp fun g q => ⟨q.1, q.2.1, fun a ha => q.2.2 a (sub ha)⟩)
    ⟨_, (exists_uniform_valuation_bound_of_is_algebraic 0).1, (exists_uniform_valuation_bound_of_is_algebraic 0).2 (monotone_scale_operator_estimate x M.cont_diff_and_polynomial_of_linear_generators.lin ne 0) exists_theta_ne_zero, fun a ha => ha.elim⟩
    (fun p _ => ⟨_, (exists_uniform_valuation_bound_of_is_algebraic (x p ist_101 / x p i0)).1, (exists_uniform_valuation_bound_of_is_algebraic _).2 (monotone_scale_operator_estimate x M.cont_diff_and_polynomial_of_linear_generators.lin ne _) exists_theta_ne_zero, fun a ha => mul_eq_zero_of_left (by
      rw [← φ.injective ha.2]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ ha.1.2).symm) _⟩) fun Y hY sub => by
    choose g g1 g2 lift_compatibility_of_intertwining using hY
    have q := mul_prod_mem_lie_word_functional mollify_support_and_fderiv (coordinate_mem_lie_word i0) Finset.univ g g1
    rw [show (Finset.univ : Finset (Option (Fin 8 × Fin 8))).card = 65 by simp] at q
    refine q.2 exists_theta_ne_zero g2 (analytic_tensor_entry _ q.1 fun a ha => ?_)
    by_cases h0 : x a i0 = 0
    · exact mul_eq_zero_of_left h0 _
    obtain ⟨o, ho⟩ := mem_iUnion.1 (sub ⟨ha, h0⟩)
    rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ o) (lift_compatibility_of_intertwining o a ho))
  replace eventually_eq_chart_transition := fun g m q => by_contra fun q' => eventually_eq_chart_transition ⟨g, m, q', q⟩
  replace chart_repr_eventually_eq_comp := fun g m q => by_contra fun q' => chart_repr_eventually_eq_comp ⟨g, m, q', q⟩
  obtain ⟨r, j, z, z', eval_append_rename_right, prime_ideal_matrix_lift, d1, d2, sp⟩ := exists_ratio_generators T _ _ _ _ (sum_vanishes_iff_on_uniqueness_sets (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) _ _ (fun g m => eventually_eq_chart_transition g (hc.le m)) fun g m => chart_repr_eventually_eq_comp g (hc.le m))
  obtain ⟨S', T', inj, hst⟩ := optional_place_transition mollify_support_and_fderiv (k := k') (m := A * s) (fun l z => c z * row x n ((i + 1) * A) (C * s) z (j l)) _ (h_loc_14430 (x p ist_101 / x p i0)) (coordinate_mem_lie_word i0) exists_theta_ne_zero (fun g m => sp g (hc.ge m))
    fun g m q => chart_repr_eventually_eq_comp g m fun a ha => q a (Or.inr ha)
  have ev : ∀ a, x a i0 ≠ 0 → v (((x a ist_101 - x p ist_101 / x p i0 * x a i0) / x a i0) ^ (A * s)) = ‖φ (x a ist_101 / x a i0) - φ (x p ist_101 / x p i0)‖ ^ (A * s) := fun a ha => by
    rw [map_pow, wed_100, sub_div, mul_div_cancel_right₀ _ ha, map_sub]
  have lo : ∀ q, (2 * ρ) ^ (A * s) ≤ v (((x (z q) ist_101 - x p ist_101 / x p i0 * x (z q) i0) / x (z q) i0) ^ (A * s)) := fun q => by
    rw [ev _ (prime_ideal_matrix_lift q).1.1.2]
    exact pow_le_pow_left₀ (by positivity) (prime_ideal_matrix_lift q).1.2 _
  have up : ∀ q, v (((x (z' q) ist_101 - x p ist_101 / x p i0 * x (z' q) i0) / x (z' q) i0) ^ (A * s)) ≤ ρ ^ (A * s) := fun q => by
    rw [ev _ (prime_ideal_matrix_lift q).2.1.2]
    exact pow_le_pow_left₀ (norm_nonneg _) (prime_ideal_matrix_lift q).2.2 _
  have E := eventually_common_zero_condition v r _ _ _ S' T' _ _ (((2 * ρ) ^ (A * s)) ^ finrank Q (Mie_100 k' x)) ((ρ ^ (A * s)) ^ finrank Q (Mie_100 k' x)) d1 d2 inj
    (fun q => v.pos_iff.1 (lt_of_lt_of_le (by positivity) (lo q))) (hst z fun q => ⟨Or.inl (prime_ideal_matrix_lift q).1, (prime_ideal_matrix_lift q).1.1.2⟩) (hst z' fun q => ⟨Or.inr (prime_ideal_matrix_lift q).2, (prime_ideal_matrix_lift q).2.1.2⟩)
    (by positivity) fun I hI => by
      have := prod_map_permuted_ratio I _ _ (by positivity) lo (fun q => v.nonneg _) up
      rwa [hI] at this
  have cont_diff_at_smul_fderiv_apply : ∀ y : Fin r → T, (∀ q, y q ∈ W) → (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)).det ≠ 0 →
      HasBoundedRelationComplexity v (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)) ≤ Z * (r * ((s + C * s) * (2 * Z)) + r * Real.log r) := fun y hy d => by
    have g1 := fun q => good _ (hy q) n le_rfl
    have g2 := fun q => good _ (hy q) 1 n0
    simp only [one_smul] at g2
    have lift_compatibility_of_intertwining := fun q => local_automorphic_matrix_construction hk (valuation_det_le_of_span.ne _) (valuation_det_le_of_span.ne _) (g1 q).1 (g2 q).1 (c0 (y q)) j
    refine ((sum_normalized_prime_contributions k r Z _ fd hermitian_coordinate_derivation d fun q => (lift_compatibility_of_intertwining q).1).2 φ v wed_100).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ (((s : ℝ) + C * s) * (2 * Z)) fun q _ => (lift_compatibility_of_intertwining q).2.trans ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have a1 : (((i + 1) * A : ℕ) : ℝ) ≤ s := by exact_mod_cast combine_residue_coordinates_with_add_hom
    rw [add_mul (s : ℝ), Nat.cast_mul C]
    exact add_le_add ((mul_le_mul_of_nonneg_left (g1 q).2 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
      (mul_le_mul_of_nonneg_left (g2 q).2 (by positivity))
  have r1 : r ≤ exi_111 (k' + A * s) x univ := by
    have a := exists_residue_specialization (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) (Subtype.val : {w ∈ {a ∈ W | x a i0 ≠ 0} | ‖φ (x w ist_101 / x w i0) - φ (x p ist_101 / x p i0)‖ ≤ ρ} → T)
    rw [hc] at a
    exact (eval_append_rename_right.trans_le a).trans (exists_residue_specialization (fun w (z : (univ : Set T)) => compare_compatible_matrix_images (k' + A * s) (x z) w) fun z : T => ⟨z, trivial⟩)
  have r2 : exi_111 k' x univ ≤ finrank Q (Mie_100 k' x) := by
    have a := exists_residue_specialization (fun w z => compare_compatible_matrix_images k' (x z) w) (Subtype.val : ↥(univ : Set T) → T)
    exact a
  have add_le_mul_add_div := (matrix_comparison_of_valuative_condition k').1
  refine fin family_projection_1 (add_le_mul_add_div.trans_le r2) (by omega) ((r1.trans ((matrix_comparison_of_valuative_condition _).2.2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) nat_matrix_to_real).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ h_le_4659) R)))).trans_lt hN) blo_104 s0 polynomial_identity_property_1 hA le_rfl (cont_diff_at_smul_fderiv_apply z (fun q => (prime_ideal_matrix_lift q).1.1.1) d1) (cont_diff_at_smul_fderiv_apply z' (fun q => (prime_ideal_matrix_lift q).2.1.1) d2) ?_ E
  unfold wt
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
