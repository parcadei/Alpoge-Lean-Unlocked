import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.LocalCongruenceOfIntertwining_M77392
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.Z.IntegralPolynomialRelations_1
open finite_scale_index finite_scale_index.Z finite_scale_index.H PolynomialMethods.K
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
section
variable {b r r' r'' : ℕ} (B : ContainsSpecialLinear_1 b) (h : r ≤ b) (h' : r' ≤ b) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : bounded_automorphy_condition b G)
include B h h' g
theorem is_term_conditional_prod (c : Fin r') : bounded_automorphy_condition (A 1 b) fun u : Fin r' → ℂ => ∃ v, G (v, u) ∧ u c = 1 := by
  have : ScaleDominates (det_102 B) r 0 := ⟨h⟩
  have : ScaleDominates (det_102 B) r' 0 := ⟨h'⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g).comp
  exact bounded_relation_estimate B
theorem valuation_bound_mapped_linear_sum (h'' : r'' ≤ b) {G' : (Fin r → ℂ) × (Fin r'' → ℂ) → Prop} (g' : bounded_automorphy_condition b G') (i j : Fin r'') :
    bounded_automorphy_condition (A 1 b) fun p : (Fin r' → ℂ) × ℂ => ∃ v w, G (v, p.1) ∧ G' (v, w) ∧ (w j = 0 → p.2 = 0) ∧ (¬ w j = 0 → p.2 * w j = w i) := by
  have : ScaleDominates (det_102 B) r 0 := ⟨h⟩
  have : ScaleDominates (det_102 B) r' 0 := ⟨h'⟩
  have : ScaleDominates (det_102 B) r'' 0 := ⟨h''⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g').comp
  exact bounded_relation_estimate B
theorem incompatible_normalized_graphs {G' : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (g' : bounded_automorphy_condition b G') (c₀ : Fin r) (c : Fin r') (T : Finset (Fin r')) :
    expression_bound_condition complex_automorphic_norm (A 1 b) fun O (_ : Unit) => ¬ ∃ u v w, G (v, u) ∧ G' (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧ u c = 1 ∧ (∀ i, u i ∈ O.1) ∧
      ¬ O.1.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O.1 ∧ O.1.valuation (w i - v i) < 1 := by
  have : ScaleDominates (det_102 B) r 0 := ⟨h⟩
  have : ScaleDominates (det_102 B) r' 0 := ⟨h'⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g).commuting_span_involution_bound.comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g').commuting_span_involution_bound.comp
  exact bounded_relation_estimate B
end
variable {κ : Type} {x y z : κ → ℂ} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {b M a : ℕ} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ}
theorem field_range_le_of_ratios_generate : HomogeneousEliminationData x z → HomogeneousEliminationData y z → HomogeneousEliminationData x y := fun ⟨s, p, e⟩ ⟨t, q, e'⟩ =>
  ⟨t⁻¹ * s, mul_ne_zero (inv_ne_zero q) p, by rw [mul_smul, ← e, e', inv_smul_smul₀ q]⟩
theorem thi_100 (x : κ → ℂ) : HomogeneousEliminationData x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (h : HomogeneousEliminationData x y) (i j : κ) : y i / y j = x i / x j := by
  obtain ⟨s, p, rfl⟩ := h; exact mul_div_mul_left _ _ p
theorem exists_factorial_unit_bound {c : κ} (n : x c ≠ 0) : HomogeneousEliminationData x fun i => x i / x c := ⟨_, inv_ne_zero n, funext fun _ => div_eq_inv_mul _ _⟩
theorem analytic_composition_bound (h : HomogeneousEliminationData x y) {c : κ} (e : y c = 1) : x c ≠ 0 ∧ (fun i => x i / x c) = y :=
  ⟨let ⟨_, _, q⟩ := h; right_ne_zero_of_mul_eq_one ((congrFun q c).symm.trans e), funext fun i => by rw [← deriv_eval_eq_sum_linear_coeff_mul_deriv h, e, div_one]⟩
theorem exists_uniform_rank_threshold (y : complex_coordinate_condition D.n ℝ) : aeval_preserves_congruence D 1 y = y := by simp [aeval_preserves_congruence]
theorem lift_action_eq_arithmetic_action_1 (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_preserves_congruence D (inv_height_bound_iff_mul_mem γ) y = arithmeticAction_1 γ y := congrFun (local_approximation_bound.action_matrix_mul_vec γ) y
variable (l : BoundedSignedLevelModel C b M 𝒜)
include l
theorem exi_119 : 3 ∣ M := l.lv.1.2.1.elim fun _ h => (dvd_mul_right _ _).trans h.1
theorem symmetric_shear_conjugation : bounded_automorphy_condition b (theta_height_comparison C M 3 1) := l.lv.2 ▸ l.transfer_definable_iff_from_distinguished_model.1 0
theorem up {v u} (h : theta_height_comparison C M 3 1 (v, u)) {p} (m : p ∈ D.X) (e : HomogeneousEliminationData (C.θ M p) v) : HomogeneousEliminationData (C.θ 3 p) u := by
  obtain ⟨q, n, s, t⟩ := h
  rw [exists_uniform_rank_threshold] at t
  exact field_range_le_of_ratios_generate (((C.base 3 three_pos dvd_rfl).1.sep _ m _ n).2 ((((C.base M l.lv.1.1 (exi_119 l)).1.sep _ m _ n).1 (field_range_le_of_ratios_generate e s)).imp fun _ =>
    And.imp_left fun k => fib_100.generated_le_of_subset (exi_119 l) k)) (field_range_le_of_ratios_generate (thi_100 _) t)
theorem definable_coordinate_bounds (B : ContainsSpecialLinear_1 b) {M' α} (s : C.r M' ≤ b) (g : bounded_automorphy_condition b (theta_height_comparison C M M' α)) {p} (m : p ∈ D.X) {c} (n : C.θ 3 p c ≠ 0) (i j) :
    ArithmeticProjectorData ℂ (A 7 b) (exists_intermediate_field_with_indep_generators (C.θ 3) c p) (exists_intermediate_field_with_indep_generators (C.θ M') j (aeval_preserves_congruence D α p) i) := by
  have := l.sz.1
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  refine projector_data_mono ((box_parametrization_principle.polynomial_methods_valuation_extension_principle (Fin (C.r 3) → ℂ) ℂ _ (scale_estimate_of_bounds B (le_expanded_bound_of_level_le 1 b)) (le_trans (by simp [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι]; omega) (le_expanded_bound_of_level_le 1 b)) (P.exists_rescaled_parameter_bounds (scale_estimate_of_bounds B (le_expanded_bound_of_level_le 1 b)) (k := 1))
    _ (valuation_bound_mapped_linear_sum B (by omega) (by omega) (symmetric_shear_conjugation l) s g i j) () _ _ ⟨_, _, ⟨p, m, thi_100 _, (exists_uniform_rank_threshold p).symm ▸ exists_factorial_unit_bound n⟩, ⟨p, m, thi_100 _, thi_100 _⟩, fun z => by simp [exists_intermediate_field_with_indep_generators, z],
      div_mul_cancel₀ _⟩).2 ((Set.countable_range fun γ => exists_intermediate_field_with_indep_generators (C.θ M') j (aeval_preserves_congruence D α (arithmeticAction_1 γ p)) i).mono ?_)).1 ((scale_add 2 1 b).trans_le (stage_bound_mono_1 (by omega) b))
  rintro t ⟨v, w, k, ⟨q, o, e, e'⟩, z, z'⟩
  obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ m _ o).1 (field_range_le_of_ratios_generate (exists_factorial_unit_bound n) (up l k o e))
  refine ⟨γ, (deriv_eval_eq_sum_linear_coeff_mul_deriv e' i j).symm.trans ?_⟩
  by_cases y : w j = 0
  · exact (div_eq_zero_iff.2 (.inr y)).trans (z y).symm
  · exact (div_eq_iff y).2 (z' y).symm
omit l
theorem valuation_condition_of_domain_vector : residue_specialization_mem_principle := fun D C b M a 𝒜 B l c => by
  have := l.sz.1
  refine ⟨expression_bound_mono ?_ (stage_bound_mono_1 (j := 1) (by omega) b), fun p m n c₀ => Sum.forall.2 ⟨fun i => ?_, fun j => definable_coordinate_bounds l B (by omega) (l.transfer_definable_iff_from_distinguished_model.1 j.1) m n _ _⟩⟩
  · convert is_term_conditional_prod B (by omega) (by omega) (symmetric_shear_conjugation l) c using 3 with u
    exact ⟨fun ⟨p, m, n, e⟩ => e ▸ ⟨_, ⟨p, m, thi_100 _, (exists_uniform_rank_threshold p).symm ▸ exists_factorial_unit_bound n⟩, div_self n⟩, fun ⟨_, ⟨p, m, _, t⟩, e⟩ => ⟨p, m, analytic_composition_bound (exists_uniform_rank_threshold p ▸ t) e⟩⟩
  · have := definable_coordinate_bounds l B (by omega) (l.transfer_definable_iff_from_distinguished_model.2 1 (one_mem _)) m n i c₀
    rwa [lift_action_eq_arithmetic_action_1, local_approximation_bound.one_matrix_action] at this
theorem height_data_reindex (N n : ℕ) (p0 : 0 < N) : ∃ p : ℕ, p.Prime ∧ n < p ∧ ∃ O : ValuationSubring ℂ, O.valuation p < 1 ∧ O.valuation N = 1 := by
  obtain ⟨p, k, q⟩ := Nat.exists_infinite_primes (N + n + 1)
  obtain ⟨O, def_101, ist_100⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨_, t, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 q).not_unit (.of_mul_eq_one t (Int.cast_injective (α := ℂ) (by simpa using congrArg Subtype.val e)))
  have v : O.valuation p < 1 := O.mem_nonunits_iff.1 (ist_100 ⟨p, Ideal.mem_span_singleton_self _, map_natCast _ p⟩)
  refine ⟨p, q, by omega, O, v, ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_of_not_lt fun t => ?_⟩
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime p0.ne' (by omega) q)
  have i := fun (u : ℤ) (x : ℂ) (h : O.valuation x < 1) => (map_mul O.valuation (u : ℂ) x).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (intCast_mem O u)) zero_le h)
  exact (O.valuation.map_add_lt (i u _ v) (i w _ t)).ne (by rw [show (u * p + w * N : ℂ) = 1 by exact_mod_cast e, map_one])
theorem frobenius_period_isogeny (fr : theta_congruence_up_to_sign) : level_membership_of_coordinate_closeness := fun D C b M a 𝒜 B l p q k O o x m γ t c₀ nb n n' z => by_contra fun f => by
  have := l.sz.1
  obtain ⟨N, p0, fr⟩ := fr D C M l.lv.1.1 (exi_119 l)
  obtain ⟨j, eventually_eq_of_equal_invariants⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨c, -, homogeneous_relation_matrix⟩ := Finset.univ.exists_max_image (fun i => O.valuation (C.θ 3 x i)) ⟨j, Finset.mem_univ j⟩
  have c0 : C.θ 3 x c ≠ 0 := fun e => eventually_eq_of_equal_invariants (by simpa [e] using homogeneous_relation_matrix j (Finset.mem_univ j))
  have c1 : ∀ i, C.θ 3 x i / C.θ 3 x c ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (homogeneous_relation_matrix i (Finset.mem_univ i)) zero_le
  refine nb ⟨c, c1, c0, fun T s => by_contra fun u => box_parametrization_principle.valuation_bound_of_derivation_basis _ (fun O _ => ¬ ∃ u v w, theta_height_comparison C M 3 1 (v, u) ∧ theta_height_comparison C M M (inv_height_bound_iff_mul_mem γ) (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧
    u c = 1 ∧ (∀ i, u i ∈ O) ∧ ¬ O.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O ∧ O.valuation (w i - v i) < 1) (scale_estimate_of_bounds B (le_expanded_bound_of_level_le 1 b)) (incompatible_normalized_graphs B (by omega) (by omega) (symmetric_shear_conjugation l) (l.transfer_definable_iff_from_distinguished_model.2 γ t) c₀ c T)
    (fun n => ?_) p q ((stage_bound_mono_1 (by omega) b).trans_lt k) O o ⟨_, _, _, ⟨x, m, exists_factorial_unit_bound n, (exists_uniform_rank_threshold x).symm ▸ exists_factorial_unit_bound c0⟩, ⟨x, m, exists_factorial_unit_bound n, (lift_action_eq_arithmetic_action_1 γ x).symm ▸ exists_factorial_unit_bound n'⟩,
      div_self n, div_self n', div_self c0, c1, u, z⟩⟩
  obtain ⟨p, q, k, O, o, o'⟩ := height_data_reindex N n p0
  refine ⟨p, q, k, O, o, fun ⟨u, v, w, g', ⟨x, m, e, e'⟩, v1, tez_100, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, z⟩ => ?_⟩
  rw [lift_action_eq_arithmetic_action_1] at e'
  have g := up l g' m e
  obtain ⟨n, rfl⟩ := analytic_composition_bound e v1
  obtain ⟨n', rfl⟩ := analytic_composition_bound e' tez_100
  refine f (fr x m γ t O c₀ o' (fun ⟨d, d1, d2, d3⟩ => triple_sub_one_mul_eq_zero (lt_of_le_of_lt ?_ (d3 T s))) n n' z)
  simp only [map_prod, ← deriv_eval_eq_sum_linear_coeff_mul_deriv g, map_div₀]
  have d0 : u d ≠ 0 := let ⟨_, s, e⟩ := g; (congrFun e d).trans_ne (mul_ne_zero s d2)
  exact Finset.prod_le_prod' fun i _ => (le_div_iff₀ (O.valuation.pos_iff.2 d0)).2 (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (mem_subfield_of_algebraic_sequence d)))
end PolynomialMethods.Z.IntegralPolynomialRelations_1
