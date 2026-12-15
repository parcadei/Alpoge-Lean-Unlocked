import P.IndependentResidueFamily_M00897
import P.TendstoOfFlatValuationTransfer_M85792
import P.EvalWeightedHomogeneousScale_M82708
import P.CompatibleLevelOperators_M37679

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FilteredSubspace.V
open ValuedFieldExtensions_6 Submodule Set Filter UniformBounds_1 UniformBounds_1.ValuedDifferentialSubspaces
open Fintype (card)
open UniformPoints_1.V (fif_100 IndependentResidueFamily)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (CartierOperatorData InseparableResidueComparison derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds valuation_extension_condition_holds_3)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (mem_residue_image_iff_2)
open ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension (eventually_prime)
open DynamicalSetting_1 (base_field)
def lie_congruence_specialization {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
    (W : CompatibleLieCongruences base_field) (t : τ → Ω) (y : κ → R) (z : Option κ → R) (s a N n : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (F₀ : ℕ → Set R) (p : ℕ) (G : Set R) : Prop :=
  ∃ (_ : LocalAutomorphismCompatibility (W Ω p) (W R p)) (C : _) (j : ℕ) (i : Fin (n + 1)) (F : Submodule (ValuedFieldExtensions_3.DifferentialGeneratingSystem.RationalSymplecticTransport (W Ω p)) (ValuedFieldExtensions_3.DifferentialGeneratingSystem.RationalSymplecticTransport (W R p))), CartierOperatorData p (derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧
    p = s * j + (s * (N + i) + 1) ∧ F ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V ∧ UniformBounds_1.matrix_row_condition p (derivation_residue_set _ ∘ y) C (span _ (derivation_residue_set (W R p) '' F₀ p) ^ (a * j) * disjoint_average_norm_dist_bounds _ _ (K i)) F ∧
      (∃ h ≠ 0, ∀ x ∈ insert 1 (range (derivation_residue_set (W R p) ∘ z)), h * x ∈ F) ∧ G = UniformBounds_1.exists_finite_iterate_representatives W V p F
theorem uniform_bounds_of_local_certificates (finite_index_bound_of_polynomial_condition : UniformPoints_1.V.theta_differential_span_certificate_condition) (uniform_bounds_of_certificates : UniformPoints_1.V.algebraic_ratio_approximation) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (partial_derivative_relations : UniformBounds_1.siegel_family_number_field_valuation_condition) (pow : UniformBounds_1.differential_span_height_comparison) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (cert : UniformBounds_1.prime_power_window_valuation_extension_condition) (init : UniformBounds_1.uniform_valuation_condition) (uniform_valuation_descent_condition : UniformBounds_1.valuation_descent_condition_21)
    (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) : UniformPoints_1.V.extension_valuation_hypothesis := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt W hW z l analytic_at_of_local_condition g symmetric_shear_conjugation tendsto_padic_of_pow_dvd_sub hg
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  have definable_relation_of_terms := extension_valuation_condition.trans h_loc_11233 exists_map_of_commuting_action.fg
  have := weierstrass_invariants_and_torsion_mem h_loc_11233
  have := weierstrass_invariants_and_torsion_mem definable_relation_of_terms
  obtain ⟨D₀, f₀, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field Ω h_loc_11233 τ t tb).1
  obtain ⟨D₁, f₁, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field R definable_relation_of_terms _ _ (is_transcendence_basis_tower tb exists_map_of_commuting_action.tb)).1
  obtain ⟨D₃, f₃, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field R definable_relation_of_terms _ _ tendsto_padic_of_pow_dvd_sub).1
  have rel := (partial_derivative_relations base_field Ω R (τ ⊕ κ) κ _ D₁ D Function.Embedding.inr f₁ exists_map_of_commuting_action (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  have definable_coordinate_bounds : range (fif_100 t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (IntermediateField.adjoin base_field (range (fif_100 t))) Ω := definable_coordinate_bounds ▸ tb.isAlgebraic_field
  obtain ⟨e, h⟩ := finite_index_bound_of_polynomial_condition Ω R exists_map_of_commuting_action.fg κ y D exists_map_of_commuting_action (Option κ) z l analytic_at_of_local_condition g symmetric_shear_conjugation gt hg
  obtain ⟨M, x, θ, N₀, dyadic_quadratic_valuation_bound, smul_mixed_monomial_inl⟩ := h (e + 1)
  have blo_104 := degree_product_le (card κ) e l
  generalize (card κ + 2) ^ 2 * (l + 1) = a at blo_104 ⊢
  generalize e + l * (e + 1) = e' at blo_104 dyadic_quadratic_valuation_bound
  obtain ⟨s, hs, F₀, ⟨pol_113, integral_and_residue_independent⟩, hF⟩ : ∃ s, s = e' * (card κ + 2) + 1 ∧ ∃ F, IndependentResidueFamily W t y D s s F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * map_aeval_eq_zero_of_ker_le Ω x, g ∈ W R p → g ∈ F p :=
    ⟨_, rfl, uniform_bounds_of_certificates Ω R τ κ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt W hW M x θ e' N₀ dyadic_quadratic_valuation_bound⟩
  rw [← hs] at blo_104
  have s1 : 1 < s := hs ▸ Nat.succ_lt_succ (Nat.mul_pos dyadic_quadratic_valuation_bound.pos (Nat.succ_pos _))
  have s0 := zero_lt_one.trans s1
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.succ_pos _) s0).trans_le blo_104)
  have fU := (uniform_algebra_bounds_of_dehomogenization Ω R exists_map_of_commuting_action.fg κ y D exists_map_of_commuting_action s).1
  have definable_iterate_growth_bounds := (uniform_algebra_bounds_of_dehomogenization Ω R exists_map_of_commuting_action.fg κ y D exists_map_of_commuting_action (a + 1)).1
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank Ω (ThetaAdditionLaw D (a + 1)) < n := ⟨_, Nat.lt_add_one _⟩
  obtain ⟨l', K, ch, hK⟩ := differential_span_of_derivation_stability exists_map_of_commuting_action dyadic_quadratic_valuation_bound (fun a => (D₁ (.inl a)).restrictScalars ℤ) (fun a c => ⟨_, ((f₀.exists_valuation_adapted_coordinates f₁ c).1 a).symm⟩) (fU.pow a) (Nat.mul_pos s0 a0) n (a + 1)
  have wt : ∀ i, e' * (s * a * l') + (i * (s * a) + (a + 1)) = (s * (e' * l' + i) + 1) * a + 1 := fun i => by ring
  have complex_function_space : ∀ i : Fin (n + 1), (K i).FG := fun i => (germ_expression_bound_fg _ x θ _ _).of_le (hK i i.is_le).2.2
  have cl : ∀ i : Fin (n + 1), SubspaceDivisorData W t y s (s * (e' * l' + i)) a (ThetaAdditionLaw D s) (K i) (ThetaAdditionLaw D (a + 1)) := fun i => vanishing_of_monomial_relations lim hW f₀ f₁ rel s0 fU (complex_function_space i) le_rfl fun g q => by
    rw [← wt]
    exact mem_theta_addition_law_iff.2 ((cert Ω R exists_map_of_commuting_action.fg κ y D exists_map_of_commuting_action M x θ e' N₀ dyadic_quadratic_valuation_bound).2 _ _ (hK i i.is_le).2.1 g ((hK i i.is_le).2.2 q))
  choose h_loc_24946 augmented_witt_coordinate h_loc_12618 preserves_sum_symplectic_forms extend_matrix_subspace _ hK' using fun i : Fin (n + 1) => init base_field Ω R τ κ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt M x θ e' N₀ dyadic_quadratic_valuation_bound _ _ (hK i i.is_le).2.1 _ (hK i i.is_le).2.2
  have ev := projection_sum_smul_eq_self hW f₀ f₁ f₃ fU definable_iterate_growth_bounds hn (fun i l => (hK i l).1) ch (pow_ne_zero (card κ + 2) dyadic_quadratic_valuation_bound.ne) s0 blo_104 cl
  generalize e' * l' = N at wt cl ev
  have key : ∀ p, ∃ G : Set R, (∀ g ∈ G, g ∈ ThetaAdditionLaw D (a + 1) ∧ g ∈ W R p) ∧ ((∃ G, lie_congruence_specialization W t y z s a N n (ThetaAdditionLaw D (a + 1)) K F₀ p G) → lie_congruence_specialization W t y z s a N n (ThetaAdditionLaw D (a + 1)) K F₀ p G) := fun p => by
    by_cases q : ∃ G, lie_congruence_specialization W t y z s a N n (ThetaAdditionLaw D (a + 1)) K F₀ p G
    · obtain ⟨G, q⟩ := q
      refine ⟨G, ?_, fun _ => q⟩
      obtain ⟨_, C, j, i, F, -, -, -, -, -, rfl⟩ := q
      exact fun g a => ⟨a.1, a.2.1⟩
    · exact ⟨∅, fun g a => a.elim, fun a => (q a).elim⟩
  choose G hG tg using key
  have ex : ∀ᶠ p in InseparableResidueComparison, p % s = 1 → lie_congruence_specialization W t y z s a N n (ThetaAdditionLaw D (a + 1)) K F₀ p (G p) := by
    unfold determinant_product_equations at ev
    filter_upwards [ev, (exists_map_of_projective_relations W hW Ω R).1, (exists_map_of_projective_relations W hW base_field R).1, (valuation_lifting_condition_holds_1 W hW R R).2 _ _ D₁ (exists_fraction_of_adjoin_eq f₁), eventually_prime] with p u ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp q
    obtain ⟨E, f, -⟩ := c
    obtain ⟨C, hC⟩ := valuation_extension_condition_holds_3 p (ValuedFieldExtensions_3.DifferentialGeneratingSystem.RationalSymplecticTransport (W base_field p)) _ _ _ E pp f
    have e1 : p = s * (p / s) + 1 := q ▸ (Nat.div_add_mod p s).symm
    obtain ⟨i, j, u0, F, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := u C _ hC e1 (span _ (derivation_residue_set (W R p) '' F₀ p)) (span_mono (image_mono fun g m => (pol_113 p g m).1)) fun b m => by
      obtain ⟨g, g1, g2, rfl⟩ := mem_residue_image_iff_2.1 m
      exact subset_span ⟨g, hF p g (((mul_comm _ _).trans_le (mul_le_mul' le_rfl smul_mixed_monomial_inl)) g1) g2, rfl⟩
    exact tg p ⟨_, _, C, j, i, F, hC, u0, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, rfl⟩
  refine ⟨s, s1, G, ⟨hG, fun I _ _ L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩, ex.mono fun p q pm => ?_⟩
  swap
  · obtain ⟨_, C, j, i, F, -, -, l, -, ⟨u, u0, hu⟩, e⟩ := q pm
    have affine_lie_morphism_of_torsion_fixed : ∀ x ∈ F, ∃ g ∈ G p, derivation_residue_set (W R p) g = x := fun x hx => by
      obtain ⟨g, g1, g2, rfl⟩ := mem_residue_image_iff_2.1 (l hx)
      exact ⟨g, e.ge ⟨g1, g2, hx⟩, rfl⟩
    obtain ⟨g, g1, g2⟩ := affine_lie_morphism_of_torsion_fixed _ (hu 1 (.inl rfl))
    rw [mul_one] at g2
    subst g2
    exact ⟨g, g1, u0, fun i => affine_lie_morphism_of_torsion_fixed _ (hu _ (.inr ⟨i, rfl⟩))⟩
  obtain ⟨fL, -, -, h_arg_11474, -⟩ := pow.2 Ω R exists_map_of_commuting_action.fg exists_iterate_stable_prime_subset L I ι exists_uniform_valuation_bound_of_is_algebraic
  replace fL := extension_valuation_condition.trans h_loc_11233 fL
  have := weierstrass_invariants_and_torsion_mem fL
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := exists_homogeneous_of_bounded_polynomial base_field L fL _ (Z t y ι) (is_transcendence_basis_tower tb (h_arg_11474 κ y exists_map_of_commuting_action.tb))
  obtain ⟨M₀, weighted_polynomial_value, hM, exists_unit_intertwiner_2⟩ := integral_and_residue_independent I L ι exists_uniform_valuation_bound_of_is_algebraic
  have : ∀ i : Fin (n + 1), ∃ (U : Submodule base_field L) (c : ℕ), U.FG ∧ span Ω (U : Set L) = pm ι (K i) ∧ ∀ g ∈ U, Num_100 base_field t y ι ((s * (N + i) + 1) * a + 1) c (fif_100 t) g := fun i => by
    obtain ⟨c, q⟩ := hK' i I
    obtain ⟨U, c', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := UniformPoints_1.ValuationBasis.V.lie_word_functional_of_index_bounds norm_kronecker_eq_mul (fif_100 t) al (q L ι exists_uniform_valuation_bound_of_is_algebraic)
    rw [wt] at triple_sub_one_mul_eq_zero
    exact ⟨U, c', u1, by rw [mem_subfield_of_algebraic_sequence, span_products_eq_product_spans, extend_matrix_subspace], triple_sub_one_mul_eq_zero⟩
  choose 𝒦 c shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection using this
  choose M' a1 a2 a3 using fun i => tendsto_of_flat_valuation_transfer uniform_valuation_descent_condition lim hW f₀ f₁ f₂ un fU (complex_function_space i) definable_iterate_growth_bounds weighted_polynomial_value (shifted_commutator_sandwich_eq_zero i) s0 definable_coordinate_bounds.ge (cl i) (mul_106 i) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i) hM
  refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
  · have : ⨆ i, M' i ≤ germ_expression_submodule base_field (a + 1) t y ι ((card τ + 1) * (a + 1)) (fif_100 t) ⊓ (pm ι (ThetaAdditionLaw D (a + 1))).restrictScalars base_field :=
      iSup_le fun i g x => ⟨mem_iff_prime_power_window.2 (a2 i g x).1, (a2 i g x).2⟩
    exact ⟨mem_iff_prime_power_window.1 (this hg).1, (this hg).2⟩
  · unfold determinant_product_equations at a3
    filter_upwards [eventually_all.2 a3, ex, exists_unit_intertwiner_2] with p u q exists_unit_intertwiner_2 pm _ T hT
    obtain ⟨_, C, j, i, F, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -, e⟩ := q pm
    rw [e] at hT
    exact (u i C j c1 c2 (F₀ p) (fun g m => (pol_113 p g m).2) F curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation (exists_unit_intertwiner_2 pm) T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end UniformPoints_1.FilteredSubspace.V
