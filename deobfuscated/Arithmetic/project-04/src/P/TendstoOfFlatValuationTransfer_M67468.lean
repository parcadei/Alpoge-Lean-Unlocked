import P.PolynomialAtlasAnalyticRegularity_M49059
import P.TransferDerivationBounds_M83188
import P.ExistsRingMapsWithNilpotentImages_M69922
import P.AlgHomEqOfSeparablePow_M67370

set_option autoImplicit false
noncomputable section
namespace ValuedSubmodule_1.RecursiveDegreeBounds
open ValuedFieldExtensions_6 Submodule Set Filter UniformBounds_1 UniformBounds_1.ValuedDifferentialSubspaces Pointwise
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds valuation_extension_condition_holds_3)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (mem_residue_image_iff_2 derivation_residue_set_mul)
open ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension (algebra_map_transport exists_bounded_representative_2 map_finset_prod eventually_map_pow_mul eventually_prime fg_prod_submodule residue_action_one)
open DynamicalSetting_1 (base_field)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [Algebra Ω L] [Algebra base_field L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def uniform_transport_condition (W : CompatibleLieCongruences base_field) (t : τ → Ω) (y : κ → R) (m : ℕ) (P : ∀ p [LocalAutomorphismCompatibility (W Ω p) (W R p)], (RationalSymplecticTransport (W R p) →+ RationalSymplecticTransport (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] C j, CartierOperatorData p (derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → P p C j
def SubspaceDivisorData (W : CompatibleLieCongruences base_field) (t : τ → Ω) (y : κ → R) (m : ℕ) (U H V : Submodule Ω R) : Prop :=
  uniform_transport_condition W t y m fun p _ C j => ∀ g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) U ^ j * disjoint_average_norm_dist_bounds _ _ H, C g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V
variable {W : CompatibleLieCongruences base_field} {ι : I → R →ₐ[Ω] L} [IsScalarTower base_field Ω R] [IsScalarTower base_field Ω L] [BoundedProductRing base_field Ω] [BoundedProductRing base_field R] [BoundedProductRing base_field L] {t : τ → Ω} {y : κ → R}
theorem vanishing_of_monomial_relations (lim : paired_orbit_test_and_nontriviality) (hW : CompatibleValuationFamily W) {D₀ D₁} (f₀ : OrthogonalTripotentDecomposition (k := base_field) t D₀) (f₁ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {m : ℕ} (m0 : 0 < m) {v h : Set R} (subspace_discrepancy : v.Finite)
    (exists_support_pairing : h.Finite) {V : Submodule Ω R} (mem : ∀ g, (∀ O, DualDerivationBasis base_field O → SeparatingLevelCoordinates D₁ O m (span base_field (insert 1 (range (algebraMap Ω R ∘ t))) ^ (Fintype.card τ * m) * span base_field v)
      (span base_field (insert 1 (range (algebraMap Ω R ∘ t))) ^ Fintype.card τ * span base_field h) g) → g ∈ V) : SubspaceDivisorData W t y m (span Ω v) (span Ω h) V := by
  have rational_box_approximation_of_coordinates := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := base_field) rational_box_approximation_of_coordinates).pow n
  obtain ⟨M, -, g_of_lefschetz_and_symmetric_operators, -, hM⟩ := lim W hW R (τ ⊕ κ) _ m 1 _ _ m0 ((f1 (Fintype.card τ * m)).mul (fg_span subspace_discrepancy)) ((f1 (Fintype.card τ)).mul (fg_span exists_support_pairing)) D₁ f₁
  have valuation_matrix_subring : ∀ g ∈ M, g ∈ V := fun g hg => mem g fun O o β b c => hM O o 0 β b c g hg
  unfold SubspaceDivisorData uniform_transport_condition
  unfold ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 at g_of_lefschetz_and_symmetric_operators
  filter_upwards [g_of_lefschetz_and_symmetric_operators, (exists_map_of_projective_relations W hW base_field R).1, (exists_map_of_projective_relations W hW base_field Ω).1, (valuation_lifting_condition_holds_1 W hW Ω R).2 τ t D₀ (exists_fraction_of_adjoin_eq f₀), eventually_prime, ((exists_map_of_projective_relations W hW base_field R).2.2.2 _ _ (f1 (Fintype.card τ * m)) (fg_span subspace_discrepancy)).1,
    ((exists_map_of_projective_relations W hW base_field R).2.2.2 _ _ (f1 (Fintype.card τ)) (fg_span exists_support_pairing)).1, eventually_map_pow_mul exists_map_of_projective_relations hW base_field rational_box_approximation_of_coordinates (Fintype.card τ * m), eventually_map_pow_mul exists_map_of_projective_relations hW base_field rational_box_approximation_of_coordinates (Fintype.card τ),
    (exists_map_of_projective_relations W hW base_field R).2.2.1 _ subspace_discrepancy, (exists_map_of_projective_relations W hW base_field R).2.2.1 _ exists_support_pairing, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ subspace_discrepancy, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ exists_support_pairing] with p g_of_lefschetz_and_symmetric_operators def_101 ist_100 f2 hp evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := def_101
  obtain ⟨⟨_⟩, -⟩ := ist_100
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := valuation_extension_condition_holds_3 p _ _ τ _ E hp f2
  have e1 : derivation_residue_set (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set _ ∘ t)) := by
    rw [image_insert_eq, residue_action_one, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebra_map_transport _ _).symm)
  rw [c1.1, c2.1] at hg
  refine UniformBounds_1.GeneratedSubfields.cartier_bound_of_finite_generators (k := RationalSymplecticTransport (W base_field p)) p C hC.lin (derivation_residue_set _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := g_of_lefschetz_and_symmetric_operators C hC j 1 (Finset.mem_singleton_self _) hj x (by
    rw [evr_100.1, blm_100.1, def_100, par_102, auxiliary_height_bound.1, polynomial_matrix_data_1.1, alg_hom_eq_of_separable_pow, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', valuation_matrix_subring x' hx', e⟩
theorem eventually_residue_span_bound (hW : CompatibleValuationFamily W) (t : τ → Ω) {M B : Submodule base_field L} (𝒦 : Submodule base_field L) (weighted_polynomial_value : M.FG) (hB : B = span base_field (insert 1 (range (algebraMap Ω L ∘ t)))) (m q : ℕ) :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W base_field p) (W L p)] [LocalAutomorphismCompatibility (W Ω p) (W L p)] j, p = m * j + 1 → disjoint_average_norm_dist_bounds (W base_field p) (W L p) (M * B ^ (q * m)) ^ j * disjoint_average_norm_dist_bounds _ _ 𝒦 =
      span (RationalSymplecticTransport (W base_field p)) (insert 1 (range (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p)) ∘ derivation_residue_set _ ∘ t))) ^ (q * (p - 1)) * (disjoint_average_norm_dist_bounds _ _ M ^ j * disjoint_average_norm_dist_bounds _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have spec_sup_to_inverse : B.FG := hB ▸ fg_span f
  filter_upwards [((exists_map_of_projective_relations W hW base_field L).2.2.2 _ _ weighted_polynomial_value (spec_sup_to_inverse.pow (q * m))).1, average_distance_pow hW spec_sup_to_inverse (q * m), (exists_map_of_projective_relations W hW base_field L).2.2.1 _ f] with p a b c _ _ j hp
  have e1 : p - 1 = m * j := Nat.sub_eq_of_eq_add hp
  have spe_100 : disjoint_average_norm_dist_bounds (W base_field p) (W L p) B = span (RationalSymplecticTransport (W base_field p)) (insert 1 (range (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p)) ∘ derivation_residue_set _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, residue_action_one, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (algebra_map_transport _ _).symm)
  rw [e1, a.1, b, spe_100]
  exact scaled_matrix_intertwining _ _ _ _ _ _
theorem tendsto_of_flat_valuation_transfer (uniform_valuation_descent_condition : valuation_descent_condition_21) (lim : paired_orbit_test_and_nontriviality) (hW : CompatibleValuationFamily W) {D₀ D₁ D₂} (f₀ : OrthogonalTripotentDecomposition (k := base_field) t D₀) (f₁ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : OrthogonalTripotentDecomposition (k := base_field) (Z t y ι) D₂) {U H V : Submodule Ω R} {𝒰 𝒦 : Submodule base_field L} (fU : U.FG) (bounded_degree_functions : H.FG) (definable_iterate_growth_bounds : V.FG) (h_arg_2940 : 𝒰.FG) (h_arg_1970 : 𝒦.FG) {m : ℕ} (m0 : 0 < m)
    (h_arg_9977 : span Ω (𝒰 : Set L) = pm ι U) (h_arg_12044 : span Ω (𝒦 : Set L) = pm ι H) (cl : SubspaceDivisorData W t y m U H V) : ∃ M : Submodule base_field L, M.FG ∧
      (∀ g ∈ M, g ∈ pm ι V ∧ ∀ O, DualDerivationBasis base_field O → SeparatingLevelCoordinates D₂ O m (𝒰 * span base_field (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * m)) 𝒦 g) ∧
      uniform_transport_condition W t y m fun p _ C j => ∀ F ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, matrix_row_condition p (derivation_residue_set _ ∘ y) C (disjoint_average_norm_dist_bounds _ _ U ^ j * disjoint_average_norm_dist_bounds _ _ H) F → finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p F) M := by
  obtain ⟨B, hB⟩ : ∃ B, B = span base_field (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← hB]
  have spec_sup_to_inverse : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := eventually_residue_span_bound hW t 𝒦 h_arg_2940 hB m (Fintype.card τ)
  have cr := operator_relations_of_anticommutation uniform_valuation_descent_condition hW f₀ f₁ f₂
  obtain ⟨M, weighted_polynomial_value, polynomial_size_bound_5, exi_136, val⟩ := lim W hW L _ (Z t y ι) m 1 _ _ m0 (h_arg_2940.mul (spec_sup_to_inverse.pow (Fintype.card τ * m))) h_arg_1970 D₂ f₂
  unfold SubspaceDivisorData uniform_transport_condition at cl
  unfold uniform_transport_condition
  have h_loc_318 := exi_136 Ω (pm ι V) (fg_prod_submodule Finset.univ fun i => definable_iterate_growth_bounds.map (ι i).toLinearMap) (by
    unfold ValuedFieldExtensions_3.valuation_tuple_relation.Num_100
    filter_upwards [exists_local_automorphism_compatibility Ω R L hW, hom ι hW, cr, ke, cl, eventually_exists_residue_embeddings ι hW definable_iterate_growth_bounds, eventually_exists_residue_embeddings ι hW fU, eventually_exists_residue_embeddings ι hW bounded_degree_functions, symplectic_transport_compatible Ω hW h_arg_2940, symplectic_transport_compatible Ω hW h_arg_1970] with p o hm cr ke cl bV h_loc_2271 modular_value bu uniform_arithmetic_bounds _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W L p)
    have a := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (exists_quartic_duplication_matrix ι' (derivation_residue_set _ ∘ t) (M := disjoint_average_norm_dist_bounds (W base_field p) (W L p) 𝒰)
      (Eq.trans bu (by rw [h_arg_9977]; exact h_loc_2271 ι' h)).le (Eq.trans uniform_arithmetic_bounds (by rw [h_arg_12044]; exact modular_value ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := mem_residue_image_iff_2.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M, weighted_polynomial_value, fun g hg => ⟨h_loc_318 hg, fun O o β b c => val O o 0 β b c g hg⟩, ?_⟩
  unfold ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 at polynomial_size_bound_5
  filter_upwards [exists_local_automorphism_compatibility Ω R L hW, hom ι hW, cr, ke, eventually_exists_residue_embeddings ι hW fU, eventually_exists_residue_embeddings ι hW bounded_degree_functions, symplectic_transport_compatible Ω hW h_arg_2940, symplectic_transport_compatible Ω hW h_arg_1970, polynomial_size_bound_5] with p o hm cr ke h_loc_2271 modular_value bu uniform_arithmetic_bounds exists_congruent_lift_of_small_coordinates _ C j hC hp F lF on _ T hT
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
  obtain ⟨ι', h, h'⟩ := hm
  obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
  have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W L p)
  obtain rfl : T = pm ι' F := hT.trans (residue_set_embedding_bound h h' lF)
  have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (disjoint_average_norm_dist_bounds _ _ 𝒰 ^ j * disjoint_average_norm_dist_bounds _ _ 𝒦) on.2 (by rw [span_pow_mul, bu, uniform_arithmetic_bounds, h_arg_9977, h_arg_12044, h_loc_2271 ι' h, modular_value ι' h, pm_pow_mul])
  refine e1.ge.trans (span_mono ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), exists_congruent_lift_of_small_coordinates C' hC' j _ (Finset.mem_singleton_self _) hp g ((ke j hp).ge hg)⟩
theorem nz (hW : CompatibleValuationFamily W) {a : R} (h : a ≠ 0) : ∀ᶠ p in InseparableResidueComparison, derivation_residue_set (W R p) a ≠ 0 := by
  filter_upwards [hW.mem R a, hW.mem R a⁻¹] with p m m'
  have := derivation_residue_set_mul m m'
  rw [mul_inv_cancel₀ h, residue_action_one] at this
  exact left_ne_zero_of_mul_eq_one this.symm
theorem average_norm_pow_le (hW : CompatibleValuationFamily W) {U K : Submodule Ω R} (f : U.FG) (f' : K.FG) (j : ℕ) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)], disjoint_average_norm_dist_bounds (W Ω p) (W R p) (U ^ j * K) = disjoint_average_norm_dist_bounds _ _ U ^ j * disjoint_average_norm_dist_bounds _ _ K := by
  filter_upwards [map_finset_prod exists_map_of_projective_relations hW (Finset.range j) fun _ => f, ((exists_map_of_projective_relations W hW Ω R).2.2.2 _ _ (f.pow j) f').1] with p a b _
  have := a
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
  rw [b.1, this]
theorem projection_sum_smul_eq_self (lie_comparison_vanishing_bound : nonvanishing_and_subspace_selection) (hW : CompatibleValuationFamily W) {D₀ D₁} (f₀ : OrthogonalTripotentDecomposition (k := base_field) t D₀) (f₁ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG)
    (definable_iterate_growth_bounds : V.FG) {n m : ℕ} (lt : Module.finrank Ω V < n) (complex_function_space : ∀ i ≤ n, (K i).FG ∧ K i ≠ ⊥) (ch : ProjectiveKobayashiChain (D₁ <| .inl ·) U K n) {ρ : R} (r : ρ ≠ 0)
    (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * m) ≤ U) (cl : ∀ i : Fin (n + 1), SubspaceDivisorData W t y m U (U ^ (n - i) * K i) V) :
    uniform_transport_condition W t y m fun p _ C j => ∃ i : Fin (n + 1), ∃ F ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, matrix_row_condition p (derivation_residue_set _ ∘ y) C (disjoint_average_norm_dist_bounds _ _ U ^ j * disjoint_average_norm_dist_bounds _ _ (U ^ (n - i) * K i)) F ∧
      ∃ h ≠ 0, ∀ x ∈ insert 1 (range (derivation_residue_set (W R p) ∘ y)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 definable_iterate_growth_bounds
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η h_le_2666 h_le_4011 using fun i : Fin (n + 1) => o097893 y r hρ (complex_function_space i i.is_le).2 (n - i)
  have valuation_cutoff_1 := (finite_range y).insert 1
  unfold SubspaceDivisorData uniform_transport_condition at cl
  unfold uniform_transport_condition
  filter_upwards [eventually_all.2 cl, (exists_map_of_projective_relations W hW base_field Ω).1, (exists_map_of_projective_relations W hW base_field R).1, eventually_prime, (valuation_lifting_condition_holds_1 W hW Ω R).2 τ t D₀ (exists_fraction_of_adjoin_eq f₀), (valuation_lifting_condition_holds_1 W hW R R).2 _ _ D₁ (exists_fraction_of_adjoin_eq f₁),
    (exists_map_of_projective_relations W hW Ω R).2.2.1 _ (finite_range g), eventually_all.2 fun i : Fin (n + 1) => average_norm_pow_le hW fU (complex_function_space i i.is_le).1 (n - i), eventually_all.2 fun i => nz hW (h_le_4011 i), nz hW r,
    average_norm_pow_le hW (fg_span (R := Ω) valuation_cutoff_1) (fg_span_singleton ρ) ((Fintype.card κ + 2) * m), (exists_map_of_projective_relations W hW Ω R).2.2.1 _ valuation_cutoff_1, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ (finite_singleton ρ)]
    with p c1 def_101 ist_100 pp shifted_commutator_sandwich_eq_zero mul_106 sum_vanishes_iff_on_uniqueness_sets augmented_witt_coordinate h_loc_24927 h_loc_9012 evr_100 blm_100 def_100 _ C j hC hp
  replace c1 := fun i => c1 i C j hC hp
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := def_101
  obtain ⟨⟨_⟩, -⟩ := ist_100
  obtain ⟨E₀, g₀, -⟩ := shifted_commutator_sandwich_eq_zero
  obtain ⟨Δ, f, hΔ⟩ := mul_106
  have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W R p)
  have specialize_integer_variables : derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set (W Ω p) ∘ t) (derivation_residue_set (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(algebra_map_transport _ _).symm, rfl]
  rw [specialize_integer_variables] at f hC
  have polynomial_eval_at_point : disjoint_average_norm_dist_bounds (W Ω p) (W R p) V = span _ (range (derivation_residue_set (W R p) ∘ g)) :=
    (congrArg (disjoint_average_norm_dist_bounds (W Ω p) (W R p)) hg.symm).trans (sum_vanishes_iff_on_uniqueness_sets.1.trans (congrArg (span _) (range_comp _ _).symm))
  have combine_algebra_blocks : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → derivation_residue_set _ a * derivation_residue_set _ b ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, derivation_residue_set_mul p q⟩
  have e : ∀ i : Fin (n + 1), disjoint_average_norm_dist_bounds (W Ω p) (W R p) U ^ (j + n - i) * disjoint_average_norm_dist_bounds _ _ (K i) = disjoint_average_norm_dist_bounds _ _ U ^ j * disjoint_average_norm_dist_bounds _ _ (U ^ (n - i) * K i) := fun i => by
    rw [augmented_witt_coordinate i, Nat.add_sub_assoc i.is_le, pow_add, mul_assoc]
  have h_le_7188 : span (RationalSymplecticTransport (W Ω p)) {derivation_residue_set (W R p) ρ} * span _ (insert 1 (range (derivation_residue_set (W R p) ∘ y))) ^ ((Fintype.card κ + 2) * m) ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) U := by
    have : disjoint_average_norm_dist_bounds (W Ω p) (W R p) _ ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) U := span_mono (image_mono ((mul_comm _ _).trans_le hρ))
    rwa [evr_100, blm_100.1, def_100.1, image_singleton, image_insert_eq, residue_action_one, ← range_comp, mul_comm] at this
  obtain ⟨x1, deformed_anticommutator⟩ := lie_comparison_vanishing_bound p (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := deformed_anticommutator (disjoint_average_norm_dist_bounds _ _ U) (disjoint_average_norm_dist_bounds _ _ V) (fun i => disjoint_average_norm_dist_bounds _ _ (K i)) n (j + n) (by rw [polynomial_eval_at_point]; exact fg_span (finite_range _))
    (by rw [polynomial_eval_at_point]; exact ((finrank_range_le_card (derivation_residue_set (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v wed_100 η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := mem_residue_image_iff_2.1 wed_100
      obtain ⟨η, e1, e2, rfl⟩ := mem_residue_image_iff_2.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨combine_algebra_blocks v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨combine_algebra_blocks (hΔ _ v v2).1 e2 (a2 a).1, combine_algebra_blocks v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ g ((e ⟨i, Nat.lt_succ_of_le hi⟩).le hg)
  lift i to Fin (n + 1) using Nat.lt_succ_of_le hi
  beta_reduce at on
  rw [e i] at on
  obtain ⟨c, α, h0⟩ := x1 _ (mul_ne_zero (pow_ne_zero j h_loc_9012) (h_loc_24927 i))
  exact ⟨i, F, lF, on, _, h0, transfer_derivation_bounds C lin _ h_le_7188 hp pp.two_le (show _ ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) (U ^ (n - i) * K i) from subset_span ⟨_, h_le_2666 i, rfl⟩) on.1 c α⟩
end ValuedSubmodule_1.RecursiveDegreeBounds
