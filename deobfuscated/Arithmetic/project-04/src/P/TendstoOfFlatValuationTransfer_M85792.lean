import P.ExistsUniformBoundOfSmallSqIntegral_M84923
import P.TendstoOfFlatValuationTransfer_M67468
import P.LieComparisonVanishingBound_M81222

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FilteredSubspace.V
open ValuedFieldExtensions_6 Submodule Set Filter UniformBounds_1 UniformBounds_1.ValuedDifferentialSubspaces
open Fintype (card)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds valuation_extension_condition_holds_3)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (mem_residue_image_iff_2 derivation_residue_set_mul residue_prod)
open ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension (algebra_map_transport map_finset_prod eventually_map_pow_mul eventually_prime fg_prod_submodule residue_action_one)
open DynamicalSetting_1 (base_field)
open ValuedSubmodule_1.RecursiveDegreeBounds (nz average_norm_pow_le etale_solution_span_pow)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [Algebra Ω L] [Algebra base_field L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def determinant_product_equations (W : CompatibleLieCongruences base_field) (t : τ → Ω) (y : κ → R) (s r : ℕ) (P : ∀ p [LocalAutomorphismCompatibility (W Ω p) (W R p)], (RationalSymplecticTransport (W R p) →+ RationalSymplecticTransport (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] C j, CartierOperatorData p (derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = s * j + (r + 1) → P p C j
def SubspaceDivisorData (W : CompatibleLieCongruences base_field) (t : τ → Ω) (y : κ → R) (s r a : ℕ) (U H V : Submodule Ω R) : Prop :=
  determinant_product_equations W t y s r fun p _ C j => ∀ g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) U ^ (a * j) * disjoint_average_norm_dist_bounds _ _ H, C g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V
variable {W : CompatibleLieCongruences base_field} {ι : I → R →ₐ[Ω] L} [IsScalarTower base_field Ω R] [IsScalarTower base_field Ω L] [BoundedProductRing base_field Ω] [BoundedProductRing base_field R] [BoundedProductRing base_field L] {t : τ → Ω} {y : κ → R}
theorem vanishing_of_monomial_relations (lim : paired_orbit_test_and_nontriviality) (hW : CompatibleValuationFamily W) {D₀ D₁} {D : κ → Derivation Ω R R} (f₀ : OrthogonalTripotentDecomposition (k := base_field) t D₀) (f₁ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (rel : ∀ O, DualDerivationBasis Ω O → ∀ m g γ, EtaleSolution D₁ O m g γ ↔ EtaleSolution D O m g γ) {s r a : ℕ} (s0 : 0 < s) {U H : Submodule Ω R} (fU : U.FG) (bounded_degree_functions : H.FG) (h_loc_318 : U ≤ ThetaAdditionLaw D s)
    (pairing_degree_bound_1 : H ≤ ThetaAdditionLaw D ((r + 1) * a + 1)) : SubspaceDivisorData W t y s r a U H (ThetaAdditionLaw D (a + 1)) := by
  obtain ⟨v, subspace_discrepancy, rfl⟩ := fg_def.1 fU
  obtain ⟨h, exists_support_pairing, rfl⟩ := fg_def.1 bounded_degree_functions
  have rational_box_approximation_of_coordinates := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := base_field) rational_box_approximation_of_coordinates).pow n
  have f2 := (fg_span (R := base_field) subspace_discrepancy).pow a
  obtain ⟨M, -, g_of_lefschetz_and_symmetric_operators, -, hM⟩ := lim W hW R (τ ⊕ κ) _ s (r + 1) _ _ s0 ((f1 (card τ * s)).mul f2) ((f1 (card τ * (r + 1))).mul (fg_span exists_support_pairing)) D₁ f₁
  have valuation_matrix_subring : ∀ g ∈ M, g ∈ ThetaAdditionLaw D (a + 1) := fun g hg => mem_theta_addition_law_iff.2 fun O o => (rel O o _ _ _).1 (by
    have o' : DualDerivationBasis base_field O := o.exists_prime_le_of_derivative_det_not_mem
    have := hM O o' a 1 one_ne_zero (.inr (by
      rw [map_one, one_pow, one_pow]
      exact ⟨etale_solution_of_mem_span_pow_mul t o'.2 o.2 _ _ fun x hx => (rel O o _ _ _).2 (mem_theta_addition_law_iff.1 (h_loc_318 (subset_span hx)) O o),
        etale_solution_span_pow t o'.2 o.2 _ fun x hx => (rel O o _ _ _).2 (mem_theta_addition_law_iff.1 (pairing_degree_bound_1 (subset_span hx)) O o)⟩)) g hg
    rwa [map_one] at this)
  unfold SubspaceDivisorData determinant_product_equations
  unfold ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 at g_of_lefschetz_and_symmetric_operators
  filter_upwards [g_of_lefschetz_and_symmetric_operators, (exists_map_of_projective_relations W hW base_field R).1, (exists_map_of_projective_relations W hW base_field Ω).1, (valuation_lifting_condition_holds_1 W hW Ω R).2 τ t D₀ (exists_fraction_of_adjoin_eq f₀), eventually_prime, ((exists_map_of_projective_relations W hW base_field R).2.2.2 _ _ (f1 (card τ * s)) f2).1,
    ((exists_map_of_projective_relations W hW base_field R).2.2.2 _ _ (f1 (card τ * (r + 1))) (fg_span exists_support_pairing)).1, eventually_map_pow_mul exists_map_of_projective_relations hW base_field rational_box_approximation_of_coordinates (card τ * s), eventually_map_pow_mul exists_map_of_projective_relations hW base_field rational_box_approximation_of_coordinates (card τ * (r + 1)),
    eventually_map_pow_mul exists_map_of_projective_relations hW base_field subspace_discrepancy a, (exists_map_of_projective_relations W hW base_field R).2.2.1 _ exists_support_pairing, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ subspace_discrepancy, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ exists_support_pairing] with p g_of_lefschetz_and_symmetric_operators def_101 ist_100 f2 hp evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := def_101
  obtain ⟨⟨_⟩, -⟩ := ist_100
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := valuation_extension_condition_holds_3 p _ _ τ _ E hp f2
  have e1 : derivation_residue_set (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set _ ∘ t)) := by
    rw [image_insert_eq, residue_action_one, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebra_map_transport _ _).symm)
  rw [c1.1, c2.1] at hg
  refine UniformBounds_1.GeneratedSubfields.cartier_bound_of_finite_generators (k := RationalSymplecticTransport (W base_field p)) p C hC.lin (derivation_residue_set _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := g_of_lefschetz_and_symmetric_operators C hC j (r + 1) (Finset.mem_singleton_self _) hj x (by
    rw [evr_100.1, blm_100.1, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1.1, valuation_aeval_eq_one_map, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', valuation_matrix_subring x' hx', e⟩
theorem eventually_residue_span_bound (hW : CompatibleValuationFamily W) (t : τ → Ω) {M 𝒦 B : Submodule base_field L} (weighted_polynomial_value : M.FG) (h_arg_1970 : 𝒦.FG) (hB : B = span base_field (insert 1 (range (algebraMap Ω L ∘ t)))) (s q r a : ℕ) :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W base_field p) (W L p)] [LocalAutomorphismCompatibility (W Ω p) (W L p)] j, p = s * j + (r + 1) → disjoint_average_norm_dist_bounds (W base_field p) (W L p) (M ^ a * B ^ (q * s)) ^ j * disjoint_average_norm_dist_bounds _ _ (𝒦 * B ^ (q * r)) =
      span (RationalSymplecticTransport (W base_field p)) (insert 1 (range (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p)) ∘ derivation_residue_set _ ∘ t))) ^ (q * (p - 1)) * (disjoint_average_norm_dist_bounds _ _ M ^ (a * j) * disjoint_average_norm_dist_bounds _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have spec_sup_to_inverse : B.FG := hB ▸ fg_span f
  filter_upwards [((exists_map_of_projective_relations W hW base_field L).2.2.2 _ _ (weighted_polynomial_value.pow a) (spec_sup_to_inverse.pow (q * s))).1, ((exists_map_of_projective_relations W hW base_field L).2.2.2 _ _ h_arg_1970 (spec_sup_to_inverse.pow (q * r))).1, average_distance_pow hW weighted_polynomial_value a, average_distance_pow hW spec_sup_to_inverse (q * s),
    average_distance_pow hW spec_sup_to_inverse (q * r), (exists_map_of_projective_relations W hW base_field L).2.2.1 _ f] with p a1 a2 evr_100 blm_100 def_100 c _ _ j hp
  have e1 : p - 1 = s * j + r := Nat.sub_eq_of_eq_add hp
  have spe_100 : disjoint_average_norm_dist_bounds (W base_field p) (W L p) B = span (RationalSymplecticTransport (W base_field p)) (insert 1 (range (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p)) ∘ derivation_residue_set _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, residue_action_one, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (algebra_map_transport _ _).symm)
  rw [e1, a1.1, a2.1, evr_100, blm_100, def_100, spe_100]
  exact scaled_matrix_intertwining _ _ _ _ _ _ _ _
theorem tendsto_of_flat_valuation_transfer (uniform_valuation_descent_condition : valuation_descent_condition_21) (lim : paired_orbit_test_and_nontriviality) (hW : CompatibleValuationFamily W) {D₀ D₁ D₂} (f₀ : OrthogonalTripotentDecomposition (k := base_field) t D₀) (f₁ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : OrthogonalTripotentDecomposition (k := base_field) (Z t y ι) D₂) (un : ∀ D, OrthogonalTripotentDecomposition (k := base_field) (Z t y ι) D → D = D₂) {U K V : Submodule Ω R} {M 𝒦 : Submodule base_field L} (fU : U.FG) (complex_function_space : K.FG) (definable_iterate_growth_bounds : V.FG)
    (weighted_polynomial_value : M.FG) (h_arg_1970 : 𝒦.FG) {s r a c l : ℕ} (s0 : 0 < s) {b : Fin l → Ω} (hb : range t ⊆ range b) (cl : SubspaceDivisorData W t y s r a U K V) (h_arg_12044 : span Ω (𝒦 : Set L) = pm ι K)
    (h_arg_7597 : ∀ g ∈ 𝒦, Num_100 base_field t y ι ((r + 1) * a + 1) c b g) (hM : ∀ g ∈ M, Num_100 base_field t y ι s ((card τ + 1) * s) b g ∧ g ∈ pm ι U) : ∃ M' : Submodule base_field L, M'.FG ∧
      (∀ g ∈ M', Num_100 base_field t y ι (a + 1) ((card τ + 1) * (a + 1)) b g ∧ g ∈ pm ι V) ∧ determinant_product_equations W t y s r fun p _ C j => ∀ G : Set R, (∀ g ∈ G, g ∈ W R p) →
        ∀ F ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, matrix_row_condition p (derivation_residue_set _ ∘ y) C (span _ (derivation_residue_set (W R p) '' G) ^ (a * j) * disjoint_average_norm_dist_bounds _ _ K) F → finite_index_span_condition W ι p G M → finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p F) M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span base_field (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have spec_sup_to_inverse : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := eventually_residue_span_bound hW t weighted_polynomial_value h_arg_1970 hB s (card τ) r a
  have cr := operator_relations_of_anticommutation uniform_valuation_descent_condition hW f₀ f₁ f₂
  obtain ⟨M', h_loc_12734, h_arg_8976, exi_136, val⟩ := lim W hW L _ (Z t y ι) s (r + 1) _ _ s0 ((weighted_polynomial_value.pow a).mul (spec_sup_to_inverse.pow (card τ * s))) (h_arg_1970.mul (spec_sup_to_inverse.pow (card τ * r))) D₂ f₂
  unfold SubspaceDivisorData determinant_product_equations at cl
  unfold determinant_product_equations
  have h_loc_318 := exi_136 Ω (pm ι V) (fg_prod_submodule Finset.univ fun i => definable_iterate_growth_bounds.map (ι i).toLinearMap) (by
    unfold ValuedFieldExtensions_3.valuation_tuple_relation.Num_100
    filter_upwards [exists_local_automorphism_compatibility Ω R L hW, hom ι hW, cr, ke, cl, eventually_exists_residue_embeddings ι hW definable_iterate_growth_bounds, eventually_exists_residue_embeddings ι hW fU, eventually_exists_residue_embeddings ι hW complex_function_space, symplectic_transport_compatible Ω hW h_arg_1970] with p o hm cr ke cl bV h_loc_2271 augmented_witt_coordinate uniform_arithmetic_bounds _ C' hC' j r' hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    rw [Finset.mem_singleton.1 hr] at hp
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W L p)
    have u := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (exists_quartic_duplication_matrix ι' (derivation_residue_set _ ∘ t) (M := disjoint_average_norm_dist_bounds (W base_field p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := mem_residue_image_iff_2.1 x
        exact mem_residue_image_iff_2.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (h_loc_2271 ι' h).le) (Eq.trans uniform_arithmetic_bounds (by rw [h_arg_12044]; exact augmented_witt_coordinate ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := mem_residue_image_iff_2.1 ((bV ι' h).ge u)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', h_loc_12734, fun g hg => ⟨fun D specialize_bivariate_coeffs_2 O bounded_complexity_of_uniform_implication => ?_, h_loc_318 hg⟩, ?_⟩
  · rw [un D specialize_bivariate_coeffs_2]
    refine cont_diff_and_polynomial_of_linear_generators bounded_complexity_of_uniform_implication.2 (b := algebraMap Ω L ∘ b) ?_ hB s0 (fun g x => (hM g x).1 D₂ f₂ O bounded_complexity_of_uniform_implication) (fun g x => h_arg_7597 g x D₂ f₂ O bounded_complexity_of_uniform_implication) fun β exi_122 h => val O bounded_complexity_of_uniform_implication a β exi_122 h g hg
    rw [range_comp, range_comp]
    exact image_mono hb
  · unfold ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 at h_arg_8976
    filter_upwards [exists_local_automorphism_compatibility Ω R L hW, hom ι hW, cr, ke, eventually_exists_residue_embeddings ι hW complex_function_space, symplectic_transport_compatible Ω hW h_arg_1970, h_arg_8976] with p o hm cr ke augmented_witt_coordinate uniform_arithmetic_bounds exists_congruent_lift_of_small_coordinates _ C j hC hp G hG F lF on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F := hT.trans (residue_set_embedding_bound h h' lF)
    have h_loc_16674 := span_products_eq_prod_span ι' (derivation_residue_set (W R p)) (fun g => derivation_residue_set (W L p) (∏ i, ι i (g i))) (G := G) fun g q =>
      (residue_prod _ fun i => h' i _ (hG _ (q i))).trans (Finset.prod_congr rfl fun i _ => (h i _).symm)
    obtain ⟨E, hE⟩ : ∃ E, E = span (RationalSymplecticTransport (W Ω p)) (derivation_residue_set (W R p) '' G) := ⟨_, rfl⟩
    rw [← hE] at on h_loc_16674
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ disjoint_average_norm_dist_bounds (W base_field p) (W L p) M, span (RationalSymplecticTransport (W Ω p)) (M₀ : Set (RationalSymplecticTransport (W L p))) = pm ι' E :=
      ⟨(pm ι' E).restrictScalars _ ⊓ disjoint_average_norm_dist_bounds _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' E) h_loc_16674.symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (a * j) * disjoint_average_norm_dist_bounds _ _ 𝒦) on.2 (by rw [span_pow_mul, e₀, uniform_arithmetic_bounds, h_arg_12044, augmented_witt_coordinate ι' h, pm_pow_mul])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), exists_congruent_lift_of_small_coordinates C' hC' j _ (Finset.mem_singleton_self _) hp g
      ((ke j hp).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
theorem projection_sum_smul_eq_self (hW : CompatibleValuationFamily W) {z : Option κ → R} {D₀ D₁ D₃} (f₀ : OrthogonalTripotentDecomposition (k := base_field) t D₀) (f₁ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₃ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) D₃) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG) (definable_iterate_growth_bounds : V.FG) {n s a N J : ℕ}
    (lt : Module.finrank Ω V < n) (complex_function_space : ∀ i ≤ n, K i ≠ ⊥) (ch : ProjectiveKobayashiChain (D₁ <| .inl ·) (U ^ a) K n) {ρ : R} (r : ρ ≠ 0) (s0 : 0 < s) (blo_104 : (card κ + 2) * s ≤ J * a)
    (cl : ∀ i : Fin (n + 1), SubspaceDivisorData W t y s (s * (N + i)) a U (K i) V) : determinant_product_equations W t y s 0 fun p _ C _ => ∀ G ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) U,
      disjoint_average_norm_dist_bounds (W Ω p) (W R p) (span Ω (insert 1 (range z)) ^ J * span Ω {ρ}) ≤ G → ∃ (i : Fin (n + 1)) (j : ℕ), p = s * j + (s * (N + i) + 1) ∧ ∃ F ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V,
        matrix_row_condition p (derivation_residue_set _ ∘ y) C (G ^ (a * j) * disjoint_average_norm_dist_bounds _ _ (K i)) F ∧ ∃ h ≠ 0, ∀ x ∈ insert 1 (range (derivation_residue_set (W R p) ∘ z)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 definable_iterate_growth_bounds
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η h_le_2666 h_le_4011 using fun i : Fin (n + 1) => (Submodule.ne_bot_iff _).1 (complex_function_space i i.is_le)
  have valuation_cutoff_1 := (finite_range z).insert 1
  unfold SubspaceDivisorData determinant_product_equations at cl
  unfold determinant_product_equations
  filter_upwards [eventually_all.2 cl, (exists_map_of_projective_relations W hW base_field Ω).1, (exists_map_of_projective_relations W hW base_field R).1, eventually_prime, (valuation_lifting_condition_holds_1 W hW Ω R).2 τ t D₀ (exists_fraction_of_adjoin_eq f₀), (valuation_lifting_condition_holds_1 W hW R R).2 _ _ D₁ (exists_fraction_of_adjoin_eq f₁),
    (valuation_lifting_condition_holds_1 W hW R R).2 _ _ D₃ (exists_fraction_of_adjoin_eq f₃), (exists_map_of_projective_relations W hW Ω R).2.2.1 _ (finite_range g), map_finset_prod exists_map_of_projective_relations hW (Finset.range a) fun _ => fU, eventually_all.2 fun i => nz hW (h_le_4011 i), nz hW r,
    average_norm_pow_le hW (fg_span (R := Ω) valuation_cutoff_1) (fg_span_singleton ρ) J, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ valuation_cutoff_1, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ (finite_singleton ρ),
    (eventually_ge_atTop ((card κ + 2) * (s * (N + n) + 1))).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop)] with p c1 def_101 ist_100 pp shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection sum_vanishes_iff_on_uniqueness_sets h_loc_2271 h_loc_24927 h_loc_9012 evr_100 blm_100 def_100 eta_100 _ C j hC hp G length_sq_le h_le_7188
  replace c1 := fun i j => c1 i C j hC
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := def_101
  obtain ⟨⟨_⟩, -⟩ := ist_100
  obtain ⟨E₀, g₀, -⟩ := shifted_commutator_sandwich_eq_zero
  obtain ⟨Δ, f, hΔ⟩ := mul_106
  obtain ⟨h_arg_5434, g₃, -⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨C₃, h_loc_13037⟩ := valuation_extension_condition_holds_3 p (RationalSymplecticTransport (W base_field p)) _ _ _ h_arg_5434 pp g₃
  have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W R p)
  have specialize_integer_variables : ∀ y : κ → R, derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set (W Ω p) ∘ t) (derivation_residue_set (W R p) ∘ y) := fun y => funext fun i => by
    rcases i with i | i
    exacts [(algebra_map_transport _ _).symm, rfl]
  rw [specialize_integer_variables] at f hC h_loc_13037
  have polynomial_eval_at_point : disjoint_average_norm_dist_bounds (W Ω p) (W R p) V = span _ (range (derivation_residue_set (W R p) ∘ g)) :=
    (congrArg (disjoint_average_norm_dist_bounds (W Ω p) (W R p)) hg.symm).trans (sum_vanishes_iff_on_uniqueness_sets.1.trans (congrArg (span _) (range_comp _ _).symm))
  have combine_algebra_blocks : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → derivation_residue_set _ a * derivation_residue_set _ b ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, derivation_residue_set_mul p q⟩
  have h_loc_11802 := h_loc_2271
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at h_loc_11802
  rw [evr_100, blm_100.1, def_100.1, image_singleton, image_insert_eq, residue_action_one, ← range_comp] at h_le_7188
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + n ≤ j from Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans eta_100).trans_eq hp)) s0)
  have pi : ∀ i ≤ n, p = s * (j + n - i) + (s * (N + i) + 1) := fun i hi => by
    rw [← add_assoc, ← mul_add, show j + n - i + (N + i) = j + (N + n) by omega]
    exact hp
  obtain ⟨x1, deformed_anticommutator⟩ := ValuedSubmodule_1.GeneratedSubfields.lie_comparison_vanishing_bound p (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := deformed_anticommutator (G ^ a) (disjoint_average_norm_dist_bounds _ _ V) (fun i => disjoint_average_norm_dist_bounds _ _ (K i)) n (j + n) (by rw [polynomial_eval_at_point]; exact fg_span (finite_range _))
    (by rw [polynomial_eval_at_point]; exact ((finrank_range_le_card (derivation_residue_set (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v wed_100 η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := mem_residue_image_iff_2.1 (h_loc_11802.ge (pow_le_pow_left' length_sq_le a wed_100))
      obtain ⟨η, e1, e2, rfl⟩ := mem_residue_image_iff_2.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨combine_algebra_blocks v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨combine_algebra_blocks (hΔ _ v v2).1 e2 (a2 a).1, combine_algebra_blocks v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ _ (pi i hi) g
        (mul_le_mul' ((pow_mul G _ _).ge.trans (pow_le_pow_left' length_sq_le _)) le_rfl hg)
  beta_reduce at on
  rw [← pow_mul] at on
  obtain ⟨_, _, u0⟩ := x1 1 one_ne_zero
  obtain ⟨c, α, h0⟩ := cartier_operator_expansion_relation C lin h_loc_13037.gen u0 (mul_ne_zero (pow_ne_zero (a * (j + n - i)) h_loc_9012) (h_loc_24927 ⟨i, Nat.lt_succ_of_le hi⟩))
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, _, pi i hi, F, lF, on, _, h0, transfer_derivation_bounds C lin _ h_le_7188 (power_basis_integral_bound (pi i hi) ((Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi N)))).trans eta_100) blo_104) (show _ ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) (K i) from subset_span ⟨_, h_le_2666 ⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩) on.1 c α⟩
end UniformPoints_1.FilteredSubspace.V
