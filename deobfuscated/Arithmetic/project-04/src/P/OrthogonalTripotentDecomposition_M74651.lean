import P.TrdegOfIndependentCoordinatePolynomial_M86379
set_option autoImplicit false

namespace ValuedFieldExtensions_3.valuation_tuple_relation.ValuedSubspaces_1
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule
noncomputable section
section
variable {K L : Type} [Field K] [Field L] (α : K →+* L)
theorem preimage_embedding_add (a b : L) : preimage_of_embedding α (a + b) = preimage_of_embedding α a + preimage_of_embedding α b := by
  letI := α.toAlgebra
  exact (Algebra.trace K L).map_add a b
theorem preimage_mul_image_left (c : K) (a : L) : preimage_of_embedding α (α c * a) = c * preimage_of_embedding α a := by
  letI := α.toAlgebra
  exact (congrArg (Algebra.trace K L) (Algebra.smul_def c a).symm).trans ((Algebra.trace K L).map_smul c a)
theorem preimage_embedding_residue_set {W : CompatibleLieCongruences 𝕜} (r : CompatibleValuationFamily W) [Algebra 𝕜 K] [BoundedProductRing 𝕜 K] [Algebra 𝕜 L] [BoundedProductRing 𝕜 L]
    (c : ∀ q, α (algebraMap 𝕜 K q) = algebraMap 𝕜 L q) {g : L} (h : preimage_of_embedding α g ≠ 0) : ∀ᶠ p in InseparableResidueComparison, ∃ β, pair_indexed_matrix (W K p) (W L p) α β ∧
    ∀ a ∈ W L p, preimage_of_embedding α a ∈ W K p ∧ preimage_of_embedding β (derivation_residue_set _ a) = derivation_residue_set _ (preimage_of_embedding α a) := by
  letI := α.toAlgebra
  haveI : IsScalarTower 𝕜 K L := .of_algebraMap_eq fun q => (c q).symm
  have fd : FiniteDimensional K L := by
    by_contra n
    exact h (LinearMap.congr_fun (Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => n (Module.Finite.of_basis b)) g)
  filter_upwards [(valuation_lifting_condition_holds_1 W r K L).1 fd, r.map K L ⟨α, c⟩] with p h1 h2
  obtain ⟨β, e⟩ := exists_compatible_residue_map α h2
  exact ⟨β, e, (@h1 ⟨β, e⟩).2⟩
end

variable (W : CompatibleLieCongruences 𝕜) {ν : NormalizedWeightCoordinates} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra 𝕜 Ω] [Algebra 𝕜 Y] [Algebra 𝕜 R]
  [Algebra Ω R] [Algebra Y R] (S : HeightGrowthBounds ν Ω Y R)
structure ReductionCompatible (p : ℕ) [LocalAutomorphismCompatibility (W Ω p) (W R p)] (S' : HeightGrowthBounds ν (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W Y p)) (RationalSymplecticTransport (W R p))) : Prop where
  y : S'.y = derivation_residue_set _ ∘ S.y
  x : S'.x = derivation_residue_set _ ∘ S.x
  φ : ∀ a, S'.φ (derivation_residue_set _ a) = derivation_residue_set _ (S.φ a)
  lam : S'.lam = derivation_residue_set _ S.lam ∧ derivation_residue_set (W R p) S.lam ≠ 0
  τ : ∀ g ∈ W R p, S'.τ (derivation_residue_set _ g) = derivation_residue_set _ (S.τ g)
variable (ν Ω Y R) in
abbrev OrthogonalTripotentDecomposition := ∀ (p : ℕ) [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Y p) (W R p)], HeightGrowthBounds ν (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W Y p)) (RationalSymplecticTransport (W R p)) →
  Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p))
def G (U : Submodule Ω R) (f : OrthogonalTripotentDecomposition W ν Ω Y R) : Prop :=
  U.FG ∧ ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Y p) (W R p)] S', ReductionCompatible W S p S' → f p S' = disjoint_average_norm_dist_bounds _ _ U
variable {W S} {U U' : Submodule Ω R} {f f' : OrthogonalTripotentDecomposition W ν Ω Y R}
theorem G.le (h : G W S U f) (h' : G W S U' f') (l : U ≤ U') :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Y p) (W R p)] S', ReductionCompatible W S p S' → f p S' ≤ f' p S' := by
  filter_upwards [h.2, h'.2] with p a b _ _ S' d
  rw [a S' d, b S' d]; exact average_norm_bound_mono l
variable [BoundedProductRing 𝕜 Ω] [BoundedProductRing 𝕜 R] [IsScalarTower 𝕜 Ω R] (exists_map_of_projective_relations : prime_power_window_extension_condition 𝕜) (r : CompatibleValuationFamily W)
include exists_map_of_projective_relations r
theorem span_residue_generators {s : Set R} (n : s.Finite)
    (h : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] [LocalAutomorphismCompatibility (W Y p) (W R p)] S', ReductionCompatible W S p S' → f p S' = span _ (derivation_residue_set _ '' s)) : G W S (span Ω s) f := by
  refine ⟨fg_span n, ?_⟩
  filter_upwards [h, (exists_map_of_projective_relations W r Ω R).2.2.1 s n] with p a b _ _ S' d
  rw [a S' d, b.1]
theorem scaled_polynomial_eq_linear_factor_product (h : G W S U f) (h' : G W S U' f') : G W S (U * U') fun p _ _ S' => f p S' * f' p S' := by
  refine ⟨h.1.mul h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((exists_map_of_projective_relations W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.1]
theorem compatible_family_sup (h : G W S U f) (h' : G W S U' f') : G W S (U ⊔ U') fun p _ _ S' => f p S' ⊔ f' p S' := by
  refine ⟨h.1.sup h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((exists_map_of_projective_relations W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.2.1]
theorem compatible_pow (h : G W S U f) (n : ℕ) : G W S (U ^ n) fun p _ _ S' => f p S' ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_span]
    exact span_residue_generators exists_map_of_projective_relations r (Set.finite_singleton 1) (.of_forall fun p _ _ S' _ => by rw [pow_zero, one_eq_span, Set.image_singleton, residue_action_one])
  | succ n ih => simpa only [pow_succ] using scaled_polynomial_eq_linear_factor_product exists_map_of_projective_relations r ih h
theorem modular_measure_estimate_step (h : G W S U f) (a : ℕ) : G W S (U.map (S.T a)) fun p _ _ S' => (f p S').map (S'.T a) := by
  obtain ⟨s, n, rfl⟩ := fg_def.1 h.1
  rw [map_span]
  refine span_residue_generators exists_map_of_projective_relations r (n.image _) ?_
  filter_upwards [h.2, (exists_map_of_projective_relations W r Ω R).2.2.1 s n, (eventually_all_finite n).2 fun g _ => r.mem R g] with p b c m _ _ S' d
  rw [b S' d, c.1, map_span, Set.image_image, Set.image_image]
  refine congrArg _ (Set.image_congr fun g k => ?_)
  have i := inv_mem_of_residue_ne_zero_1 d.lam.2
  show S'.τ (S'.lam⁻¹ ^ a * derivation_residue_set _ g) = derivation_residue_set _ (S.τ (S.lam⁻¹ ^ a * g))
  rw [d.lam.1, ← residue_inv_mul d.lam.2, ← residue_pow_1 i, ← derivation_residue_set_mul (pow_mem i a) (m g k), d.τ _ (mul_mem (pow_mem i a) (m g k))]
variable (S)
theorem compatible_family_self : G W S S.V fun _ _ _ S' => S'.V :=
  span_residue_generators exists_map_of_projective_relations r (Set.finite_range _) (.of_forall fun p _ _ S' d => by rw [HeightGrowthBounds.V, d.x, Set.range_comp])
theorem power_generator_condition (n : ℕ) : G W S (S.V ^ n) fun _ _ _ S' => S'.V ^ n := compatible_pow exists_map_of_projective_relations r (compatible_family_self S exists_map_of_projective_relations r) n
theorem compatible_projection : G W S S.P fun _ _ _ S' => S'.P :=
  span_residue_generators exists_map_of_projective_relations r ((Set.finite_range _).insert 1) (.of_forall fun p _ _ S' d => by
    rw [HeightGrowthBounds.P, d.y, Set.image_insert_eq, residue_action_one, ← Set.range_comp]
    exact congrArg (fun u => span _ (insert 1 (Set.range u))) (funext fun i => algebra_map_transport _))
theorem compatible_extension_submodule : G W S S.extension_submodule_1 fun _ _ _ S' => S'.extension_submodule_1 := by
  refine span_residue_generators exists_map_of_projective_relations r (Set.finite_range _) ?_
  filter_upwards [eventually_all.2 fun i => r.mem R (S.φ (S.x i))] with p m _ _ S' d
  rw [HeightGrowthBounds.extension_submodule_1, ← Set.range_comp]
  refine congrArg (fun u => span _ (Set.range u)) (funext fun i => ?_)
  rw [d.x, d.lam.1, Function.comp_apply, Function.comp_apply, d.φ, derivation_residue_set_mul (mem_of_residue_ne_zero d.lam.2) (m i)]
theorem indexed_generator_condition (n : ℕ) : ∀ a, G W S (S.E n a) fun _ _ _ S' => S'.E n a := by
  induction n with
  | zero => exact fun a => power_generator_condition S exists_map_of_projective_relations r _
  | succ n ih => exact fun a => compatible_family_sup exists_map_of_projective_relations r (power_generator_condition S exists_map_of_projective_relations r _) (modular_measure_estimate_step exists_map_of_projective_relations r (ih _) a)

end
end ValuedFieldExtensions_3.valuation_tuple_relation.ValuedSubspaces_1
namespace ValuedFieldExtensions_3.valuation_tuple_relation
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open ValuedSubspaces_1 Filter Submodule
theorem eventually_mem_span_over_subring (exists_map_of_projective_relations : prime_power_window_extension_condition 𝕜) : local_coordinate_bound_of_large_subset 𝕜 := fun W r ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S ok transform_polynomial_pair => by
  haveI := bounded_product_ring_rat (𝕜 := 𝕜)
  obtain ⟨t₁, t₂, t₃⟩ := ok.tow
  haveI : IsScalarTower 𝕜 Ω R := .of_algebraMap_eq fun q => by
    rw [IsScalarTower.algebraMap_apply 𝕜 Y R, IsScalarTower.algebraMap_apply 𝕜 Ω Y, ← IsScalarTower.algebraMap_apply Ω Y R]
  obtain ⟨⟨D₁, f₁⟩, ⟨D₂, f₂⟩, D, f₃, eventually_eq_of_equal_invariants, hτ⟩ := ok.fr
  obtain ⟨g₀, symmetric_shear_conjugation⟩ : ∃ g, S.τ g ≠ 0 := by_contra fun k => ok.cont_diff_and_polynomial_of_linear_generators.2.1 (LinearMap.ext fun g => by_contra fun z => k ⟨g, z⟩)
  obtain ⟨Δ, d1, d2, d3⟩ := transform_polynomial_pair.del
  have fd : FiniteDimensional Y R := ⟨fg_def.2 ⟨_, Set.finite_range _, ok.bas.2.1⟩⟩
  have V := power_generator_condition S exists_map_of_projective_relations r
  have c := Set.finite_le_nat ν.c
  filter_upwards [(valuation_lifting_condition_holds_1 W r Ω Ω).2 _ _ _ f₁, (valuation_lifting_condition_holds_1 W r Y Y).2 _ _ _ f₂, (valuation_lifting_condition_holds_1 W r R R).2 _ _ _ f₃,
    preimage_embedding_residue_set (S.φ : R →+* R) r (S.φ.restrictScalars 𝕜).commutes (hτ g₀ ▸ symmetric_shear_conjugation),
    eventually_residue_ne_zero_1 r eventually_eq_of_equal_invariants, eventually_residue_ne_zero_1 r ok.cont_diff_and_polynomial_of_linear_generators.1, eventually_residue_ne_zero_1 r symmetric_shear_conjugation, r.mem R g₀, eventually_residue_ne_zero_1 r d2, eventually_all.2 fun b => r.mem R (S.φ (S.z b)),
    (exists_map_of_projective_relations W r 𝕜 R).2.2.1 _ (Set.finite_range S.x), (exists_map_of_projective_relations W r Ω Y).2.2.1 _ (Set.finite_range S.y),
    (exists_map_of_projective_relations W r Y R).2.2.1 _ (Set.finite_range S.m), r.ind Y R _ _ ok.bas.1, (valuation_lifting_condition_holds_1 W r Y R).1 fd, (V ν.d).2,
    (V _).le (scaled_polynomial_eq_linear_factor_product exists_map_of_projective_relations r (compatible_projection S exists_map_of_projective_relations r) (V _)) ok.int.1,
    (eventually_all_finite c).2 fun j _ => (V j).2.and (compatible_pow exists_map_of_projective_relations r (compatible_projection S exists_map_of_projective_relations r) j).2,
    (compatible_extension_submodule S exists_map_of_projective_relations r).le (V _) ok.cont_diff_and_polynomial_of_linear_generators.2.2.1, (V _).le (scaled_polynomial_eq_linear_factor_product exists_map_of_projective_relations r (compatible_extension_submodule S exists_map_of_projective_relations r) (V _)) ok.cont_diff_and_polynomial_of_linear_generators.2.2.2,
    (eventually_all_finite c).2 fun j k => (modular_measure_estimate_step exists_map_of_projective_relations r (scaled_polynomial_eq_linear_factor_product exists_map_of_projective_relations r (V _) (indexed_generator_condition S exists_map_of_projective_relations r n a)) _).le
      (scaled_polynomial_eq_linear_factor_product exists_map_of_projective_relations r (V j) (indexed_generator_condition S exists_map_of_projective_relations r n a)) (transform_polynomial_pair.trace_span_of_paired_scalars j k), (V e).2, (V (e + a - (ν.κ + 1))).2, (indexed_generator_condition S exists_map_of_projective_relations r n a).2]
    with p h1 h2 h3 h4 galois_indexed_integer ul invariant_form_functional scaled_observable_preserves_invariant_tensors h_arg_1148 prime_ideal_matrix_lift shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison v1 v2 v3 le_mul_pow_succ_of_div_le integer_height_one_prime v6 h_le_5573 h_loc_2371 h_loc_5733 _ _ _ _ _ _
  obtain ⟨β, evr_100, blm_100⟩ := h4
  obtain ⟨D', f', d'⟩ := h3
  have cm : ∀ x, β (algebraMap (RationalSymplecticTransport (W Ω p)) _ x) = algebraMap _ _ x := fun x => by
    obtain ⟨x, -, rfl⟩ := exists_bounded_representative_2 x
    rw [algebra_map_transport, evr_100.2]; exact congrArg _ (S.φ.commutes x)
  let S' : HeightGrowthBounds ν (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W Y p)) (RationalSymplecticTransport (W R p)) := ⟨derivation_residue_set _ ∘ S.t, derivation_residue_set _ ∘ S.y, derivation_residue_set _ ∘ S.x, derivation_residue_set _ ∘ S.m, ⟨β, cm⟩, derivation_residue_set _ S.lam,
    ⟨⟨fun g => preimage_of_embedding β (g / derivation_residue_set _ (exists_section_derivative_matrix D (S.φ ∘ S.z))), fun x y => by rw [add_div, preimage_embedding_add]⟩, fun x g => by
      show preimage_of_embedding β (x • g / _) = x • preimage_of_embedding β (g / _)
      rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← preimage_mul_image_left, cm]⟩⟩
  have d : ReductionCompatible W S p S' := ⟨rfl, rfl, evr_100.2, ⟨rfl, ul⟩, fun g m => by
    show preimage_of_embedding β (_ / _) = _
    rw [hτ, div_eq_mul_inv, div_eq_mul_inv, ← residue_inv_mul galois_indexed_integer, ← derivation_residue_set_mul m (inv_mem_of_residue_ne_zero_1 galois_indexed_integer), (blm_100 _ (mul_mem m (inv_mem_of_residue_ne_zero_1 galois_indexed_integer))).2]⟩
  have e2 : Sum.elim (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W Y p)) ∘ S'.t) S'.y = derivation_residue_set _ ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y :=
    funext fun i => by cases i; exacts [algebra_map_transport _, rfl]
  have spe_100 : S'.z = derivation_residue_set _ ∘ S.z := by rw [HeightGrowthBounds.z, e2]; exact funext fun i => algebra_map_transport _
  have h_loc_17283 : exists_section_derivative_matrix D' (S'.φ ∘ S'.z) = derivation_residue_set _ (exists_section_derivative_matrix D (S.φ ∘ S.z)) := by
    rw [exists_section_derivative_matrix, exists_section_derivative_matrix, residue_det (Matrix.of fun i j => D i ((S.φ ∘ S.z) j)) fun i j => (d' i _ (prime_ideal_matrix_lift j)).1, spe_100]
    exact congrArg Matrix.det (Matrix.ext fun i j => (congrArg (D' i) (d.φ _)).trans (d' i _ (prime_ideal_matrix_lift j)).2)
  have affine_lie_morphism_of_torsion_fixed := fun U x => ((exists_map_of_projective_relations W r Ω R).2.1 p U x).1
  refine ⟨S', ⟨⟨tower_1 ok.tow.1, tower_1 ok.tow.2.1, tower_1 ok.tow.2.2⟩, ok.two, ⟨h1.imp fun _ h => h.1, ?_, D', ?_, ?_, fun g => ?_⟩, ?_, ?_,
    ⟨scaled_product_le_scaled_sq, ?_, fun l => ?_⟩, ⟨v2 S' d, fun j k g m => ?_⟩, ul, fun z => invariant_form_functional ?_, le_mul_pow_succ_of_div_le S' d, integer_height_one_prime S' d⟩,
    ⟨transform_polynomial_pair.le, fun j k => v6 j k S' d, derivation_residue_set _ Δ, ?_, h_arg_1148, fun g m => ?_⟩, rfl, rfl, rfl, h_loc_5733 S' d⟩
  · rw [e2]; exact h2.imp fun _ h => h.1
  · rw [spe_100]; exact f'
  · rw [h_loc_17283]; exact galois_indexed_integer
  · rw [h_loc_17283]; rfl
  · rw [d.x, Set.range_comp (derivation_residue_set _), ← shifted_commutator_sandwich_eq_zero.1]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [← residue_action_one]; exact derivation_residue_mem (ok.lin (.inl rfl))
    · rw [d.y, Function.comp_apply, Function.comp_apply, algebra_map_transport]; exact derivation_residue_mem (ok.lin (.inr ⟨i, rfl⟩))
  · rw [d.y, Set.range_comp]; exact mul_106.2 ok.top
  · show span _ (Set.range (derivation_residue_set _ ∘ S.m)) = ⊤
    rw [Set.range_comp, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1, ok.bas.2.1, image_top_eq_power]
  · exact (v1 S' d).ge (derivation_residue_mem (ok.bas.2.2 l))
  · obtain ⟨g, m1, dot_product_singleton_words, rfl⟩ := affine_lie_morphism_of_torsion_fixed _ _ (((v3 j k).1 S' d).le m)
    rw [(connected_invariant_open_comparison.2 g dot_product_singleton_words).2, algebra_map_transport]
    exact ((v3 j k).2 S' d).ge (derivation_residue_mem (ok.int.2 j k g m1))
  · rw [← d.τ _ scaled_observable_preserves_invariant_tensors, z, LinearMap.zero_apply]
  · exact (h_le_5573 S' d).ge (derivation_residue_mem d1)
  · obtain ⟨g, m1, dot_product_singleton_words, rfl⟩ := affine_lie_morphism_of_torsion_fixed _ _ ((h_loc_5733 S' d).le m)
    rw [← derivation_residue_set_mul (mem_of_residue_ne_zero h_arg_1148) dot_product_singleton_words]
    exact (h_loc_2371 S' d).ge (derivation_residue_mem (d3 g m1))
end ValuedFieldExtensions_3.valuation_tuple_relation
