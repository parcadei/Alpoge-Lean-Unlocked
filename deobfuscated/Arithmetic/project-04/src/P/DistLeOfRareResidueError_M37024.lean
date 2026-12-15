import P.OneLeLogNormDiscrSum_M38592
set_option autoImplicit false

namespace ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter ValuedFieldExtensions_6 Submodule
noncomputable section
instance bounded_product_ring_rat : BoundedProductRing 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem eventually_prime : ∀ᶠ p in InseparableResidueComparison, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
theorem valuation_filter_ne_bot : InseparableResidueComparison.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) {W' : ValuationSubring K'}
theorem residue_action_one : derivation_residue_set W 1 = 1 := (dif_pos W.one_mem).trans (map_one (IsLocalRing.residue W))
theorem exists_bounded_representative_2 : Function.Surjective (derivation_residue_set W) := fun a => by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := W) a
  exact ⟨b, dif_pos b.2⟩
theorem algebra_map_transport [Algebra K K'] [o : LocalAutomorphismCompatibility W W'] (a : K) : algebraMap (RationalSymplecticTransport W) (RationalSymplecticTransport W') (derivation_residue_set W a) = derivation_residue_set W' (algebraMap K K' a) := o.bounded_rename_monomial_mul_var.2 a
end

variable {W : CompatibleLieCongruences 𝕜} (exists_map_of_projective_relations : prime_power_window_extension_condition 𝕜) (hW : CompatibleValuationFamily W)
include exists_map_of_projective_relations hW
section
variable {K K' τ : Type} [Field K] [Field K'] [Algebra 𝕜 K] [BoundedProductRing 𝕜 K] [Algebra 𝕜 K'] [BoundedProductRing 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
theorem map_finset_prod (s : Finset τ) {U : τ → Submodule K K'} (f : ∀ i, (U i).FG) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)],
    disjoint_average_norm_dist_bounds (W K p) (W K' p) (∏ i ∈ s, U i) = ∏ i ∈ s, disjoint_average_norm_dist_bounds (W K p) (W K' p) (U i) := by
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [(exists_map_of_projective_relations W hW K K').2.2.1 {1} (Set.finite_singleton _)] with p h _
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span, h.1, Set.image_singleton, residue_action_one, one_eq_span]
  | cons i s hi ih =>
    filter_upwards [ih, ((exists_map_of_projective_relations W hW K K').2.2.2 _ _ (f i) (fg_prod_submodule s f)).1] with p a b _
    rw [Finset.prod_cons, Finset.prod_cons, b.1, a]
variable (K) in
theorem eventually_map_pow_mul {s : Set K'} (f : s.Finite) (j : ℕ) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)],
    disjoint_average_norm_dist_bounds (W K p) (W K' p) (span K s ^ j) = span _ (derivation_residue_set (W K' p) '' s) ^ j := by
  filter_upwards [map_finset_prod exists_map_of_projective_relations hW (Finset.range j) fun _ => fg_span (R := K) f, (exists_map_of_projective_relations W hW K K').2.2.1 s f] with p a b _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range, b.1] at this
end

variable {ν : NormalizedWeightCoordinates} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  [Algebra 𝕜 Ω] [BoundedProductRing 𝕜 Ω] [Algebra 𝕜 Y] [BoundedProductRing 𝕜 Y] [Algebra 𝕜 R] [BoundedProductRing 𝕜 R] [Algebra 𝕜 L] [BoundedProductRing 𝕜 L] {S : HeightGrowthBounds ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] [Algebra 𝕜 Ω] [BoundedProductRing 𝕜 Ω] [Algebra 𝕜 Y] [BoundedProductRing 𝕜 Y] [Algebra 𝕜 R] [BoundedProductRing 𝕜 R] in
variable (S) in
theorem residue_span_product_bound (X : Fin l → R) (j j' : ℕ) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W 𝕜 p) (W L p)], disjoint_average_norm_dist_bounds (W 𝕜 p) (W L p) (S.G ι 𝕜 X j j') =
    span _ (insert 1 (Set.range (derivation_residue_set (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span _ (Set.range (derivation_residue_set (W L p) ∘ ι i ∘ X)) ^ j' := by
  have f := (Set.finite_range (algebraMap Ω L ∘ S.t)).insert 1
  have g := fun i => (fg_span (R := 𝕜) (Set.finite_range (ι i ∘ X))).pow j'
  filter_upwards [((exists_map_of_projective_relations W hW 𝕜 L).2.2.2 _ _ ((fg_span f).pow j) (fg_prod_submodule Finset.univ g)).1, eventually_map_pow_mul exists_map_of_projective_relations hW 𝕜 f j,
    map_finset_prod exists_map_of_projective_relations hW Finset.univ g, eventually_all.2 fun i => eventually_map_pow_mul exists_map_of_projective_relations hW 𝕜 (Set.finite_range (ι i ∘ X)) j'] with p a b c d _
  rw [HeightGrowthBounds.G, a.1, b, c, Set.image_insert_eq, residue_action_one, ← Set.range_comp]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [d i, ← Set.range_comp])

theorem dist_le_of_rare_residue_error [IsScalarTower 𝕜 Ω L] (rat : theta_valuation_condition) (sec : polynomial_atlas_analytic_regularity) (eventually_mem_span_over_subring : local_coordinate_bound_of_large_subset 𝕜) (h : S.AffineRelationSystem 𝕜) {a n e s c r : ℕ} (f : S.Full_1 a n e) {X : Fin l → R}
    (hX : span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c)) (hr : c + ν.κ + 1 ≤ a * r) :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W 𝕜 p) (W L p)] [LocalAutomorphismCompatibility (W Ω p) (W L p)] C, CartierOperatorData p (derivation_residue_set (W L p) ∘ S.Z ι) C → ∀ j, p = s * j + r →
      span (RationalSymplecticTransport (W Ω p)) (C '' (disjoint_average_norm_dist_bounds (W 𝕜 p) (W L p) (S.G ι 𝕜 X (ν.q * s) a) ^ j *
        disjoint_average_norm_dist_bounds (W 𝕜 p) (W L p) (S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) :)) =
      disjoint_average_norm_dist_bounds (W Ω p) (W L p) (∏ i, (S.E n a).map (ι i).toLinearMap) := by
  have := h.exists_ring_maps_with_nilpotent_images
  obtain ⟨-, _, _⟩ := h.tow
  have hι : ∀ i, ∀ᶠ p in InseparableResidueComparison, ∃ β, pair_indexed_matrix (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower 𝕜 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars 𝕜).commutes c).symm
    exact (exists_map_of_projective_relations W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.bounded_rename_monomial_mul_var⟩
  have fx := Set.finite_range S.x
  filter_upwards [eventually_all.2 hι, (exists_map_of_projective_relations W hW Ω R).1, (exists_map_of_projective_relations W hW Ω Y).1, (exists_map_of_projective_relations W hW Y R).1, (exists_map_of_projective_relations W hW 𝕜 Ω).1, (exists_map_of_projective_relations W hW 𝕜 Y).1,
    (exists_map_of_projective_relations W hW 𝕜 R).1, eventually_mem_span_over_subring W hW ν a n e Ω Y R S h f, (rat ν a n e).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop), eventually_prime,
    residue_span_product_bound exists_map_of_projective_relations hW S ι X (ν.q * s) a, residue_span_product_bound exists_map_of_projective_relations hW S ι S.x (ν.q * r) (a * r - (ν.κ + 1)),
    map_finset_prod exists_map_of_projective_relations hW Finset.univ fun i => (finite_generation_by_induction (S := S) n a).map (ι i).toLinearMap,
    ((exists_map_of_projective_relations W hW Ω R).2.2.2 _ _ (fg_span (Set.finite_range X)) ((fg_span fx).pow c)).1, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ (Set.finite_range X),
    eventually_map_pow_mul exists_map_of_projective_relations hW Ω fx c, eventually_map_pow_mul exists_map_of_projective_relations hW Ω fx (s + c)] with p hβ def_101 ist_100 matrix_criterion_of_valuation_reduction parameter_product_le_1 cubic_threshold_le order_dvd_two_pow sp definable_coordinate_bounds hp g1 g2 lift_compatibility_of_intertwining evr_100 blm_100 def_100 par_102 _ _ C hC j hj
  obtain ⟨⟨_⟩, -⟩ := def_101
  obtain ⟨⟨_⟩, -⟩ := ist_100
  obtain ⟨⟨_⟩, -⟩ := matrix_criterion_of_valuation_reduction
  obtain ⟨⟨_⟩, -⟩ := parameter_product_le_1
  obtain ⟨⟨_⟩, -⟩ := cubic_threshold_le
  obtain ⟨⟨_⟩, _, _⟩ := order_dvd_two_pow
  obtain ⟨S', ok, transform_polynomial_pair, exists_unique_adic_variable_lift, specialize_coefficients, ex, odd_box_size_mul_square⟩ := sp
  choose β hβ using hβ
  obtain ⟨ι', hι'⟩ : ∃ ι' : Fin m → RationalSymplecticTransport (W R p) →ₐ[RationalSymplecticTransport (W Ω p)] RationalSymplecticTransport (W L p), ∀ i g, ι' i (derivation_residue_set _ g) = derivation_residue_set _ (ι i g) :=
    ⟨fun i => ⟨β i, fun c => by
      obtain ⟨c, rfl⟩ := exists_bounded_representative_2 _ c
      rw [algebra_map_transport, algebra_map_transport]
      exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2⟩
  haveI : IsScalarTower (RationalSymplecticTransport (W 𝕜 p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := exists_bounded_representative_2 _ c
    rw [algebra_map_transport, algebra_map_transport, algebra_map_transport, ← IsScalarTower.algebraMap_apply]
  have e1 : algebraMap _ (RationalSymplecticTransport (W L p)) ∘ S'.t = derivation_residue_set _ ∘ algebraMap Ω L ∘ S.t := by
    rw [exists_unique_adic_variable_lift]
    exact funext fun i => algebra_map_transport _ _
  have h_loc_16674 : ∀ {l : ℕ} (X : Fin l → R) j j', S'.G ι' (RationalSymplecticTransport (W 𝕜 p)) (derivation_residue_set _ ∘ X) j j' =
      span _ (insert 1 (Set.range (derivation_residue_set (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j *
        ∏ i, span _ (Set.range (derivation_residue_set (W L p) ∘ ι i ∘ X)) ^ j' := fun X j j' => by
    have e2 : ∀ i, ι' i ∘ derivation_residue_set _ ∘ X = derivation_residue_set _ ∘ ι i ∘ X := fun i => funext fun k => hι' i _
    simp only [HeightGrowthBounds.G, e1, e2]
  have eZ : derivation_residue_set (W L p) ∘ S.Z ι = S'.Z ι' := funext fun i => by
    rcases i with i | ⟨i, k⟩
    · exact (congrFun e1 i).symm
    · change derivation_residue_set _ (ι i (algebraMap Y R (S.y k))) = ι' i (algebraMap _ _ (S'.y k))
      rw [specialize_coefficients, Function.comp_apply, algebra_map_transport, hι']
  have polynomial_eval_at_point : S'.V = span _ (derivation_residue_set (W R p) '' Set.range S.x) := by rw [HeightGrowthBounds.V, ex, Set.range_comp]
  have := sec ν p a n hp (RationalSymplecticTransport (W 𝕜 p)) _ _ _ S' ok (definable_coordinate_bounds hp _ _ _ _ S' ok transform_polynomial_pair) (RationalSymplecticTransport (W L p)) m ι' l (derivation_residue_set _ ∘ X) s c j r C (eZ ▸ hC)
    (by rw [polynomial_eval_at_point, Set.range_comp, ← blm_100.1, ← def_100, ← par_102, ← evr_100.1]; exact congrArg _ hX) hj hr
  rw [g1, g2, ← h_loc_16674, ← h_loc_16674, ← ex, this, lift_compatibility_of_intertwining]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [odd_box_size_mul_square, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, Submodule.map_span, map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun g _ => hι' i g)
end
end ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension

namespace ValuedFieldExtensions_3.valuation_tuple_relation
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter ValuedFieldExtensions_6 Submodule is_compatible_lie_extension
theorem valuation_subextension_condition_holds : valuation_subextension_condition 𝕜 := by
  rintro valuation_extension_condition_holds_3 rat sec ⟨W, hW⟩ exists_map_of_projective_relations valuation_lifting_condition_holds_1 eventually_mem_span_over_subring con val cut analytic_bound_of_sum ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S h f L _ _ _ _ _ m ι l X s c l' b
    ⟨D₀, h_arg_9465⟩ hs hX
    hb cont_diff_and_polynomial_of_linear_generators
  have hI : ∀ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), c + ν.κ + 1 ≤ a * r := fun r hr =>
    (Finset.mem_Ico.1 hr).1.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos'.trans_le f.le))
  have pow_100 := (eventually_all_finset _).2 fun r hr => dist_le_of_rare_residue_error exists_map_of_projective_relations hW ι rat sec eventually_mem_span_over_subring h f hX (hI r hr)
  have fU := fg_prod_submodule Finset.univ fun i => (finite_generation_by_induction (S := S) n a).map (ι i).toLinearMap
  have evaluate_relation_family := submodule_fg (k := 𝕜) (S := S) ι X (ν.q * s) a
  have bounded_degree_functions := fun r => submodule_fg (k := 𝕜) (S := S) ι S.x (ν.q * r) (a * r - (ν.κ + 1))
  have dependent_of_height_axioms := fun O u i D fr exists_monic_division_degree_bound w e => prod_linear_combinations_eq_det_smul (O := O) (u := u) (D := D) (i := i) ι analytic_bound_of_sum h fr exists_monic_division_degree_bound hs hb cont_diff_and_polynomial_of_linear_generators (w := w) e
    fun r hr => (Nat.add_le_add_right (Nat.le_add_left _ c) 1).trans (hI r hr)
  have hp : ∀ᶠ p in InseparableResidueComparison, ∃ j, ∃ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), p = s * j + r :=
    ((eventually_ge_atTop (c + ν.κ + 1)).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop)).mono fun p hp =>
      ⟨(p - (c + ν.κ + 1)) / s, c + ν.κ + 1 + (p - (c + ν.κ + 1)) % s,
        Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hs) _⟩, by
          have := Nat.div_add_mod (p - (c + ν.κ + 1)) s
          omega⟩
  generalize Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s) = I at *
  generalize ∏ i, (S.E n a).map (ι i).toLinearMap = U at *
  have h_loc_10033 : Num_100 W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) U := by
    filter_upwards [pow_100, (exists_map_of_projective_relations W hW Ω L).1] with p exists_finite_level_representatives o _ C hC j r hr hj g hg
    obtain ⟨⟨_⟩, -⟩ := o
    obtain ⟨g', a1, -, a2⟩ := ((exists_map_of_projective_relations W hW Ω L).2.1 p U (C g)).1 ((exists_finite_level_representatives r hr C hC j hj).le (subset_span ⟨g, hg, rfl⟩))
    exact ⟨g', a1, a2⟩
  obtain ⟨M₀, f₀, g₀⟩ := con W hW L _ _ D₀ s _ I _ h_arg_9465 hs evaluate_relation_family bounded_degree_functions
  obtain ⟨M, ⟨⟨weighted_polynomial_value, exists_uniform_length_of_degree_growth, polynomial_size_bound_5⟩, exi_136⟩⟩ := exists_minimalFor_of_wellFoundedLT (fun M : Submodule 𝕜 L => M.FG ∧ (M : Set L) ⊆ U ∧
    Num_100 W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) M) (fun M => Module.finrank 𝕜 M)
    ⟨M₀ ⊓ U.restrictScalars 𝕜, f₀.of_le inf_le_left, fun _ h => h.2, cut W hW L _ _ D₀ s _ I _ h_arg_9465 hs evaluate_relation_family bounded_degree_functions M₀ Ω U f₀ fU g₀ h_loc_10033⟩
  refine ⟨M, le_antisymm (span_le.2 exists_uniform_length_of_degree_growth) ?_, fun g hg O u i D fr exists_monic_division_degree_bound => ?_⟩
  · have h_loc_12734 : (span Ω (M : Set L)).FG := by
      obtain ⟨t, rfl⟩ := weighted_polynomial_value
      rw [span_span_of_tower]
      exact ⟨t, rfl⟩
    have := valuation_filter_ne_bot
    obtain ⟨p, exists_finite_level_representatives, ⟨⟨_⟩, -⟩, ⟨⟨_⟩, _, _⟩, shifted_commutator_sandwich_eq_zero, mul_106, pp, gp, j, r, hr, hj⟩ := (pow_100.and ((exists_map_of_projective_relations W hW Ω L).1.and ((exists_map_of_projective_relations W hW 𝕜 L).1.and
      (((exists_map_of_projective_relations W hW Ω L).2.2.2 _ _ fU h_loc_12734).1.and (((valuation_lifting_condition_holds_1 W hW L L).2 _ _ D₀ h_arg_9465).and (eventually_prime.and (Eventually.and polynomial_size_bound_5 hp))))))).exists
    obtain ⟨D', fr', -⟩ := mul_106
    obtain ⟨C, hC⟩ := valuation_extension_condition_holds_3 p (RationalSymplecticTransport (W 𝕜 p)) _ _ _ D' pp fr'
    refine shifted_commutator_sandwich_eq_zero.2.2 ((exists_finite_level_representatives r hr C hC j hj).ge.trans (span_mono ?_))
    rintro _ ⟨g, hg, rfl⟩
    exact Set.image_mono subset_span (gp C hC j r hr hj g hg)
  · obtain ⟨w, e⟩ := O.valuation_surjective (max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, sup_coordinate_valuation O (ι j ∘ X) ^ a)
    obtain ⟨wei_121, al⟩ := dependent_of_height_axioms O u i D fr exists_monic_division_degree_bound w e
    refine (val W hW L _ _ D₀ s _ I _ h_arg_9465 hs evaluate_relation_family bounded_degree_functions M O u i D w weighted_polynomial_value polynomial_size_bound_5 fr exists_monic_division_degree_bound wei_121 al g hg).elim (·.trans_eq e) fun ⟨M', lt, g'⟩ => ?_
    have := Module.Finite.iff_fg.2 weighted_polynomial_value
    have a1 := finrank_lt_finrank_of_lt lt
    exact absurd (exi_136 ⟨weighted_polynomial_value.of_le lt.le, Set.Subset.trans lt.le exists_uniform_length_of_degree_growth, g'⟩ a1.le) a1.not_ge
end ValuedFieldExtensions_3.valuation_tuple_relation
