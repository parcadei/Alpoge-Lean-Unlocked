import P.EvenThetaRootOfUnityWitnesses_M56085
import P.TendstoOfFlatValuationTransfer_M61982
import P.FieldTowerDerivationPropertyOfUniformi_M52380

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuedDifferentialSubspaces
open Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds pair_indexed_matrix valuation_extension_condition_holds_3)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (mem_residue_image_iff_2 residue_prod)
open ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension (algebra_map_transport exists_bounded_representative_2 map_finset_prod eventually_prime fg_prod_submodule residue_action_one)
open DynamicalSetting_1 (base_field)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [Algebra Ω L] [Algebra base_field L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I] {W : CompatibleLieCongruences base_field} {ι : I → R →ₐ[Ω] L} [IsScalarTower base_field Ω R] [IsScalarTower base_field Ω L] [BoundedProductRing base_field Ω] [BoundedProductRing base_field R] [BoundedProductRing base_field L]
theorem _root_.UniformBounds_1.FiniteAlgebraModels.filtered_power_decomposition {μ : filtered_power_submodule Ω R} (uniform_valuation_descent_condition : valuation_descent_condition_21) (lim : paired_orbit_test_and_nontriviality) (hW : CompatibleValuationFamily W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : OrthogonalTripotentDecomposition (k := base_field) t D₀) (f₁ : OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : OrthogonalTripotentDecomposition (k := base_field) (Z t y ι) D₂) (un : ∀ D, OrthogonalTripotentDecomposition (k := base_field) (Z t y ι) D → D = D₂) {V K : Submodule Ω R} {M 𝒦 : Submodule base_field L} (definable_iterate_growth_bounds : V.FG) (complex_function_space : K.FG) (weighted_polynomial_value : M.FG)
    (h_arg_1970 : 𝒦.FG) {m N i c c' l : ℕ} {b : Fin l → Ω} (hb : range t ⊆ range b)
    (vanishing_of_monomial_relations : IntegralMatrixHypotheses W t y (m + 2) N fun p _ C J => ∀ g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V ^ (J - i) * disjoint_average_norm_dist_bounds _ _ K, C g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V) (h_arg_12044 : span Ω (𝒦 : Set L) = pm ι K)
    (h_arg_7597 : ∀ g ∈ 𝒦, embedding_representation_bound base_field μ t y ι ((m + 2) * (N + i)) c' b g) (hM : ∀ g ∈ M, embedding_representation_bound base_field μ t y ι (m + 2) c b g ∧ g ∈ pm ι V) : ∃ M' : Submodule base_field L, M'.FG ∧
      (∀ g ∈ M', embedding_representation_bound base_field μ t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) ∧
      IntegralMatrixHypotheses W t y (m + 2) N fun p _ C J => ∀ F ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, ∀ F' ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, matrix_row_condition p (derivation_residue_set _ ∘ y) C (F ^ (J - i) * disjoint_average_norm_dist_bounds _ _ K) F' →
        finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p F) M → finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p F') M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span base_field (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have spec_sup_to_inverse : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have eventually_residue_span_bound := addition_formula_derivatives hW t weighted_polynomial_value h_arg_1970 hB m (Fintype.card τ) N i
  have cr := operator_relations_of_anticommutation uniform_valuation_descent_condition hW f₀ f₁ f₂
  obtain ⟨M', h_loc_12734, h_arg_8976, exi_136, val⟩ := lim W hW L _ (Z t y ι) (m + 2) (1 + (m + 2) * (N + i)) _ _ (Nat.succ_pos _) ((weighted_polynomial_value.pow (m + 1)).mul (spec_sup_to_inverse.pow (Fintype.card τ * (m + 2))))
    (((weighted_polynomial_value.pow (1 + (N + i) * m)).mul h_arg_1970).mul (spec_sup_to_inverse.pow (Fintype.card τ * (m + 2) * (N + i)))) D₂ f₂
  unfold IntegralMatrixHypotheses at vanishing_of_monomial_relations ⊢
  have h_loc_318 := exi_136 Ω (pm ι V) (fg_prod_submodule Finset.univ fun i => definable_iterate_growth_bounds.map (ι i).toLinearMap) (by
    unfold ValuedFieldExtensions_3.valuation_tuple_relation.Num_100
    filter_upwards [exists_local_automorphism_compatibility Ω R L hW, hom ι hW, cr, eventually_residue_span_bound, vanishing_of_monomial_relations, eventually_exists_residue_embeddings ι hW definable_iterate_growth_bounds, eventually_exists_residue_embeddings ι hW complex_function_space, symplectic_transport_compatible Ω hW h_arg_1970] with p o hm cr eventually_residue_span_bound vanishing_of_monomial_relations bV augmented_witt_coordinate uniform_arithmetic_bounds _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W L p)
    have blo_104 : (m + 1) * j + (1 + (N + i) * m) + i + N = (m + 1) * (j + (N + i)) + 1 := by ring
    have a := (sec ι' h C C' hC hC' _ _ (vanishing_of_monomial_relations C (j + (N + i)) _ hC (hp.trans (by ring)) blo_104)).1 g (exists_quartic_duplication_matrix ι' (derivation_residue_set _ ∘ t) (M := disjoint_average_norm_dist_bounds (W base_field p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := mem_residue_image_iff_2.1 x
        exact mem_residue_image_iff_2.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (bV ι' h).le) (Eq.trans uniform_arithmetic_bounds (by rw [h_arg_12044]; exact augmented_witt_coordinate ι' h)) ((eventually_residue_span_bound j _ hp blo_104).le hg))
    obtain ⟨g', a1, -, a2⟩ := mem_residue_image_iff_2.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', h_loc_12734, fun g hg => ⟨fun D specialize_bivariate_coeffs_2 O bounded_complexity_of_uniform_implication π hπ => ?_, h_loc_318 hg⟩, ?_⟩
  · rw [un D specialize_bivariate_coeffs_2]
    obtain ⟨β, -, h_ne_zero_720, hβ⟩ := exists_valuation_eq_height (algebraMap Ω L ∘ b) O
    have h1 := one_le_height (algebraMap Ω L ∘ b) O
    have scaled_different_family : M ≤ valuation_subspace D₂ (m + 2) (ht (algebraMap Ω L ∘ b) O ^ c * O.valuation π⁻¹ ^ (m + 2 - (m + 2) ⌈/⌉ μ I L ι O)) base_field bounded_complexity_of_uniform_implication.2 := fun g x =>
      (UniformBounds_1.FiniteAlgebraModels.coordinate_pow_mem_of_homogeneous_system hπ.1).1 ((hM g x).1 D₂ f₂ O bounded_complexity_of_uniform_implication π hπ)
    have h_loc_19056 : 𝒦 ≤ valuation_subspace D₂ ((m + 2) * (N + i)) (ht (algebraMap Ω L ∘ b) O ^ c' * O.valuation π⁻¹ ^ ((m + 2) * (N + i) - ((m + 2) * (N + i)) ⌈/⌉ μ I L ι O)) base_field bounded_complexity_of_uniform_implication.2 := fun g x =>
      (UniformBounds_1.FiniteAlgebraModels.coordinate_pow_mem_of_homogeneous_system hπ.1).1 (h_arg_7597 g x D₂ f₂ O bounded_complexity_of_uniform_implication π hπ)
    have integral_mem_local_ring : B ≤ valuation_subspace D₂ 0 (ht (algebraMap Ω L ∘ b) O) base_field bounded_complexity_of_uniform_implication.2 := hB.le.trans (span_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩)
      · exact vanishing_of_opposite_linear_forms.2 ((map_one _).trans_le h1)
      · obtain ⟨x, e⟩ := hb ⟨a, rfl⟩
        have := log_height_le_of_comparison (algebraMap Ω L ∘ b) O x
        rw [Function.comp_apply, e] at this
        exact vanishing_of_opposite_linear_forms.2 this))
    have aG := mul_le_valuation_subspace (pow_le_scaled_submodule scaled_different_family (m + 1)) (pow_le_scaled_submodule integral_mem_local_ring (Fintype.card τ * (m + 2)))
    have aH := mul_le_valuation_subspace (mul_le_valuation_subspace (pow_le_scaled_submodule scaled_different_family (1 + (N + i) * m)) h_loc_19056) (pow_le_scaled_submodule integral_mem_local_ring (Fintype.card τ * (m + 2) * (N + i)))
    have nm := exists_exponential_counting_parameters (c := c) (q := Fintype.card τ) (m := m) (c' := max (c - 1) ((Fintype.card τ + 1) * (m + 2))) (Nat.le_add_of_sub_le (le_max_left _ _)) (le_max_right _ _)
    refine (UniformBounds_1.FiniteAlgebraModels.coordinate_pow_mem_of_homogeneous_system hπ.1).2 ?_
    show EtaleSolution D₂ O (m + 2) g (ht (algebraMap Ω L ∘ b) O ^ max (c - 1) ((Fintype.card τ + 1) * (m + 2)) * O.valuation π⁻¹ ^ (m + 2 - (m + 2) ⌈/⌉ μ I L ι O))
    have finite_of_separating_valuations := UniformBounds_1.FiniteAlgebraModels.flat m (μ I L ι O) ((m + 2) * (N + i))
    have u1 : 1 < O.valuation π⁻¹ := by rw [map_inv₀]; exact (one_lt_inv₀ (O.valuation.pos_iff.2 hπ.1)).2 hπ.2.1
    generalize max (c - 1) ((Fintype.card τ + 1) * (m + 2)) = e at nm ⊢
    generalize m + 2 - (m + 2) ⌈/⌉ μ I L ι O = f at aG aH finite_of_separating_valuations ⊢
    generalize (m + 2) * (N + i) - ((m + 2) * (N + i)) ⌈/⌉ μ I L ι O = f' at aH finite_of_separating_valuations
    generalize ht (algebraMap Ω L ∘ b) O = h at aG aH h1 hβ ⊢
    have wed_100 : O.valuation (β ^ e * π⁻¹ ^ f) = h ^ e * O.valuation π⁻¹ ^ f := by rw [map_mul, map_pow, map_pow, hβ]
    refine derivation_valuation_bound_mono (val O bounded_complexity_of_uniform_implication (m + 1) (β ^ e * π⁻¹ ^ f) (mul_ne_zero (pow_ne_zero _ h_ne_zero_720) (pow_ne_zero _ (inv_ne_zero hπ.1))) ?_ g hg) rfl wed_100.le
    rw [wed_100]
    by_cases z : h = 1 ∧ f = 0
    · obtain rfl := finite_of_separating_valuations z.2
      obtain ⟨rfl, rfl⟩ := z
      exact .inr ⟨fun g x => derivation_valuation_bound_mono (aG x) (by ring) (by simp), fun g x => derivation_valuation_bound_mono (aH x) (by ring) (by simp)⟩
    · exact .inl ⟨_, UniformBounds_1.FiniteAlgebraModels.field_tower_derivation_property_of_uniformity h1 u1 nm z, fun g x => derivation_valuation_bound_mono (aG x) (by ring) le_rfl⟩
  · unfold ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 at h_arg_8976
    filter_upwards [exists_local_automorphism_compatibility Ω R L hW, hom ι hW, cr, eventually_residue_span_bound, eventually_exists_residue_embeddings ι hW complex_function_space, symplectic_transport_compatible Ω hW h_arg_1970, h_arg_8976, (eventually_ge_atTop (1 + (m + 2) * (N + i))).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop)]
      with p o hm cr eventually_residue_span_bound augmented_witt_coordinate uniform_arithmetic_bounds exists_congruent_lift_of_small_coordinates ge _ C j J hC hp blo_104 F lF F' h_arg_12028 on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + i ≤ j from Nat.le_of_mul_le_mul_left (show (m + 2) * (N + i) ≤ (m + 2) * j by omega) (Nat.succ_pos _))
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := exists_ring_maps_with_nilpotent_images (W base_field p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F' := hT.trans (residue_set_embedding_bound h h' h_arg_12028)
    have hp' : p = (m + 2) * j + (1 + (m + 2) * (N + i)) := hp.trans (by ring)
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ disjoint_average_norm_dist_bounds (W base_field p) (W L p) M, span (RationalSymplecticTransport (W Ω p)) (M₀ : Set (RationalSymplecticTransport (W L p))) = pm ι' F :=
      ⟨(pm ι' F).restrictScalars _ ⊓ disjoint_average_norm_dist_bounds _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' F) (residue_set_embedding_bound h h' lF).symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (J - i) * disjoint_average_norm_dist_bounds _ _ 𝒦) on.2 (by rw [span_pow_mul, e₀, uniform_arithmetic_bounds, h_arg_12044, augmented_witt_coordinate ι' h, pm_pow_mul])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), exists_congruent_lift_of_small_coordinates C' hC' j _ (Finset.mem_singleton_self _) hp' g
      ((eventually_residue_span_bound j J hp' blo_104).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
end
theorem _root_.UniformBounds_1.FiniteAlgebraModels.submodule_bound_of_valuation_extension (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (pow : UniformBounds_1.differential_span_height_comparison) (uniform_valuation_descent_condition : UniformBounds_1.valuation_descent_condition_21) (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) : UniformBounds_1.intermediate_field_relation_condition_3 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_loc_11233 tb exists_valuation_comparison_family exists_iterate_stable_prime_subset _ W hW I _ _ L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic V M definable_iterate_growth_bounds weighted_polynomial_value
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  obtain ⟨fL, -, -, h_arg_11474, -⟩ := pow.2 Ω R exists_valuation_comparison_family.fg exists_iterate_stable_prime_subset L I ι exists_uniform_valuation_bound_of_is_algebraic
  have definable_relation_of_terms := extension_valuation_condition.trans h_loc_11233 exists_valuation_comparison_family.fg
  replace fL := extension_valuation_condition.trans h_loc_11233 fL
  have := weierstrass_invariants_and_torsion_mem h_loc_11233
  have := weierstrass_invariants_and_torsion_mem definable_relation_of_terms
  have := weierstrass_invariants_and_torsion_mem fL
  obtain ⟨⟨D₀, f₀, -⟩, -⟩ := exists_homogeneous_of_bounded_polynomial base_field Ω h_loc_11233 τ t tb
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := exists_homogeneous_of_bounded_polynomial base_field R definable_relation_of_terms _ _ (is_transcendence_basis_tower tb exists_valuation_comparison_family.tb)
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := exists_homogeneous_of_bounded_polynomial base_field L fL _ (Z t y ι) (is_transcendence_basis_tower tb (h_arg_11474 κ y exists_valuation_comparison_family.tb))
  refine ⟨fun E lE leibniz_defect_le_1 => ?_, fun m hm N ρ c l b K 𝒦 hb vanishing_of_monomial_relations hK hM => ?_⟩
  · obtain ⟨s, rfl⟩ := weighted_polynomial_value
    rw [span_span_of_tower] at leibniz_defect_le_1
    filter_upwards [hom ι hW, eventually_exists_residue_embeddings ι hW (definable_iterate_growth_bounds.of_le lE), (exists_map_of_projective_relations W hW Ω L).2.2.1 s s.finite_toSet] with p hm relation_factorial_bound bs _ _ T hT
    obtain ⟨ι', h, h'⟩ := hm
    obtain rfl : T = span _ (derivation_residue_set (W L p) '' s) := hT.trans ((residue_set_embedding_bound h h' (show disjoint_average_norm_dist_bounds _ _ E ≤ disjoint_average_norm_dist_bounds _ _ V from span_mono (image_mono lE))).trans
      ((relation_factorial_bound ι' h).symm.trans ((congrArg _ leibniz_defect_le_1.symm).trans bs.1)))
    exact span_mono fun a x => ⟨subset_span x, image_mono subset_span x⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m from hm)
    have le := fun i : Fin (ρ + 1) => Nat.lt_succ_iff.1 i.2
    choose c' hc using fun i : Fin (ρ + 1) => (hK i (le i)).2.2.2
    unfold filtered_span_condition IntegralMatrixHypotheses at vanishing_of_monomial_relations
    choose M' a1 a2 a3 using fun i : Fin (ρ + 1) => UniformBounds_1.FiniteAlgebraModels.filtered_power_decomposition uniform_valuation_descent_condition lim hW f₀ f₁ f₂ un definable_iterate_growth_bounds (hK i (le i)).1 weighted_polynomial_value (hK i (le i)).2.1 (m := m) (N := N) (i := i) hb
      (by
        unfold IntegralMatrixHypotheses
        filter_upwards [vanishing_of_monomial_relations] with p h _ C j J x y z using h C j J x y z i (le i)) (hK i (le i)).2.2.1 (hc i) hM
    refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
    · refine iSup_induction M' (motive := fun g => embedding_representation_bound base_field μ t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) hg a2
        ⟨fun D _ O bounded_complexity_of_uniform_implication π _ => ?_, zero_mem _⟩ fun x x' p q => ⟨fun D f O bounded_complexity_of_uniform_implication π u => ?_, add_mem p.2 q.2⟩
      · rw [zero_mul]
        exact (valuation_subspace D _ _ base_field bounded_complexity_of_uniform_implication.2).zero_mem
      · rw [add_mul]
        exact (p.1 D f O bounded_complexity_of_uniform_implication π u).add (q.1 D f O bounded_complexity_of_uniform_implication π u)
    · unfold IntegralMatrixHypotheses at a3 ⊢
      filter_upwards [eventually_all.2 a3] with p h _ C j J x y z i hi F lF F' h_arg_12028 on sp _ T hT
      exact (h ⟨i, Nat.lt_succ_of_le hi⟩ C j J x y z F lF F' h_arg_12028 on sp T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end UniformBounds_1.ValuedDifferentialSubspaces
