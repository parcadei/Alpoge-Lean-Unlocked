import P.ScaleDominates_M61470
import P.ExistsUniformValuationBoundOfIsAlgebra_M26354
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuationRelations.C
open IntermediateField Set Module Submodule UniformPoints_1.C
open UniformBounds_1 (OrthogonalTripotentDecomposition extension_valuation_condition EtaleSolution derivation_order_condition DualDerivationBasis is_valuation_minimal siegel_uniformization_1 ideal_set_condition ht map_aeval_eq_zero_of_ker_le exists_residue_specialization)
open DynamicalSetting_1 (base_field)
theorem exists_quartic_duplication_matrix (valuation_submodule_of_extension : scaled_span_power_containment) (bounded_separating_coordinates : intermediate_field_valuation_extension_condition_4) (uniform_points_aux : scale_dominance_valuation_extension) (canonical_height_box_estimate : residue_specialization_principle) (uniform_point_valuation_bound : derivation_order_representation_spec) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (partial_derivative_relations : UniformBounds_1.siegel_family_number_field_valuation_condition) {k L S M S' σ τ : Type} [Field k] [Algebra base_field k]
    [Field L] [Field S] [Field M] [Field S'] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] [Algebra k S] [Algebra S S'] [Algebra k S']
    [IsScalarTower k S S'] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {O : ValuationSubring L} {φ : O →+* S} {O' : ValuationSubring M}
    {φ' : O' →+* S'} {X : M} {X' : S'} (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
    (up : ∀ f r, rel φ f r → rel φ' (algebraMap L M f) (algebraMap S S' r)) (x : rel φ' X X') (exists_injective_matrix_extension : Function.Surjective φ') (l : IsLocalHom φ')
    (t : Transcendental L X) (a : adjoin L {X} = ⊤) (t' : Transcendental S X') (a' : adjoin S {X'} = ⊤) {u : σ → L} {i : σ}
    {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S} {Δ : τ → Derivation k S S} (f : OrthogonalTripotentDecomposition (k := k) u E) (f' : OrthogonalTripotentDecomposition (k := k) v Δ)
    (p : siegel_uniformization_1 O' (algebraMap L M (u i))) (h : ∀ j, rel φ (u j.1) (v (ε j))) {R : ℕ → Submodule k L} (hR : ∀ a, ∀ g ∈ R a, u i ^ a * g ∈ O)
    (cn : ∀ (y : M) D, adjoin L {y} = ⊤ → OrthogonalTripotentDecomposition (k := k) (Option.elim · y (algebraMap L M ∘ u)) D → ∃ 𝒱 I, (∀ U ∈ insert I 𝒱, valuation_scale_dominates D (y ^ 2)⁻¹ U) ∧
      siegel_uniformization_1 I y⁻¹ ∧ ∀ c f, f ∈ span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap L M g * y ^ a} ↔ Le 𝒱 I y c f)
    {ι κ : Type} [Finite ι] [Finite κ] {b : ι → S} {g : κ → S} {w m : ℕ} (wei_121 : 0 < w) (m0 : 0 < m) (fg : extension_valuation_condition base_field k) (exi_122 : b ≠ 0)
    (hb : ∀ j, b j ∈ exists_residue_specialization φ ((u i ^ w * ·) '' R w) ∧ derivation_order_condition Δ w (b j)) (g1 : ideal_set_condition k (range b))
    (hc : ∃ c ≠ 0, c ∈ exists_residue_specialization φ ((u i ^ (w + 1) * ·) '' R (w + 1))) (hg : ∀ j, g j ∈ valuation_filtration_piece Δ (combine_algebra_blocks Δ w b) m) :
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ map_aeval_eq_zero_of_ker_le k g ^ J, c * p ∈ exists_residue_specialization φ ((u i ^ (a + m * J) * ·) '' R (a + m * J)) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap base_field k).injective
  let _ : Algebra base_field M := ((algebraMap k M).comp (algebraMap base_field k)).toAlgebra
  let _ : Algebra base_field S' := ((algebraMap k S').comp (algebraMap base_field k)).toAlgebra
  have : IsScalarTower base_field k M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower base_field k S' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs⟩ := projection_inverse_identities fg
  obtain ⟨D, D', u', E', Δ', ε', d, d', e', δ', exists_monic_division_degree_bound, hu, r, polynomial_family_relation_of_det_bound⟩ := exists_iterate_stable_prime_subset c up x exists_homogeneous_of_bounded_polynomial partial_derivative_relations fg hs l t a t' a' ε f f' p h
  obtain ⟨𝒱, I, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := cn _ D (scaled_from_cols_weight_le t a ((map_ne_zero _).1 p.1)).2 d
  have first_variable_not_mem_ideal : X' ≠ 0 := fun e => t' (e ▸ isAlgebraic_zero)
  have adjoint_relation_of_local_coordinates := inv_ne_zero (pow_ne_zero 2 first_variable_not_mem_ideal)
  have o : 1 ≤ I.valuation (algebraMap L M (u i) * X) := by
    have := power_growth_estimate_of_le_pow.2.1.le
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 fun e => power_growth_estimate_of_le_pow.1 (by rw [e, inv_zero]))] at this
  have lv : ∀ a, ∀ r ∈ exists_residue_specialization φ ((u i ^ a * ·) '' R a), ∃ f, Le 𝒱 I (algebraMap L M (u i) * X) a f ∧ rel φ' f (algebraMap S S' r * X' ^ a) := fun a r q => by
    obtain ⟨_, ⟨g, q, rfl⟩, q'⟩ := mem_residue_specialization_iff.1 q
    exact ⟨_, (polynomial_bound_by_sixth_power a _).1 (subset_span ⟨a, le_rfl, g, q, rfl⟩), compare_compatible_matrix_images up x q'⟩
  have arithmetic_analytic_parametrization_base_change : ∀ a, ∀ U ∈ insert I 𝒱, algebraMap k M a ∈ U := fun a U q => (n1 U q).1.2 a
  obtain ⟨c₀, c0, hc⟩ := hc
  obtain ⟨N, y, is_term_eval_section⟩ := canonical_height_box_estimate k S' d'.fg _ _ D' d' ι κ _ _ _ m (uniform_points_aux k S' d'.fg _ _ D' d' ι κ _ _ _ m m0 adjoint_relation_of_local_coordinates
    ((uniform_point_valuation_bound k S S' τ v Δ X' D' f' a' d' w wei_121).2 ι κ b g m m0 exi_122 (fun j => (hb j).2) hg))
  have exists_subst_hom_preserving_constant : ∀ c r, (∃ f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r) →
      r ∈ Subfield.closure {r | ∃ c f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r} := fun c r h => Subfield.subset_closure (by exact ⟨c, h⟩)
  have pol_113 := gen t' a' exi_122 g1 c0 (fun a => exists_subst_hom_preserving_constant 0 _ ⟨_, ⟨fun U q => arithmetic_analytic_parametrization_base_change a U (Or.inr q), by
    rw [pow_zero]; exact (I.valuation_le_one_iff _).2 (arithmetic_analytic_parametrization_base_change a I (Or.inl rfl))⟩, exists_uniform_bound_of_small_sq_integral c up a⟩) (fun j => exists_subst_hom_preserving_constant w _ (lv w _ (hb j).1)) (exists_subst_hom_preserving_constant _ _ (lv _ _ hc))
  obtain ⟨e, q, ρ, z, rfl, family_projection_1, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := den (x := y) l o fun j => pol_113 _
  have θ : rel φ' (u' (.inr (some i)) * (algebraMap L M (u i) * ((algebraMap L M (u i) * X) ^ 2)⁻¹)) (X' ^ 2)⁻¹ := by
    have := p.1
    have := x.eval_ne_zero_iff_eventually first_variable_not_mem_ideal
    convert (x.pow 2).exi_104 l (pow_ne_zero 2 first_variable_not_mem_ideal) using 1
    rw [hu]
    field_simp
  obtain ⟨Ψ, ac, ψ⟩ := valuation_submodule_of_extension M S' _ _ O' φ' u' _ E' ε' _ Δ' exists_injective_matrix_extension l (fun a => exists_uniform_bound_of_small_sq_integral c up (algebraMap base_field k a)) e' exists_monic_division_degree_bound (by rw [hu]; exact p) r δ' 𝒱 I _ _ θ.1
    k (Fin N) z (fun U q => polynomial_family_relation_of_det_bound U _ (n1 U q).1 (n1 U q).2) power_growth_estimate_of_le_pow (θ.2.trans_ne adjoint_relation_of_local_coordinates) (range_subset_iff.2 fun a => mem_residue_specialization_iff.2 ⟨_, arithmetic_analytic_parametrization_base_change a, exists_uniform_bound_of_small_sq_integral c up a⟩)
  rw [θ.2] at ac
  obtain ⟨δ, exists_ring_maps_with_nilpotent_images⟩ := bounded_separating_coordinates k S' S' _ Empty _ _ Empty.elim _ D' Δ' hs d' δ' N (φ' ∘ z) Ψ ι κ _ 1 _ _ m w 0 1 ac adjoint_relation_of_local_coordinates is_term_eval_section (fun j => by
    obtain ⟨f, q, q'⟩ := lv w _ (hb j).1
    refine (ψ w 0).ge (mem_residue_specialization_iff.2 ⟨f, And.intro (fun U n => ?_) ?_, q'⟩)
    · rw [pow_zero]; exact (U.valuation_le_one_iff _).2 (q.1 U n)
    · rw [pow_zero, mul_one]; exact q.2) ⟨by simp, fun γ _ => by simpa using ac.one.1⟩
  have h1 : ∀ U : ValuationSubring M, U.valuation 1 ≤ ht (fun i => (z i : M)) U ^ δ := fun U => by
    rw [map_one]
    exact one_le_pow_of_one_le' (le_max_left _ _) δ
  obtain ⟨Q, shifted_commutator_sandwich_eq_zero, -⟩ := cont_diff_and_polynomial_of_linear_generators c up x hR ((polynomial_bound_by_sixth_power _ _).2 (definable_formula_exists_arrays 0 δ 1 (fun U _ => h1 U) (by rw [pow_zero, one_mul]; exact h1 I)))
  rw [mul_one] at shifted_commutator_sandwich_eq_zero
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 fun n => pow_ne_zero δ family_projection_1 (((bracket_quadratic_form_le.pow δ).paired_splitting_comparison shifted_commutator_sandwich_eq_zero).trans (by rw [n, map_zero])),
    Q.natDegree, fun J π n => ?_⟩
  have mul_106 := exists_ring_maps_with_nilpotent_images J (algebraMap S S' π * (X' ^ m) ^ J) (by rw [one_mul J]; exact exists_uniform_valuation_bound_of_is_algebraic (X' ^ m) n)
  simp only [one_pow, one_mul] at mul_106
  obtain ⟨F, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := mem_residue_specialization_iff.1 ((ψ _ δ).le mul_106)
  obtain ⟨P, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := cont_diff_and_polynomial_of_linear_generators c up x hR ((polynomial_bound_by_sixth_power _ _).2 (definable_formula_exists_arrays _ δ F ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection.2))
  obtain ⟨G, differential_generating_system_seven, differential_generating_system_2⟩ := card_orthogonal_set_le (Q.natDegree + m * J)
  rw [top t' (p := π) (m := m) (J := J) (connected_invariant_open_comparison.paired_splitting_comparison (shifted_commutator_sandwich_eq_zero.mul scaled_product_le_scaled_sq))]
  exact mem_residue_specialization_iff.2 ⟨_, ⟨G, differential_generating_system_seven, rfl⟩, differential_generating_system_2⟩

theorem ext (rational_valuation_condition_holds : UniformPoints_1.C.bounded_transcendence_basis_spec) (valuation_bound_of_finset_bound : UniformPoints_1.C.local_valuation_representation_spec) (valuation_submodule_of_extension : UniformPoints_1.C.scaled_span_power_containment) (bounded_separating_coordinates : UniformPoints_1.C.intermediate_field_valuation_extension_condition_4) (uniform_points_aux : UniformPoints_1.C.scale_dominance_valuation_extension) (canonical_height_box_estimate : UniformPoints_1.C.residue_specialization_principle) (uniform_point_valuation_bound : UniformPoints_1.C.derivation_order_representation_spec)
    (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (partial_derivative_relations : UniformBounds_1.siegel_family_number_field_valuation_condition) (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformPoints_1.C.intermediate_field_matrix_condition_4 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ exists_injective_matrix_extension l c f d p h f' μ ι κ _ _ b g w wei_121 m m0 fg z exi_122 hb g1 hc hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap base_field k).injective
  obtain ⟨O', φ', h_subset_138, l', -, un, x, up⟩ := rational_valuation_condition_holds L S O φ exists_injective_matrix_extension l
  obtain ⟨_, t, a⟩ := cusp_norm_bounds k L
  obtain ⟨_, t', a'⟩ := cusp_norm_bounds k S
  exact exists_quartic_duplication_matrix valuation_submodule_of_extension bounded_separating_coordinates uniform_points_aux canonical_height_box_estimate uniform_point_valuation_bound exists_homogeneous_of_bounded_polynomial partial_derivative_relations c (fun f r q => by obtain ⟨h, rfl⟩ := q; exact up ⟨f, h⟩) x h_subset_138 l' t a t' a' ε f f' (un _ p) h (R := valuation_filtration_piece E μ)
    (fun a g q => derivation_frame_base_change exists_monic_division_degree_bound f d p z (fun g n r _ => by exact n O r _ p) q) (fun y D s s' => valuation_bound_of_finset_bound k L (RatFunc L) σ u E y D f s s' μ) wei_121 m0 fg exi_122 hb g1 hc hg
end UniformPoints_1.ValuationRelations.C
