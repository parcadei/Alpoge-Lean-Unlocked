import P.IntegralMatrixHypotheses_M67406
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.PolynomialExpressionBoundMapOfMonomial_M83412
import P.TrdegOfIndependentCoordinatePolynomial_M86379
import P.DistLeOfRareResidueError_M37024

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ParametricPolynomialCharts
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (exists_residue_hom linear_map_eq_on_root_span derivation_residue_eq_residue residue_eq_zero_iff_lt_one residue_action_one derivation_residue_set_mul residue_pow_1 residue_finset_sum_1 residue_prod mem_residue_set_iff_conjugate derivation_residue_set_algebra_map algebra_map_mem_valuation_iff)
open DynamicalSetting_1 (base_field)
theorem weierstrass_invariants_and_torsion_mem {K : Type} [Field K] [Algebra base_field K] (h : extension_valuation_condition base_field K) : BoundedProductRing base_field K :=
  { prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem exists_fraction_of_adjoin_eq {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : OrthogonalTripotentDecomposition z D) : DifferentialGeneratingSystem z D :=
  ⟨h.dual, h.tb.1, h.fin, h.coefficient_property_of_finite_expansion⟩
theorem variable_condition_monotone {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {p : ℕ} {y : κ → R} {C : R →+ R} {Θ scale_eq_1 F : Submodule Ω R} (h : polynomial_variable_condition_1 p y C Θ F)
    (l : Θ ≤ scale_eq_1) : polynomial_variable_condition_1 p y C scale_eq_1 F := fun a m => (h a m).imp fun _ q => ⟨l q.1, q.2⟩
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}
theorem residue_det {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ W) : derivation_residue_set W A.det = (A.map (derivation_residue_set W)).det := by
  let B : Matrix n n W := .of fun i j => ⟨A i j, h i j⟩
  have e : A.det = (B.det : K) := (W.subtype.map_det B).symm
  rw [e, derivation_residue_eq_residue, (exists_residue_hom W).map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => (linear_map_eq_on_root_span (h i j)).symm)
theorem derivation_residue_of_entries_mem {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → RationalSymplecticTransport W → RationalSymplecticTransport W} (h : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (derivation_residue_set W a) = derivation_residue_set W (D i a))
    {f : Option κ → K} (m : ∀ b, f b ∈ W) : derivation_residue_set W (exists_auxiliary_polynomial_degree_bound D f) = exists_auxiliary_polynomial_degree_bound D' (derivation_residue_set W ∘ f) := by
  rw [exists_auxiliary_polynomial_degree_bound, exists_auxiliary_polynomial_degree_bound, residue_det]
  · refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rcases a with _ | a
    · rfl
    · exact (h a _ (m b)).2.symm
  · rintro (_ | a) b
    · exact m b
    · exact (h a _ (m b)).1
variable [Algebra K K'] [LocalAutomorphismCompatibility W W'] {U U' : Submodule K K'}
theorem combine_algebra_blocks {g : K'} (h : g ∈ U) : derivation_residue_set W' g ∈ disjoint_average_norm_dist_bounds W W' U := subset_span (mem_image_of_mem _ h)
variable (W W') in
theorem average_norm_bound_mono (h : U ≤ U') : disjoint_average_norm_dist_bounds W W' U ≤ disjoint_average_norm_dist_bounds W W' U' := span_mono (image_mono h)
theorem dist_le_of_rare_residue_error {σ : Type} (P : MvPolynomial σ K) (h : ∀ s, P.coeff s ∈ W) {x : σ → K'} (m : ∀ i, x i ∈ W') :
    ∃ Q : MvPolynomial σ (RationalSymplecticTransport W), (∀ s, Q.coeff s = derivation_residue_set W (P.coeff s)) ∧ MvPolynomial.aeval (derivation_residue_set W' ∘ x) Q = derivation_residue_set W' (MvPolynomial.aeval x P) := by
  classical
  refine ⟨∑ s ∈ P.support, MvPolynomial.monomial s (derivation_residue_set W (P.coeff s)), fun s => ?_, ?_⟩
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with e
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 e, residue_eq_zero_iff_lt_one]
  · conv_rhs => rw [P.as_sum]
    have q : ∀ s : σ →₀ ℕ, (s.prod fun i k => x i ^ k) ∈ W' := fun s => prod_mem fun i _ => pow_mem (m i) _
    have r : ∀ s, algebraMap K K' (P.coeff s) ∈ W' := fun s => algebra_map_mem_valuation_iff.2 (h s)
    simp only [map_sum, MvPolynomial.aeval_monomial]
    rw [residue_finset_sum_1 _ fun s => mul_mem (r s) (q s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [derivation_residue_set_mul (r s) (q s), derivation_residue_set_algebra_map (W := W), Finsupp.prod, Finsupp.prod, residue_prod _ fun i => pow_mem (m i) _]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (residue_pow_1 (m i) _).symm)
end
section
variable {W : CompatibleLieCongruences base_field} (hW : CompatibleValuationFamily W) {K K' ι : Type} [Field K] [Algebra base_field K] [BoundedProductRing base_field K]
include hW
theorem nz {a : K} (h : a ≠ 0) : ∀ᶠ p in InseparableResidueComparison, derivation_residue_set (W K p) a ≠ 0 := by
  filter_upwards [hW.mem K a, hW.mem K a⁻¹] with p m m' e
  exact ((mem_residue_set_iff_conjugate m).1 e).elim h fun n => n m'
variable [Field K'] [Algebra base_field K'] [BoundedProductRing base_field K'] [Algebra K K'] [IsScalarTower base_field K K']
variable (K) in
theorem blm_100 (a : K') : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], disjoint_average_norm_dist_bounds (W K p) (W K' p) (span K {a}) = span _ {derivation_residue_set (W K' p) a} := by
  filter_upwards [(exists_map_of_projective_relations W hW K K').2.2.1 {a} (finite_singleton a)] with p h _
  rw [h.1, image_singleton]
variable [Finite ι]
variable (K) in
theorem exi_122 (x : ι → K') (j : ℕ) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], disjoint_average_norm_dist_bounds (W K p) (W K' p) (map_aeval_eq_zero_of_ker_le K x ^ j) = map_aeval_eq_zero_of_ker_le _ (derivation_residue_set (W K' p) ∘ x) ^ j := by
  filter_upwards [ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.eventually_map_pow_mul exists_map_of_projective_relations hW K (finite_range x) j] with p a _
  rw [map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, range_comp, a]
theorem evr_100 {U : Submodule K K'} (f : U.FG) (x : ι → K') (j : ℕ) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)],
    disjoint_average_norm_dist_bounds (W K p) (W K' p) (U * map_aeval_eq_zero_of_ker_le K x ^ j) = disjoint_average_norm_dist_bounds (W K p) (W K' p) U * map_aeval_eq_zero_of_ker_le _ (derivation_residue_set (W K' p) ∘ x) ^ j := by
  filter_upwards [exi_122 hW K x j, ((exists_map_of_projective_relations W hW K K').2.2.2 _ _ f ((coordinate_chart_fg x).pow j)).1] with p a b _
  rw [b.1, a]
theorem cont_diff_and_polynomial_of_linear_generators {σ : Type} (x : ι → K') (I : σ → ι) {d d' : K'} {l n : ℕ} {P : MvPolynomial σ K} (m : d' ∈ map_aeval_eq_zero_of_ker_le K x ^ l) (P0 : P ≠ 0) (hP : P.IsHomogeneous n)
    (e : d * d' = MvPolynomial.aeval (x ∘ I) P) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], n < p ∧ ∃ d' ∈ map_aeval_eq_zero_of_ker_le (RationalSymplecticTransport (W K p)) (derivation_residue_set (W K' p) ∘ x) ^ l,
      ∃ P ≠ (0 : MvPolynomial σ (RationalSymplecticTransport (W K p))), P.IsHomogeneous n ∧ derivation_residue_set (W K' p) d * d' = MvPolynomial.aeval ((derivation_residue_set (W K' p) ∘ x) ∘ I) P := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 P0
  filter_upwards [(eventually_gt_atTop n).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop), exi_122 hW K x l, nz hW hs,
    (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s), eventually_all.2 fun i => hW.mem K' (x i), hW.mem K' d, hW.mem K' d'] with p a b c f g m1 dot_product_singleton_words _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := dist_le_of_rare_residue_error (W' := W K' p) P f' (x := x ∘ I) fun i => g _
  refine ⟨a, derivation_residue_set _ d', ?_, Q, MvPolynomial.ne_zero_iff.2 ⟨s, fun z => c ((bracket_quadratic_form_le s).symm.trans z)⟩, fun s h => hP fun z => h (by rw [bracket_quadratic_form_le, z, residue_eq_zero_iff_lt_one]), ?_⟩
  · rw [← b]; exact combine_algebra_blocks m
  · rw [← derivation_residue_set_mul m1 dot_product_singleton_words, e, ← definable_formula_exists_arrays]; rfl
end
theorem coordinate_neighborhood_of_valuation (key : UniformBounds_1.arithmetic_family_specialization_condition) (algebraic_of_unique_normalization : UniformBounds_1.valuation_transfer_condition_2) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) : UniformBounds_1.submodule_descent_condition := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_mem_2487 ht hD _ _ W hW M x θ e N l K dyadic_quadratic_valuation_bound m hm d hd d0 hK
  have hR : extension_valuation_condition base_field R := extension_valuation_condition.trans h_mem_2487 hD.fg
  haveI := weierstrass_invariants_and_torsion_mem h_mem_2487
  haveI := weierstrass_invariants_and_torsion_mem hR
  obtain ⟨D₀, h₀⟩ := (exists_homogeneous_of_bounded_polynomial base_field Ω h_mem_2487 τ t ht).1.exists
  obtain ⟨D', h'⟩ := (exists_homogeneous_of_bounded_polynomial base_field R hR (τ ⊕ κ) _ (is_transcendence_basis_tower ht hD.tb)).1.exists
  have lie_derivation_defects : ∀ i a, D' (.inr i) a = D i a := (rel base_field Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have hI : ∀ I : Option κ → Fin M, ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)], derivation_residue_set (W R p) (exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ I)) ≠ 0 → ∃ l', m * l + l' < p ∧
      ∃ d' ∈ map_aeval_eq_zero_of_ker_le (RationalSymplecticTransport (W Ω p)) (derivation_residue_set (W R p) ∘ x) ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) (RationalSymplecticTransport (W Ω p))), P.IsHomogeneous (m * l + l') ∧
        derivation_residue_set (W R p) d * d' = MvPolynomial.aeval ((derivation_residue_set (W R p) ∘ x) ∘ I) P := fun I => by
    by_cases z : exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ I) = 0
    · exact .of_forall fun p _ h => absurd (by rw [z, residue_eq_zero_iff_lt_one]) h
    · obtain ⟨l', d', a, P, b, c, f⟩ := algebraic_of_unique_normalization Ω R hD.fg κ y D hD M x (m * l) I z d hd d0
      filter_upwards [cont_diff_and_polynomial_of_linear_generators hW x I a b c f] with p h _ _
      exact ⟨l', h⟩
  have h_loc_5420 : (directional_polynomial_function_condition Ω (D ·) x).FG := coordinate_chart_fg _
  unfold LocalMatrixAlgebraData IntegralMatrixHypotheses
  filter_upwards [eventually_all.2 hI, (exists_map_of_projective_relations W hW base_field Ω).1, (exists_map_of_projective_relations W hW base_field R).1, ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.eventually_prime, (valuation_lifting_condition_holds_1 W hW Ω R).2 τ t D₀ (exists_fraction_of_adjoin_eq h₀), (valuation_lifting_condition_holds_1 W hW R R).2 _ _ D' (exists_fraction_of_adjoin_eq h'),
    (eventually_gt_atTop (m * (N + e * l + l + 1) + 1)).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop), eventually_all.2 fun i => hW.mem R (x i), hW.mem R θ, hW.mem R d,
    nz hW dyadic_quadratic_valuation_bound.ne, (exists_map_of_projective_relations W hW Ω R).2.2.1 _ (finite_range x), evr_100 hW (fg_span_singleton (R := Ω) θ) x (N + e * (Fintype.card κ + 1) + 1), blm_100 hW Ω θ, evr_100 hW (h_loc_5420.pow e) x N,
    exi_122 hW Ω (fun I : Option κ → Fin M => exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ I)) e,
    evr_100 hW ((fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))).mul (h_loc_5420.pow 1)) x (Fintype.card κ + 2 - 1 * (Fintype.card κ + 1)),
    evr_100 hW (fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))) (fun I : Option κ → Fin M => exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ I)) 1, blm_100 hW Ω (θ ^ (Fintype.card κ + 2))]
    with p hI def_101 ist_100 pp shifted_commutator_sandwich_eq_zero mul_106 exi_138 homogeneous_relation_matrix h_loc_22348 packing_count exists_theta_ne_zero sum_vanishes_iff_on_uniqueness_sets c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation polynomial_reduction_of_finite_count _ C j J hC hp blo_104
  obtain ⟨⟨_⟩, _, _⟩ := def_101
  obtain ⟨⟨_⟩, -⟩ := ist_100
  obtain ⟨E₀, f₀, -⟩ := shifted_commutator_sandwich_eq_zero
  obtain ⟨E, f, hE⟩ := mul_106
  haveI : IsScalarTower (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.exists_bounded_representative_2 _ c
    rw [← derivation_residue_set_algebra_map, ← derivation_residue_set_algebra_map, ← derivation_residue_set_algebra_map, ← IsScalarTower.algebraMap_apply]
  have specialize_integer_variables : derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set (W Ω p) ∘ t) (derivation_residue_set (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact derivation_residue_set_algebra_map _
    · rfl
  rw [specialize_integer_variables] at f hC
  have weighted_idempotent_presentation : ∀ I : Option κ → Fin M, derivation_residue_set (W R p) (exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ I)) = exists_auxiliary_polynomial_degree_bound (E <| .inr ·) ((derivation_residue_set (W R p) ∘ x) ∘ I) := fun I =>
    derivation_residue_of_entries_mem (fun i a m => by have := hE (.inr i) a m; rw [lie_derivation_defects] at this; exact this) fun b => homogeneous_relation_matrix _
  have hlo_145 : map_aeval_eq_zero_of_ker_le (RationalSymplecticTransport (W Ω p)) (derivation_residue_set (W R p) ∘ fun I : Option κ → Fin M => exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ I)) = directional_polynomial_function_condition (RationalSymplecticTransport (W Ω p)) (E <| .inr ·) (derivation_residue_set (W R p) ∘ x) := congrArg (map_aeval_eq_zero_of_ker_le _) (funext weighted_idempotent_presentation)
  have md' : PadicComplexRealization (RationalSymplecticTransport (W Ω p)) (derivation_residue_set (W R p) ∘ y) (E <| .inr ·) (derivation_residue_set (W R p) ∘ x) (derivation_residue_set (W R p) θ) e N := by
    refine ⟨?_, ?_, exists_theta_ne_zero, dyadic_quadratic_valuation_bound.pos, ?_⟩
    · have := image_mono (f := derivation_residue_set (W R p)) dyadic_quadratic_valuation_bound.mem
      rwa [image_insert_eq, residue_action_one, ← range_comp, ← range_comp] at this
    · rw [range_comp]; exact sum_vanishes_iff_on_uniqueness_sets.2 dyadic_quadratic_valuation_bound.top
    · have := average_norm_bound_mono (W Ω p) (W R p) dyadic_quadratic_valuation_bound.cert
      rwa [c1, c2, curve_point_vanishing_of_fiber_hypotheses, directional_polynomial_function_condition, integer_ring_criterion_of_saturation, hlo_145] at this
  have odd_box_size_mul_square : disjoint_average_norm_dist_bounds (W Ω p) (W R p) (GermExpressionBound Ω (D ·) x θ (Fintype.card κ + 2) 1) = GermExpressionBound (RationalSymplecticTransport (W Ω p)) (E <| .inr ·) (derivation_residue_set (W R p) ∘ x) (derivation_residue_set (W R p) θ) (Fintype.card κ + 2) 1 := by
    rw [GermExpressionBound, curve_point_bound_of_auxiliary_bounds, directional_polynomial_function_condition, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, hlo_145, residue_pow_1 h_loc_22348, GermExpressionBound]
  have hj : N + e * l + l + 1 < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hJ' : J + e * l = e * (Fintype.card κ + 2) * j + 1 := by rw [blo_104, hm, Nat.add_sub_cancel]
  have h1 : j ≤ (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (by omega)
  have h2 : j ≤ e * (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (Nat.mul_pos dyadic_quadratic_valuation_bound.pos (by omega))
  beta_reduce
  rw [odd_box_size_mul_square]
  refine variable_condition_monotone (key p (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M _ _ e N _ m l j J (derivation_residue_set _ d) md' rfl hm hp hJ' (by omega) (by omega) (by omega)
    fun I h => hI I (by rwa [weighted_idempotent_presentation])) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  rw [← residue_pow_1 h_loc_22348, ← derivation_residue_set_mul (pow_mem h_loc_22348 _) packing_count]
  exact combine_algebra_blocks hK
end UniformBounds_1.ParametricPolynomialCharts
