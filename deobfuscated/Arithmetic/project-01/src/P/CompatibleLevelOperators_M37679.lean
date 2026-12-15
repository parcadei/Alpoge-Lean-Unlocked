import P.IntegralMatrixHypotheses_M67406
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.ValuedMatrixCriterion_M03370

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)
theorem extension_valuation_condition.weierstrass_invariants_and_torsion_mem {K : Type} [Field K] [Algebra base_field K] (h : extension_valuation_condition base_field K) : BoundedProductRing base_field K :=
  { prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem OrthogonalTripotentDecomposition.exists_fraction_of_adjoin_eq {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : OrthogonalTripotentDecomposition z D) : DifferentialGeneratingSystem z D :=
  ⟨h.dual, h.tb.1, h.fin, h.coefficient_property_of_finite_expansion⟩
theorem normalized_homogeneous_evaluation_eq_one {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] {y : κ → R} {D : κ → Derivation Ω R R} (h : OrthogonalTripotentDecomposition y D) :
    exists_auxiliary_polynomial_degree_bound (D ·) (Option.elim · 1 y) = 1 := by
  rw [exists_auxiliary_polynomial_degree_bound, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm]
  refine Eq.trans (congrArg Matrix.det (show _ = Matrix.fromBlocks 1 0 (.of fun _ => y) 1 from ?_)) (by rw [Matrix.det_fromBlocks_zero₁₂]; simp)
  ext (a | a) (b | b) <;> simp [h.dual, Matrix.one_apply]
theorem span_products_eq_product_spans {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) {n : ℕ} (g : Fin n → R) :
    span Ω (range fun J : I → Fin n => ∏ i, ι i (g (J i))) = ∏ i, (map_aeval_eq_zero_of_ker_le Ω g).map (ι i).toLinearMap := by
  simp only [map_aeval_eq_zero_of_ker_le, Submodule.map_span]
  rw [Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨J, e⟩ => ⟨_, fun i => ⟨_, ⟨J i, rfl⟩, rfl⟩, e⟩, fun ⟨f, p, e⟩ => ?_⟩
  choose c q r using p
  choose J s using q
  exact ⟨J, (Finset.prod_congr rfl fun i _ => (congrArg (ι i) (s i)).trans (r i)).trans e⟩

section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra base_field Ω] [Algebra Ω R] [Algebra base_field R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
  (W : CompatibleLieCongruences base_field) (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (E V : Submodule Ω R) (K : ℕ → Submodule Ω R) (p : ℕ)
def IteratedIdealBounds [LocalAutomorphismCompatibility (W Ω p) (W R p)] (C : RationalSymplecticTransport (W R p) →+ RationalSymplecticTransport (W R p)) (J : ℕ) (F : ℕ → Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p))) (n : ℕ → ℕ) : Prop :=
  F 0 = disjoint_average_norm_dist_bounds _ _ E ∧ ∀ a, n a ≤ ρ ∧ disjoint_average_norm_dist_bounds _ _ E ≤ F a ∧ F a ≤ disjoint_average_norm_dist_bounds _ _ V ∧ matrix_row_condition p (derivation_residue_set _ ∘ y) C (F a ^ (J - n a) * disjoint_average_norm_dist_bounds _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def CompatibleLevelOperators (G : Set R) : Prop := ∃ (_ : LocalAutomorphismCompatibility (W Ω p) (W R p)) (C : _) (j J : ℕ) (F : _) (n : _), CartierOperatorData p (derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧ p = m * j + 1 ∧
  J + N = (m - 1) * j + 1 ∧ IteratedIdealBounds W y ρ E V K p C J F n ∧ G = exists_finite_iterate_representatives W V p (F ρ)
end
theorem intermediate_field_submodule_condition_2 : intermediate_field_span_condition_2 := by
  intro exists_homogeneous_of_bounded_polynomial _ pow model cert init fin differential_span_of_derivation_stability coordinate_neighborhood_of_valuation span_mul_mono weighted_dot_difference uniform_submodule_bound_of_valuation Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt W hW
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  obtain ⟨M, x, θ, e, N, dyadic_quadratic_valuation_bound⟩ := model Ω R exists_map_of_commuting_action.fg κ y D exists_map_of_commuting_action gt
  obtain ⟨m, hm⟩ : ∃ m, m = e * (Fintype.card κ + 2) + 1 := ⟨_, rfl⟩
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos dyadic_quadratic_valuation_bound.pos (Nat.succ_pos _))
  have matrix_reduction_of_auxiliary_bounds := (cert Ω R exists_map_of_commuting_action.fg κ y D exists_map_of_commuting_action M x θ e N dyadic_quadratic_valuation_bound).2
  obtain ⟨V, hV⟩ : ∃ V : Submodule Ω R, ∀ g, g ∈ V ↔ PairedRepresentationBounds D m (fun _ => 1) g := ⟨_, fun _ => mem_valuation_submodule_iff⟩
  have definable_iterate_growth_bounds : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R exists_map_of_commuting_action.fg κ y D exists_map_of_commuting_action Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (coordinate_chart_fg μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have definable_relation_of_terms := h_loc_11233.trans exists_map_of_commuting_action.fg
  obtain ⟨D₀, f₀, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field Ω h_loc_11233 τ t tb).1
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial base_field R definable_relation_of_terms _ _ (is_transcendence_basis_tower tb exists_map_of_commuting_action.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, mollify_support_and_fderiv, d0, transform_generated_degree⟩ := differential_span_of_derivation_stability Ω R exists_map_of_commuting_action.fg κ y D exists_map_of_commuting_action M x θ e N dyadic_quadratic_valuation_bound τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.exists_valuation_adapted_coordinates f' c).1 a).symm⟩) definable_iterate_growth_bounds (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have complex_function_space : ∀ i ≤ ρ, (K i).FG := fun i h => (germ_expression_bound_fg _ x θ _ _).of_le (hK i h)
  have vanishing_of_monomial_relations := span_mul_mono Ω R τ κ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt W hW m m1 (e * l) ρ V K definable_iterate_growth_bounds hV fun i h => ⟨complex_function_space i h, fun g p => wt i ▸ matrix_reduction_of_auxiliary_bounds _ _ (sd i h) g (hK i h p)⟩
  have ld := coordinate_neighborhood_of_valuation Ω R τ κ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt W hW M x θ e N l (K 0) dyadic_quadratic_valuation_bound m hm d mollify_support_and_fderiv d0 transform_generated_degree
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init base_field Ω R τ κ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt M x θ e N dyadic_quadratic_valuation_bound (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose h_loc_24946 augmented_witt_coordinate h_loc_12618 preserves_sum_symplectic_forms extend_matrix_subspace _ hK' using fun i : Fin (ρ + 1) =>
    init base_field Ω R τ κ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt M x θ e N dyadic_quadratic_valuation_bound _ _ (sd i i.is_le) _ (hK i i.is_le)
  have restricted_exponent_type : GermExpressionBound Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ matrix_reduction_of_auxiliary_bounds _ 1 (by omega) g p)
  have h_loc_6950 : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ GermExpressionBound Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J blo_104 using fun o : Option κ => dyadic_quadratic_valuation_bound.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [GermExpressionBound, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ directional_polynomial_function_condition Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext blo_104)).trans (normalized_homogeneous_evaluation_eq_one exists_map_of_commuting_action)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ map_aeval_eq_zero_of_ker_le Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize GermExpressionBound Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ restricted_exponent_type h_loc_6950
  have ev := weighted_dot_difference Ω R τ κ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt W hW m m1 (e * l) ρ E V K D' f' definable_iterate_growth_bounds ρV restricted_exponent_type ch vanishing_of_monomial_relations ld
  obtain ⟨lb, b, -, hb⟩ := ((finite_range b₀).union (finite_iUnion fun i => finite_range (augmented_witt_coordinate i))).fin_param
  have exists_theta_ne_zero := pow_ne_zero (Fintype.card κ + 2) dyadic_quadratic_valuation_bound.ne
  have x1 := h_loc_6950 1 (dyadic_quadratic_valuation_bound.mem (.inl rfl))
  have := h_loc_11233.weierstrass_invariants_and_torsion_mem
  have := definable_relation_of_terms.weierstrass_invariants_and_torsion_mem
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, CompatibleLevelOperators W t y m (e * l) ρ E V K p G) → CompatibleLevelOperators W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, CompatibleLevelOperators W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨restricted_exponent_type a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨restricted_exponent_type a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG exists_ring_maps_with_nilpotent_images using key
  have ex : ∀ᶠ p in InseparableResidueComparison, p % m = 1 → CompatibleLevelOperators W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations W hW Ω R).1, (ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations W hW base_field R).1, (ValuedFieldExtensions_3.valuation_tuple_relation.valuation_lifting_condition_holds_1 W hW R R).2 _ _ D' f'.exists_fraction_of_adjoin_eq, ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.eventually_prime,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp eta_100 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 p (RationalSymplecticTransport (W base_field p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (eta_100.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact exists_ring_maps_with_nilpotent_images p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, definable_iterate_growth_bounds, fun z => exists_theta_ne_zero (by simpa [z] using x1), restricted_exponent_type, top_unique (dyadic_quadratic_valuation_bound.top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a h =>
    ⟨_, h_loc_6950 a h, _, x1, by rw [mul_one, mul_div_cancel_left₀ _ exists_theta_ne_zero]⟩)), fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩
  have determinant_product_equations_of_pos := uniform_submodule_bound_of_valuation Ω R τ κ t y D h_loc_11233 tb exists_map_of_commuting_action exists_iterate_stable_prime_subset gt W hW I L ι exists_uniform_valuation_bound_of_is_algebraic V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, Num_100 base_field t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule base_field L, U.FG ∧ span Ω U = ∏ i, (map_aeval_eq_zero_of_ker_le Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, Num_100 base_field t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (span_products_eq_product_spans ι g), fun f q => mem_iff_prime_power_window.1
      (Submodule.span_le.2 (range_subset_iff.2 fun J => mem_iff_prime_power_window.2 ((h J).mono le_rfl r)) q)⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_left) (h₀ L ι exists_uniform_valuation_bound_of_is_algebraic)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule base_field L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, Num_100 base_field t y ι (m * (e * l + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (augmented_witt_coordinate i)) _).trans subset_union_right) (q L ι exists_uniform_valuation_bound_of_is_algebraic)
      exact ⟨U, fun _ => ⟨complex_function_space i h, u1, by rw [mem_subfield_of_algebraic_sequence, extend_matrix_subspace], c, wt i ▸ triple_sub_one_mul_eq_zero⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 h_loc_5357 using this
  have it : ∀ a, ∃ M : Submodule base_field L, M.FG ∧ (∀ g ∈ M, Num_100 base_field t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      IntegralMatrixHypotheses W t y m (e * l) fun p _ C J => ∀ F n, IteratedIdealBounds W y ρ E V K p C J F n → finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono restricted_exponent_type) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(determinant_product_equations_of_pos M₀ definable_iterate_growth_bounds a1).1 E restricted_exponent_type a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (determinant_product_equations_of_pos M definable_iterate_growth_bounds u1).2 m m1 (e * l) ρ _ lb b K 𝒦 (t₀.trans (hb ▸ subset_union_left)) vanishing_of_monomial_relations h_loc_5357 mem_subfield_of_algebraic_sequence
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [triple_sub_one_mul_eq_zero, v3] with p h h' _ C j J c1 c2 curve_point_vanishing_of_fiber_hypotheses F n q
      exact h' C j J c1 c2 curve_point_vanishing_of_fiber_hypotheses _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 curve_point_vanishing_of_fiber_hypotheses F n q)
  obtain ⟨M, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(mem_subfield_of_algebraic_sequence g q).1.mono (by omega) subset_rfl, (mem_subfield_of_algebraic_sequence g q).2⟩, ?_⟩
  filter_upwards [triple_sub_one_mul_eq_zero, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, curve_point_vanishing_of_fiber_hypotheses, q, h_loc_16674⟩ := h' pm
  change finite_index_span_condition W ι p (G p) M
  rw [h_loc_16674, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 curve_point_vanishing_of_fiber_hypotheses F n q
end UniformBounds_1
