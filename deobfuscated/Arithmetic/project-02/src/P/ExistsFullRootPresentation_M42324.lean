import P.ExistsIterateStablePrimeSubset_M82190
import P.Core_M22239

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities

open Module IntermediateFieldIndependence_2 RingExpr IntegralZeroSetBounds Data_1 DynamicalSetting_1 Filter IntermediateField NumberField
open scoped Classical

variable {g s M N : ℕ}

theorem MarkedFrame.curve_field_ultrafilter_transfer (sp : IntegralZeroSetBounds.EquivariantRadialContraction) {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀]
    [Field F₀] [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀]
    [∀ i, IsCurveFunctionField k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hl : TwoPointTestFunction U φ Φ) {σ : ∀ i, Place_1 k₀ F₀ → Place_1 k (F i)}
    (hσ : PlaceSpecialization U φ Φ σ) {X : ∀ i, Frame k (F i)} {D : MarkedFrame k₀ F₀ g s M} (hX : ∀ᶠ i in U, (X i).x = Φ i D.X.x)
    (h : D.PolynomialBranchConditions N) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).PolynomialBranchConditions N ∧
      (D.push (X i) (φ i) (Φ i) (σ i)).exists_integral_matrix_of_real_roots = D.exists_integral_matrix_of_real_roots.map (φ i) := by
  have definable_of_prime_presentations (w) := (sp.filtered_piece_le_homogeneous_image I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ w).2 (h.prime_matrix_condition_of_siegel_geometry ▸ h.two)
  filter_upwards [map_derivation_bound hσ D.Q D.f₁, map_derivation_bound hσ D.Q D.f₂, map_derivation_bound hσ D.Q D.p, map_derivation_bound hσ D.Q fun j => D.X.D (D.p j),
    map_derivation_bound hσ D.Q D.q, eventually_place_values_eq hσ hX D.Q, hX,
    eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.p j),
    (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2, (sp.intermediate_field_differential_condition I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ s D.b).1,
    eventually_place_range_eq sp hl hσ hX h.eq_zero_of_grid_vanishing, eventually_constant_adjoin_rank sp hl hX, definable_of_prime_presentations 1 (by omega) _ _ h.one, definable_of_prime_presentations 2 (by omega) _ _ h.exists_hermitian_quadratic_potential,
    definable_of_prime_presentations 7 (by omega) _ _ h.p, definable_of_prime_presentations 17 (by omega) _ _ h.q] with i h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190 h_lt_382
  simp only [← h7, (X i).hD, mul_one] at h_loc_9582
  refine ⟨⟨h.two, h_loc_102.trans h.prime_matrix_condition_of_siegel_geometry, hlo_156.mpr h.branch, h_loc_5274, ?_, h13, h_le_3817, h_lt_190, h_lt_382⟩, ?_⟩
  · have := h.exists_integral_tuple_of_valuation_bound
    simp only [InvariantPairApproximation, ← h12] at this
    exact this
  · simp only [MarkedFrame.exists_integral_matrix_of_real_roots, MarkedFrame.push, RootEnumerationCertificate.map, h1, h2, h3, h5, abv_100, h_loc_9582, h4]

def normalized_place_data (Z : Finset base_field) (y : AbsoluteValue base_field ℝ → ℝ) (V : ℝ) : Prop := valued_extension_condition.number_field_descent fun E _ _ _ =>
  ∀ T : Ext E, (∀ a ∈ Z, GeneratedFunctionAlgebra E a) → absolute_value_profile_condition T y ∧ T.lie_word_functional_of_graph_condition y = finrank ℚ E * V

section DerivationEmbeddingInvariance

variable (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {φ : I → K → base_field} {κ : Type} [Finite κ] {a : κ → K} (hφ : EventuallyFieldHom U (B := fun _ => base_field) φ)
  (ha : Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K)
include cartan_sum_bracket_generators hφ ha

theorem eventually_normalized_place_data {f : supported_on K → ℝ} (hf : EvenFourPointInequality ⊤ f) : ∀ᶠ i in U, ∃ Z V, normalized_place_data Z (fun v => f ⟨base_field, φ i, v⟩) V := by
  obtain ⟨S, T, -, -, hS, hT, h⟩ := hf
  filter_upwards [cartan_sum_bracket_generators.totals I U K φ κ a hφ ha S T hS hT _ h] with i hi
  exact ⟨(S ∪ T).image (φ i), _, fun E _ _ _ T' int_109 => hi E T' fun c hc => int_109 _ (Finset.mem_image_of_mem _ hc)⟩

theorem absolute_value_comparison_of_extension_tests (ad : ValuationNormMeanHypotheses) (hp : valued_extension_condition.AbsoluteValueExtensionLaws) (exists_injective_matrix_extension : translated_threshold_height_condition) {f₁ f₂ f₃ : supported_on K → ℝ} (h₁ : EvenFourPointInequality ⊤ f₁)
    (h₂ : EvenFourPointInequality ⊤ f₂) (h₃ : EvenFourPointInequality ⊤ f₃) (n₁ n₂ n₃ : ℤ)
    (h : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ i : K →+* Ω,
      0 ≤ n₁ * mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => f₁ ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩) + n₂ * mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => f₂ ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩) +
        n₃ * mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => f₃ ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, normalized_place_data Z₁ (fun v => f₁ ⟨base_field, φ i, v⟩) V₁ →
      normalized_place_data Z₂ (fun v => f₂ ⟨base_field, φ i, v⟩) V₂ → normalized_place_data Z₃ (fun v => f₃ ⟨base_field, φ i, v⟩) V₃ →
        -(ε * ht (fun t => φ i (a t)) + C) ≤ n₁ * V₁ + n₂ * V₂ + n₃ * V₃ := by
  have tr := cartan_sum_bracket_generators.trop K ⊤
  obtain ⟨C, Z, -, hC⟩ := cartan_sum_bracket_generators.transfer I U K φ κ a hφ ha ⊤ _
    (tr.add _ _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂)) (tr.int _ n₃ h₃)) (fun L Ω _ _ _ t hB i => by
      have m := (ad.mean L Ω t hB).valuation_extension_condition_77
      have is_term_sum := (cartan_sum_bracket_generators.valuation_matrix_of_block_normal_form K L Ω t hB i).1 ⊤
      have e1 := m.add _ _ (is_term_sum _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂))) (is_term_sum _ (tr.int _ n₃ h₃))
      have e2 := m.add _ _ (is_term_sum _ (tr.int _ n₁ h₁)) (is_term_sum _ (tr.int _ n₂ h₂))
      exact (h L Ω t hB i).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _ (m.smul n₁ _ (is_term_sum _ h₁))
        (m.smul n₂ _ (is_term_sum _ h₂)))) (m.smul n₃ _ (is_term_sum _ h₃)))).symm) ε hε
  refine ⟨C, hC.mono fun i hi Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, int_109⟩ := exists_common_field_of_definition hp (Z.image (φ i) ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := exists_injective_matrix_extension E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => int_109 x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => int_109 x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => int_109 x (by simp [hx])
  have h1 := (hi E T fun c hc => int_109 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ n₁ b₁).1 (s2 _ n₂ b₂).1
  rw [(s1 _ _ d1 (s2 _ n₃ b₃).1).2.1, d2, (s2 _ n₁ b₁).2, (s2 _ n₂ b₂).2, (s2 _ n₃ b₃).2, c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

end DerivationEmbeddingInvariance

theorem sum_finite_places_le_complexity {E : Type} [Field E] [NumberField E] [Algebra E base_field] (T : Ext E)
    {y : AbsoluteValue base_field ℝ → ℝ} (h : absolute_value_profile_condition T y) (h0 : ∀ v, 0 ≤ y v) (S : Finset (FinitePlace E)) :
    ∑ v ∈ S, y (T.fin v) ≤ T.lie_word_functional_of_graph_condition y := by
  rw [Ext.lie_word_functional_of_graph_condition, finsum_eq_sum_of_support_subset (s := S ∪ h.toFinset) _ fun v wed_100 =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset h).mpr wed_100))]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => h0 _).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)))

def LatticeSpanningWitness (g N : ℕ) {K : Type} [Field K] [Algebra base_field K] (X : Frame base_field K) (b : Fin s → base_field) (A : ℝ) : Prop :=
  ∃ (V₁ V₂ V₃ : ℝ) (Z : Finset base_field), FiniteSetWithZeroAndFinset X b N 1 V₁ ∧ FiniteSetWithZeroAndFinset X b N 2 V₂ ∧ 4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + A ∧
    (g - 1) * V₃ ≤ (2 * g + 1) * (V₂ - V₁) + A ∧ valued_extension_condition.number_field_descent fun E _ _ _ => ∀ (T : Ext E)
      (S : Finset (FinitePlace E)) (y : FinitePlace E → ℝ), (∀ a ∈ Z, GeneratedFunctionAlgebra E a) →
        (∀ v ∈ S, complex_realization_condition g (T.fin v) X b N (y v)) → ∑ v ∈ S, y v ≤ finrank ℚ E * V₃

theorem LatticeSpanningWitness.mono {K : Type} [Field K] [Algebra base_field K] {X : Frame base_field K} {b : Fin s → base_field} {A A' : ℝ}
    (h : LatticeSpanningWitness g N X b A) (hA : A ≤ A') : LatticeSpanningWitness g N X b A' := by
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V₁, V₂, V₃, Z, h1, h2, by linarith, by linarith, h5⟩

structure PolynomialFieldModel (g n N s : ℕ) (A₀ : ℝ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : Algebra F base_field]
  [i₃ : Field K]
  [i₄ : Algebra base_field K]
  [i₅ : IsCurveFunctionField base_field K]
  C : GaloisEquivariantPlaneData F K n
  X : Frame base_field K
  b : Fin s → base_field
  e : ∀ w, Fin (dim g w) → K
  fixed : FunctionFieldFrameBounds g 2 2 N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)

attribute [instance] PolynomialFieldModel.i₁ PolynomialFieldModel.i₂ PolynomialFieldModel.i₃ PolynomialFieldModel.i₄ PolynomialFieldModel.i₅

variable {n : ℕ} {A₀ : ℝ}

def PolynomialFieldModel.a (c : PolynomialFieldModel g n N s A₀) : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s → base_field :=
  Sum.elim (fun t => c.C.G.coeff (box t)) c.b

variable (k : NormalLevelSubgroup) (no : finite_support_field_condition) (eigenvalue_valuation_eq_of_integral_left_mul : Val.EquivariantRadialContraction) (hp : valued_extension_condition.AbsoluteValueExtensionLaws) (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) (sp : IntegralZeroSetBounds.EquivariantRadialContraction)
  (h_arg_14089 : trace_bound_valuation_extension_condition) (hermitian_pairing_eq_twice_norm_sq : witt_minpoly_parameter_inequality) (exists_nonarchimedean_approximation : wronskian_product_span_inclusion) (reindex_sigma_of_admissible : sta_100)
include k no eigenvalue_valuation_eq_of_integral_left_mul hp cartan_sum_bracket_generators sp h_arg_14089 hermitian_pairing_eq_twice_norm_sq exists_nonarchimedean_approximation reindex_sigma_of_admissible

theorem exists_bounded_tensor_extension (U : Ultrafilter ℕ) (c : ℕ → PolynomialFieldModel g n N s A₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, LatticeSpanningWitness g (33 * N ^ 2) (c i).X (c i).b (ε * ht (c i).a + C) := by
  have re := polynomial_elimination_condition_holds k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership
  have chart_linear_comp_eq_transition := intermediate_valuation_law_1 k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.valuation_compatibility_16 re (absolute_value_restriction_law k.has_100 eigenvalue_valuation_eq_of_integral_left_mul re)
    (absolute_value_comparison_law k.has_100 eigenvalue_valuation_eq_of_integral_left_mul eigenvalue_valuation_eq_of_integral_left_mul.absolute_value_compatibility_18 (absolute_value_extension_law eigenvalue_valuation_eq_of_integral_left_mul.poly) re)
  have exists_injective_matrix_extension := height_sum_condition_holds eigenvalue_valuation_eq_of_integral_left_mul.valuation_compatibility_16 hp
  have exists_uniform_exponent_for_matrix_coefficients := global_height_condition_of_filtration k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership cartan_sum_bracket_generators.exists_complementary_rank_minor
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.exists_of_small_exception ℕ U base_field (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n _ (fun t i => (c i).a t) (fun i => (c i).C.energy_gap_le_perturbed_norm_sq) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := exists_box_index μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IsCurveFunctionField.is_alg_closed F₀
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (a₀ (.inr j))) = (c i).b ∧
      (fun t => φ i (a₀ t)) = (c i).a := hz.mono fun i h => ⟨funext h.1, funext fun j => h.2 _, funext h.2⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := valuation_height_condition_holds k.has_100 sp (matrix_place_estimate cartan_sum_bracket_generators.exists_complementary_rank_minor (submodule_absolute_value_bound k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership re)
    (valuation_restriction_condition_holds_6 k.has_100 eigenvalue_valuation_eq_of_integral_left_mul eigenvalue_valuation_eq_of_integral_left_mul.absolute_value_compatibility_18 re)) ℕ U k₀ F₀ base_field _ φ Φ hl g 2 2 N N z₀ s (fun j => a₀ (.inr j))
    (fun i => (c i).X) (fun i => (c i).e) (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨σ, hσ⟩ := sp.exists_finsupp_finite_place_exponents ℕ U k₀ F₀ base_field _ φ Φ hl
  obtain ⟨M, Q, hQ⟩ := real_absolute_value_estimate k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership k₀ F₀ X₀ s _ hf.branch (33 * N ^ 2)
  obtain ⟨⟨f₁, h₁⟩, hw⟩ := exists_filtered_section_pair sp X₀ hf.prime_matrix_condition_of_siegel_geometry hf.low.1
  obtain ⟨f₂, h₂⟩ := hw 2 le_rfl
  obtain ⟨p, h₇⟩ := hw 7 (by omega)
  obtain ⟨q, h_arg_2642⟩ := hw 17 (by omega)
  let D : MarkedFrame k₀ F₀ g s M := ⟨X₀, fun j => a₀ (.inr j), Q, f₁, f₂, p, q⟩
  have hD : D.PolynomialBranchConditions (33 * N ^ 2) := ⟨hf.low.1, hf.prime_matrix_condition_of_siegel_geometry, hf.branch, hQ,
    le_trans (eventual_invariant_pair_approximation hf.card 32).1 (by nlinarith [Nat.le_mul_self N]), h₁, h₂, h₇, h_arg_2642⟩
  obtain ⟨t₁, t₂, t₃⟩ := D.exists_integral_matrix_of_real_roots.four_point_inequalities cartan_sum_bracket_generators (nonnegative_absolute_value_estimate cartan_sum_bracket_generators (global_height_condition_holds cartan_sum_bracket_generators))
  have base (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (hB : TrivialPolynomialReduction L t) (i : k₀ →+* Ω) :
      ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : IsCurveFunctionField Ω F) (D' : MarkedFrame Ω F g s M), D'.PolynomialBranchConditions (33 * N ^ 2) ∧
        D'.exists_integral_matrix_of_real_roots = D.exists_integral_matrix_of_real_roots.map i := by
    have := hB.closed
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend k₀ F₀).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ k₀ F₀ Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.exists_finsupp_finite_place_exponents _ _ k₀ F₀ Ω _ _ _ hl
    obtain ⟨x, h⟩ := (MarkedFrame.curve_field_ultrafilter_transfer sp hl hσ hX hD).exists
    exact ⟨F', _, _, inferInstance, _, h⟩
  obtain ⟨C₁, hC₁⟩ := absolute_value_comparison_of_extension_tests cartan_sum_bracket_generators hl.const halg k.valuation_group_data hp exists_injective_matrix_extension t₁ t₂ t₃ (4 - 5 * g) g 0 (fun L Ω _ _ _ t hB i => by
    obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
    have := exists_iterate_stable_prime_subset k h_arg_14089 cartan_sum_bracket_generators sp re chart_linear_comp_eq_transition reindex_sigma_of_admissible hB h1 no (matrix_valuation_transfer k.valuation_group_data h_arg_14089 cartan_sum_bracket_generators chart_linear_comp_eq_transition) hermitian_pairing_eq_twice_norm_sq
    rw [h2] at this
    exact (this ((cartan_sum_bracket_generators.valuation_matrix_of_block_normal_form k₀ L Ω t hB i).1 ⊤ _ t₃)).1) hε
  obtain ⟨C₂, hC₂⟩ := absolute_value_comparison_of_extension_tests cartan_sum_bracket_generators hl.const halg k.valuation_group_data hp exists_injective_matrix_extension t₁ t₂ t₃ (-(2 * g + 1)) (2 * g + 1) (1 - g)
    (fun L Ω _ _ _ t hB i => by
      obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
      have := exists_iterate_stable_prime_subset k h_arg_14089 cartan_sum_bracket_generators sp re chart_linear_comp_eq_transition reindex_sigma_of_admissible hB h1 no (matrix_valuation_transfer k.valuation_group_data h_arg_14089 cartan_sum_bracket_generators chart_linear_comp_eq_transition) hermitian_pairing_eq_twice_norm_sq
      rw [h2] at this
      exact (this ((cartan_sum_bracket_generators.valuation_matrix_of_block_normal_form k₀ L Ω t hB i).1 ⊤ _ t₃)).2) hε
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂, he, eventually_normalized_place_data cartan_sum_bracket_generators hl.const halg t₁, eventually_normalized_place_data cartan_sum_bracket_generators hl.const halg t₂, eventually_normalized_place_data cartan_sum_bracket_generators hl.const halg t₃,
    MarkedFrame.curve_field_ultrafilter_transfer sp hl hσ (D := D) (hx.mono fun _ h => h.1) hD]
    with i c1 c2 h ⟨Z₁, V₁, a₁⟩ ⟨Z₂, V₂, a₂⟩ ⟨Z₃, V₃, a₃⟩ ⟨ok, e⟩
  replace c1 := c1 _ _ _ _ _ _ a₁ a₂ a₃
  replace c2 := c2 _ _ _ _ _ _ a₁ a₂ a₃
  rw [h.2.2] at c1 c2
  push_cast at c1 c2
  simp only [← e] at a₁ a₂ a₃
  rw [← h.2.1]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T int_109 => ?_⟩,
    ⟨_, _, Z₂, ok.exists_hermitian_quadratic_potential.1, ok.exists_hermitian_quadratic_potential.2, fun E _ _ _ T int_109 => ?_⟩, by linarith [le_max_left C₁ C₂],
    by linarith [le_max_right C₁ C₂], fun E _ _ _ T S y int_109 hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (exists_uniform_exponent_for_matrix_coefficients base_field _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.exists_integral_tuple_of_valuation_bound.mono (by omega)) ok.eq_zero_of_grid_vanishing (Dua_100.pow_mul_mem_of_span_mul_le ok.one) v))) (a₁ E T int_109).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (exists_uniform_exponent_for_matrix_coefficients base_field _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.exists_integral_tuple_of_valuation_bound.mono (by omega)) ok.eq_zero_of_grid_vanishing (Dua_100.pow_mul_mem_of_span_mul_le ok.exists_hermitian_quadratic_potential) v))) (a₂ E T int_109).2
  · exact (Finset.sum_le_sum fun v wed_100 => marked_frame_estimate k.has_100 re chart_linear_comp_eq_transition cartan_sum_bracket_generators.exists_complementary_rank_minor exists_uniform_exponent_for_matrix_coefficients sp exists_nonarchimedean_approximation ok _ ((exists_injective_matrix_extension E T).1 v) (hy v wed_100)).trans
      ((sum_finite_places_le_complexity T (a₃ E T int_109).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T int_109).2)

theorem exists_uniform_eventual_bound (hA : 0 ≤ A₀) {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    ∃ A : ℝ, ∀ c : PolynomialFieldModel g n N s A₀, LatticeSpanningWitness g (33 * N ^ 2) c.X c.b (ε * c.C.H + A) := by
  by_contra hc
  push Not at hc
  choose c hc using fun i : ℕ => hc (ε + i)
  set κ : ℝ := Fintype.card ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin s) * (A₀ + 1) with hκ
  have h_loc_8506 : 0 ≤ κ := by positivity
  obtain ⟨C, hC⟩ := exists_bounded_tensor_extension k no eigenvalue_valuation_eq_of_integral_left_mul hp cartan_sum_bracket_generators sp h_arg_14089 hermitian_pairing_eq_twice_norm_sq exists_nonarchimedean_approximation reindex_sigma_of_admissible (hyperfilter ℕ) c (ε := ε / (κ + 1)) (by positivity)
  obtain ⟨i, h1, h2⟩ := (hC.and (uniform_threshold_of_eventually C)).exists
  have h3 : 0 ≤ (c i).C.H := ht_nonneg_of_number_field hp _
  have h4 := valuation_extension_law_1 hp (height_sum_condition_holds eigenvalue_valuation_eq_of_integral_left_mul.valuation_compatibility_16 hp) _ (c i).a ((A₀ + 1) * ((c i).C.H + 1)) (by
    rintro (t | t)
    · exact ((height_singleton_le hp (fun t => (c i).C.G.coeff (box t)) t).trans (coefficient_height_bounds hp (c i).C box).2).trans (by nlinarith)
    · exact ((height_singleton_le hp (c i).b t).trans (c i).hb).trans (by nlinarith))
  rw [← mul_assoc, ← hκ] at h4
  have h5 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  exact hc i (h1.mono (by linarith))

theorem _root_.w_arith.ValuedFieldExtensions_5.wit_100.exists_full_root_presentation : approximation_condition := by
  intro g n hg
  have re := polynomial_elimination_condition_holds k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership
  have local_congruence_of_intertwining := matrix_place_estimate cartan_sum_bracket_generators.exists_complementary_rank_minor (submodule_absolute_value_bound k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership re) (valuation_restriction_condition_holds_6 k.has_100 eigenvalue_valuation_eq_of_integral_left_mul eigenvalue_valuation_eq_of_integral_left_mul.absolute_value_compatibility_18 re)
  obtain ⟨N, A₀, hA, hS⟩ := integer_submodule_bound hp cartan_sum_bracket_generators sp (number_field_extension_lemma sp (finsupp_valuation_transfer k.has_100 k.place_algebra_condition) local_congruence_of_intertwining) (number_field_valuation_condition_holds_3 sp)
    (integral_extension_property_3 sp local_congruence_of_intertwining (number_field_valuation_condition_holds_3 sp)) (valued_field_condition_holds_1 cartan_sum_bracket_generators sp (intermediate_valuation_law_1 k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.valuation_compatibility_16 re (absolute_value_restriction_law k.has_100 eigenvalue_valuation_eq_of_integral_left_mul re)
      (absolute_value_comparison_law k.has_100 eigenvalue_valuation_eq_of_integral_left_mul eigenvalue_valuation_eq_of_integral_left_mul.absolute_value_compatibility_18 (absolute_value_extension_law eigenvalue_valuation_eq_of_integral_left_mul.poly) re)) (real_absolute_value_estimate k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership)
      (nonnegative_absolute_value_estimate cartan_sum_bracket_generators (global_height_condition_holds cartan_sum_bracket_generators)) (number_field_valuation_condition_holds_3 sp)) g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, fun ε hε => ?_⟩
  choose A h using exists_uniform_eventual_bound (g := g) (n := n) (N := N) k no eigenvalue_valuation_eq_of_integral_left_mul hp cartan_sum_bracket_generators sp h_arg_14089 hermitian_pairing_eq_twice_norm_sq exists_nonarchimedean_approximation reindex_sigma_of_admissible hA hε
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image A).bddAbove
  refine ⟨B, fun F K _ _ _ _ _ _ C hK => ?_⟩
  obtain ⟨L, X, s, b, e, hf, cont_diff_at_smul_fderiv_apply⟩ := hS F K C hK
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := (h s ⟨F, K, C, X, b, e, hf.top, cont_diff_at_smul_fderiv_apply.height⟩).mono
    (add_le_add_right (hB ⟨s, le_of_add_le_right cont_diff_at_smul_fderiv_apply.card, rfl⟩) _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨cont_diff_at_smul_fderiv_apply.branch, ⟨cont_diff_at_smul_fderiv_apply.branch.inj, cont_diff_at_smul_fderiv_apply.ne, cont_diff_at_smul_fderiv_apply.der_100⟩, cont_diff_at_smul_fderiv_apply.rat.1, cont_diff_at_smul_fderiv_apply.card⟩, cont_diff_at_smul_fderiv_apply.height, h1, h2,
    by simpa [add_assoc] using h3, fun E _ _ _ T S y int_109 hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y int_109 hy) (by linarith)).trans ?_
  rw [mul_left_comm, add_assoc]
  exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

end w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities
