import P.ExistsGeometricBoundOfGenerators_M36931
import P.ValuationFieldAssumptionHolds_M88854

noncomputable section

namespace w_arith.EffectiveForm_1.is_dedekind_order

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds MvPolynomial
open scoped Classical

section
variable {P : Type} [Pol_100 P] {S : P → ValuativeRankOneBounds} {n : P → ℕ}

theorem power_series_evaluation_compatible (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (hS : SublatticeShiftAndTailConditions S) (hn : SublatticeShiftAndTailConditions n) :
    local_section_relation ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters fun π => IndependentTriple (S π) (n π) ⊕ PairedCoordinateIndices (S π)) fun _ x C =>
      power_series_evaluation_condition (x.2 ∘ .inl) (x.2 ∘ .inr) C.z := fun _ ρ _ hC =>
  have h := (nhds_within_eq_of_generation_bounds.defs.var (Γ := .exists_valuation_adapted_coordinates P) fun π => IndependentTriple (S π) (n π) ⊕ PairedCoordinateIndices (S π)).pull ρ
  power_series_evaluation_bound nhds_within_eq_of_generation_bounds wl hC (hS.comp ρ.inertia_action_of_finite_order) (hn.comp ρ.inertia_action_of_finite_order) (.intro fun _ ρ' j => (h.pullback_of_parameter_condition ρ' fun π => .inl (j π) :))
    (.intro fun _ ρ' j => (h.pullback_of_parameter_condition ρ' fun π => .inr (j π) :))

theorem polynomial_bound_of_homogeneous_bounds (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (hS : SublatticeShiftAndTailConditions S) (hn : SublatticeShiftAndTailConditions n) {n' a : P → ℕ} (hn' : SublatticeShiftAndTailConditions n') (ha : SublatticeShiftAndTailConditions a)
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (S π).s) ℤ) (hp : ∀ π j, primrec_homogeneous_vanishing_bound (p π j) ≤ a π) :
    uniform_complex_relation (fun π => IndependentTriple (S π) (n π) ⊕ PairedCoordinateIndices (S π)) fun π => Bou_100 (p π) := by
  have h := nhds_within_eq_of_generation_bounds.defs.var (Γ := .exists_valuation_adapted_coordinates P) fun π => IndependentTriple (S π) (n π) ⊕ PairedCoordinateIndices (S π)
  have hc : parameterized_family_condition ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters fun π => IndependentTriple (S π) (n π) ⊕ PairedCoordinateIndices (S π)) (fun π => IndependentTriple (S π) (n π))
      fun _ x => x.2 ∘ .inl := .intro fun _ ρ j => (h.pullback_of_parameter_condition ρ fun π => .inl (j π) :)
  have h1 := wl.matrix_abs_value_polynomial_direction (Γ := (AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters fun π => IndependentTriple (S π) (n π) ⊕ PairedCoordinateIndices (S π)) p (commuting_nilpotent_derivation_reduction hS).s (commuting_nilpotent_derivation_reduction hS).r hn'
    ha hp (homogeneous_family_condition hc) (coordinate_matrix_position hc)
  have h2 := nhds_within_eq_of_generation_bounds.cur.ex (Γ := (AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters fun π => IndependentTriple (S π) (n π) ⊕ PairedCoordinateIndices (S π)) ((SublatticeShiftAndTailConditions.const 2).mul hn)
    (power_series_evaluation_compatible nhds_within_eq_of_generation_bounds wl hS hn)
  exact nhds_within_eq_of_generation_bounds.defs.and h1 h2

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem box_injective_1 : Function.Injective (box (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (DFunLike.congr_fun h 0)) (Fin.ext (DFunLike.congr_fun h 1))

theorem aeval_eq_sum_bounded_exponents (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) :
    aeval z (∑ t, monomial (box t) (a t)) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Algebra.smul_def]
  rfl

theorem coeff_sum_monomial_box (a : Fin (n + 1) × Fin (n + 1) → k) (t) :
    (∑ t, monomial (box t) (a t) : MvPolynomial (Fin 2) k).coeff (box t) = a t := by
  simp [coeff_monomial, box_injective_1.eq_iff]

theorem projective_image_of_box_coefficients {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : SmoothCurve_1.QuadraticAlgebraPresentation n z G) :
    ProjectiveImageCriterion (fun t : Fin (n + 1) × Fin (n + 1) => G.coeff (box t)) z := by
  have e : G = ∑ t : Fin (n + 1) × Fin (n + 1), monomial (box t) (G.coeff (box t)) := by
    ext μ
    by_cases hμ : ∃ t : Fin (n + 1) × Fin (n + 1), box t = μ
    · obtain ⟨t, rfl⟩ := hμ
      rw [coeff_sum_monomial_box]
    · have h0 : G.coeff μ = 0 := by
        by_contra h0
        have h1 (j) : μ j ≤ n := (monomial_le_degreeOf j (mem_support_iff.mpr h0)).trans
          ((degreeOf_le_totalDegree G j).trans h.2.2.2)
        exact hμ (exists_box_index μ (h1 0) (h1 1))
      push Not at hμ
      simp [h0, coeff_monomial, hμ]
  refine ⟨fun h0 => h.2.1 ?_, ?_⟩
  · rw [e]
    exact Finset.sum_eq_zero fun t _ => by rw [show G.coeff (box t) = 0 from congrFun h0 t, map_zero]
  · rw [← aeval_eq_sum_bounded_exponents, ← e]
    exact h.2.2.1

variable {S : ValuativeRankOneBounds}

theorem countable_core_parameters [IsCurveFunctionField k K] (coeff_add_2 : FinitePrefixPermutation) (c : IndependentTriple S n → k) {z : Fin 2 → K} {X : Frame k K}
    {e : ∀ w, Fin (dim S.g w) → K} (hf : FunctionFieldFrameBounds S.g S.n₀ S.n₁ S.L S.L z X (homogeneous_system_of_integral_extension c) e) : {t | Core c X e t}.Countable := by
  rcases Set.eq_empty_or_nonempty {t | Core c X e t} with h | ⟨_, f, Q, o, -⟩
  · rw [h]
    exact Set.countable_empty
  obtain ⟨Z, int_109⟩ := coeff_add_2 k K S.g S.n₀ S.n₁ S.m S.s S.r S.L S.L S.L' S.L₁ z X _ e (coordinate_coefficient_matrix c) hf o.low.2.2.2 o.exists_integral_tuple_of_valuation_bound.2.1
    o.exists_integral_tuple_of_valuation_bound.2.2 _ _ o.basis.1 o.basis.2
  let T := Subfield.closure ((Z : Set k) ∪ Set.range c)
  have hT : (T : Set k).Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.mpr
      (Z.countable_toSet.union (Set.countable_range c))) le_rfl))
  have hc (i) : c i ∈ T := Subfield.subset_closure (.inr ⟨i, rfl⟩)
  refine (Set.countable_pi fun _ : PairedCoordinateIndices S => hT).mono ?_
  rintro _ ⟨f', Q', o', rfl⟩ i
  refine coeff_mem_of_mem_span (int_109 T (fun a ha => Subfield.subset_closure (.inl ha)) S.A _ (homogeneous_relations_change_basis c) S.M S.M' S.M₁ S.σ S.σ' S.σ₁
    _ _ _ _ _ (fun _ => hc _) (fun ν w i j => ?_) (exists_limit_polynomial_system c X e f' Q') rfl o').1 i
  unfold homogeneous_relations_change_basis
  split_ifs
  exacts [hc _, T.zero_mem]

theorem countable_power_series_parameters [IsCurveFunctionField k K] (coeff_add_2 : FinitePrefixPermutation) (real_imag_entry_realizations : rational_exponent_condition) (c : IndependentTriple S n → k) (z : Fin 2 → K) :
    {t | power_series_evaluation_condition c t z}.Countable := by
  obtain ⟨h1, h2⟩ := real_imag_entry_realizations k K z S.g S.n₀ S.n₁ S.L S.s
  refine (h1.biUnion fun X _ => ((h2 X).2 (homogeneous_system_of_integral_extension c)).biUnion (t := fun f _ => {t | Core c X (filtration_polynomial_data f) t}) ?_).mono ?_
  · rintro _ ⟨e, hf, rfl⟩
    rw [core_filtration_eq]
    exact countable_core_parameters coeff_add_2 c hf
  · rintro t ⟨-, X, e, hf, ht⟩
    obtain ⟨j, l, l', -, -, hx⟩ := hf.x
    refine Set.mem_iUnion₂.mpr ⟨X, ⟨j, l, l', hx⟩, Set.mem_iUnion₂.mpr ⟨_, ⟨e, hf, rfl⟩, ?_⟩⟩
    rwa [core_filtration_eq]

theorem card_le_pow_of_binary_map_height_bound (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (coeff_add_2 : FinitePrefixPermutation) (real_imag_entry_realizations : rational_exponent_condition) {n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) :
    complex_realization_condition Sum.inl (Bou_100 (n := n) p) := by
  intro c
  by_cases h0 : (fun i => c (.inl i)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨-, C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := nhds_within_eq_of_generation_bounds.cur.list (∑ t, monomial (box t) (c (.inl t))) fun h => h0 (funext fun t => by
    have := coeff_sum_monomial_box (fun i => c (.inl i)) t
    rw [h] at this
    exact this.symm)
  refine (Set.countable_iUnion fun i => (countable_power_series_parameters coeff_add_2 real_imag_entry_realizations c (T i).z).image (Sum.elim c)).mono ?_
  rintro y ⟨⟨-, C, -, h⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((aeval_eq_sum_bounded_exponents _ _).trans h.1.2)
  exact Set.mem_iUnion.mpr ⟨i, y ∘ .inr, (hi _ _ (power_series_evaluation_compatible (P := Unit) nhds_within_eq_of_generation_bounds wl (.const S) (.const n)) () (⟨⟩, y)).mp h,
    Sum.elim_comp_inl_inr y⟩

end

theorem independent_triple_specialization (li : Lift) (exi_145 : padic_subfield_valuation_condition) (definable_of_prime_presentations : local_absolute_value_bound_2) (ta : Tangent_1) {S : ValuativeRankOneBounds} {n n' : ℕ} {K : Type} [Field K]
    [Algebra base_field K] [IsCurveFunctionField base_field K] {p : Fin n' → MvPolynomial (Fin S.s) ℤ} {c : IndependentTriple S n → base_field} {t : PairedCoordinateIndices S → base_field}
    {z : Fin 2 → K} (hz : adjoin base_field (Set.range z) = ⊤) (ht : polynomial_direction_condition p (homogeneous_system_of_integral_extension c) (coordinate_coefficient_matrix c)) (h : power_series_evaluation_condition c t z) :
    ∃ σ : base_field →+* ℂ, Bou_100 p (σ ∘ Sum.elim c t) := by
  obtain ⟨hm, X, e, hf, f, Q, o, rfl⟩ := h
  obtain ⟨σ, C, j, X', sp, h1, h2, hl, hs, h3, -⟩ := li K z X hz
  obtain ⟨h4, h5⟩ := h3 n _ hm
  have abv_100 := exi_145 Unit _ base_field K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs _ _ _ _ _ z _ _ e hf
  have h7 := definable_of_prime_presentations Unit _ base_field K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs S _ rfl o
  have h_loc_9582 := (ta base_field _ _ _ p (homogeneous_system_of_integral_extension c) (coordinate_coefficient_matrix c)).2 Unit ℂ _ _ hl.const
  obtain ⟨_, abv_100, ⟨h7, h_loc_9734⟩, h_loc_9582⟩ := (abv_100.and (h7.and h_loc_9582)).exists
  have h_loc_102 : (exists_limit_polynomial_system c X e f Q).push X' σ j sp = exists_limit_polynomial_system (σ ∘ c) X' (fun w i => j (e w i)) (j ∘ f) (sp ∘ Q) := by
    unfold exists_limit_polynomial_system ApproximateRootTranslations.push
    congr 1
    funext ν w i
    obtain ⟨_, h⟩ := (TwoPointTestFunction.exists_simultaneous_valuation_witness hl (homogeneous_relations_change_basis c ν w i) (e w)).exists
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    unfold homogeneous_relations_change_basis
    split_ifs <;> simp
  rw [h_loc_102] at h7 h_loc_9734
  refine ⟨σ, h_loc_9582.mpr ht, C, h5, h4, X', fun w i => j (e w i), h1 ▸ abv_100, j ∘ f, sp ∘ Q, h7, ?_⟩
  exact ((congrArg exists_geometric_bound_of_generators h_loc_9734).trans (generator_bound_map_comp _ _)).symm

theorem equivariant_addition_criterion (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (en : intermediate_field_condition_16) (no : RelatedMatrixImages) : parameterized_matrix_condition fun k _ _ _ _ g n₀ n₁ m s r L L' L₁ X b e u =>
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k),
    (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c ν w).det ≠ 0) → ∃ M ≤ s * s * (L + 1) * finrank_adjoin_le_card_of_galois_labels X,
      ∃ M' ≤ s * s * (L' + 1) * finrank_adjoin_le_card_of_galois_labels X, ∃ M₁ ≤ s * s * (L₁ + 1) * finrank_adjoin_le_card_of_galois_labels X, ∃ σ σ' σ₁ f f₁ Q Q' Q₁,
        ApproximateRootTranslations.PolynomialBranchConditions (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
          ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ := by
  intro k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, hM, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', hM', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, hM₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := exists_filtered_section_pair sp X hf.prime_matrix_condition_of_siegel_geometry hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (Dua_100.pow_mul_mem_of_span_mul_le h) h).1
  obtain ⟨σ₁, f₁', evr_100, blm_100⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (Dua_100.pow_mul_mem_of_span_mul_le h₁) h₁).1
  have hw := (elimination_indices_mem n₀ n₁).2.2.2.2
  have power_growth_estimate_of_le_pow (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : Dua_100 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.exists_integral_tuple_of_valuation_bound.1 hQ (Dua_100.pow_mul_mem_of_span_mul_le h) h
  obtain ⟨σ, e', c1, c2⟩ := (power_growth_estimate_of_le_pow _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ homogeneous_elimination_estimate n₀ n₁) := Dua_100.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.prime_matrix_condition_of_siegel_geometry,
    hf.branch, ⟨hQ, hQ', hQ₁⟩, ⟨hf.exists_integral_tuple_of_valuation_bound.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((power_growth_estimate_of_le_pow _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩,
    ⟨a1, evr_100⟩, a2, blm_100⟩

end w_arith.EffectiveForm_1.is_dedekind_order
