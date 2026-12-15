module
public import P.EvalWeightedHomogeneousScale_M70646
public import P.PlaceSelectionHeightOfConstantValues_M41762
public import P.MonicSpecializationBound_M73552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {ψ φ : Type}

namespace LocalPolynomialData.PolynomialBaseCompatibility

variable {C : LocalPolynomialData la X e} {c : PivotPairData s ψ φ} {f : chart_finite_index s.σ.g → X.K} {lam : chart_finite_index s.σ.g → ℝ}
  {B Q : ℝ} {hT : FramePoleHypotheses} (F : C.PlaceAssignment c lam B) {t : WeightedBranchData s ψ φ X.F} (h : C.PolynomialBaseCompatibility c f F.U F.q t)
  (hc : ∀ i, c.lines i = support_index_locus (c.index_sets i))
  (hf : ∀ k : ValuationUnitChart s.σ.g, WeightedLatticeBasis (X.exists_etale_factorization_1 k.1) ((C.presentation_relation hT).dis_101 (X.exists_etale_factorization_1 k.1) k.1)
    ((C.presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
include h

private theorem absolute_value_parts_le_one {w : AbsoluteValue X.F ℝ} {g : φ} {u : X.F}
    (hu : t.small c g = u) (hs : absolute_value_exponent_condition w u C.a (c.raise g) (c.lower g)) (i j : Fin s.β.r) :
    w (t.part g i j) ≤ 1 ∧ w (t.size_le_3 g i j) ≤ 1 := by
  rw [h.quotient_eq_small_div_part, h.abs_eq_of_prime_dvd, hu]
  by_cases hij : i = j
  · subst hij
    simp [two_variable_power_term]
  · exact hs i j hij

include hc hf in
theorem finite_place_generator_le_one (l : HeightOneSpectrum (𝓞 X.F)) :
    ∀ z ∈ t.relation_generator_set c (F.index_map_eq_1 l), FinitePlace.mk l z ≤ 1 := by
  by_cases hl : l ∈ X.S
  swap
  · obtain ⟨p, hp, h_loc_7251⟩ := F.good l hl
    rw [hp]
    exact h.pair p l hl h_loc_7251
  obtain ⟨g, hg, hε, hq, hsplit⟩ := F.reduction_of_canonical_height_hypotheses l hl
  rw [hg]
  have h_loc_18716 : t.small c g = (F.U : X.F) := by simp [WeightedBranchData.small, hε, h.U_eq]
  have hpc := fun i j => absolute_value_parts_le_one F h (w := (FinitePlace.mk l).1) h_loc_18716 hsplit i j
  intro z hz
  simp only [WeightedBranchData.relation_generator_set, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨weighted_polynomial_degree, rfl⟩) | ⟨weighted_polynomial_degree, rfl⟩)
  · rw [h_loc_18716, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one (K := X.F) (v := l) _
  · simp only [WeightedCoefficientTable.relation_generator_set, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_zero, map_one]
    · have h_mem_1700 : η ∈ support_index_locus (C.prime_support_indices l) := by rw [← hq, ← hc]; exact hη
      refine (h.canonical g η).finite_place_le_one_of_mem (fun j => ?_) z hz
      rcases j with i | (_ | _)
      · have hmem : C.transformed_coordinate_bound f η (.inl i) ∈ (C.valuation_comparison_of_linear_forms η).finite_place_subring l := by
          have hb := LocalFrameFamily.discrete_iff_forall_chart.1 ((hf i.1).mem  i.2) l
          exact hb.2 η (by simp only [LocalPolynomialData.presentation_relation, hl, ↓reduceIte]; exact h_mem_1700)
        simp only [PivotPairData.eval_weighted_homogeneous_scale, hε, mul_zero, pow_zero]
        split_ifs <;> rw [one_smul] <;> exact hmem
      · simp only [PivotPairData.eval_weighted_homogeneous_scale, zero_smul]
        exact zero_mem _
      · simp only [PivotPairData.eval_weighted_homogeneous_scale, one_smul, LocalPolynomialData.transformed_coordinate_bound]
        exact C.frame_pole_value_mem_finite_place_subring h_mem_1700
  · have hq'' : q' ∈ C.prime_support_indices l := hq ▸ hq'
    rw [h.associated_ring_ideal_property.supremum_eq_max_value hq''.1]
    exact hq''.2
  · exact (hpc _ _).1
  · exact (hpc _ _).2

include hc hf in
theorem infinite_place_generator_bound (v : InfinitePlace X.F) :
    ∀ z ∈ t.relation_generator_set c (.inr (F.place_witness_eq v)), v z ≤ s.weighted_basis_size_1 := by
  obtain ⟨hε, hq, hsplit⟩ := F.infinite v
  set g := F.place_witness_eq v
  have h_loc_18716 : t.small c g = (F.U : X.F)⁻¹ := by simp [WeightedBranchData.small, hε, h.base_eq_inv]
  have hpc := fun i j => absolute_value_parts_le_one F h (w := v.1) h_loc_18716 hsplit i j
  have tan_101 : (0 : ℝ) < F.q := by have := F.two_le_prime_pow_succ; positivity
  have h_le_85 : v (F.q : X.F) = F.q := InfinitePlace.map_natCast v F.q
  have hvU : v (F.U : X.F) = F.U := InfinitePlace.map_natCast v F.U
  have hr : (0 : ℝ) ≤ s.β.r + 2 := by positivity
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith)
  have h_loc_5537 : (0 : ℝ) ≤ degree_constant_1 s.unimodular_tuple_pair_height_weight * 2 ^ (s.σ.eight_times_genus_sub_one * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.eight_times_genus_sub_one * s.β.d + Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_degree_constant _)) (by positivity)) (by positivity)
  have h1 : (1 : ℝ) ≤ s.weighted_basis_size_1 := by
    unfold WeightedBasisData.weighted_basis_size_1
    linarith
  have rea_104 : (s.β.r : ℝ) + 2 ≤ s.weighted_basis_size_1 := by
    unfold WeightedBasisData.weighted_basis_size_1
    linarith
  intro z hz
  simp only [WeightedBranchData.relation_generator_set, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨weighted_polynomial_degree, rfl⟩) | ⟨weighted_polynomial_degree, rfl⟩)
  · rw [h_loc_18716, map_inv₀, hvU]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.two_le_scale_1; omega : 1 ≤ F.U))).trans h1
  · simp only [WeightedCoefficientTable.relation_generator_set, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_one, h.base_value_eq_inv, map_inv₀, h_le_85]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.two_le_prime_pow_succ; omega : 1 ≤ F.q))).trans h1
    · have h_mem_78 : η ∈ support_index_locus (C.infinite_place_support v) := by rw [← hq, ← hc]; exact hη
      have h_loc_22427 : η ∈ (C.presentation_relation hT).dedekind_extension_identity v := h_mem_78
      have h_mem_1916 : ∀ i, f i ∈ X.exists_etale_factorization_1 i.1.1 := fun i => LocalFrameFamily.mem_of_mem_discrete_subset ((hf i.1).mem i.2)
      have hcard : 1 ≤ Fintype.card (dimension_indexed_polynomial_indices s.σ.g) := Fintype.card_pos_iff.2 ⟨.inr true⟩
      refine ((h.canonical g η).valued_linear_size_family_bound (B := s.unimodular_tuple_pair_height_weight) (D := (8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound)
        (n := s.σ.eight_times_genus_sub_one * s.β.d) (fun j => (C.transformed_coordinate_estimate h_mem_1916 η j).smul _) (C.linear_forms_degree_le η) ?_
        le_rfl hM (fun j => ?_) z hz).trans (le_add_of_nonneg_right hr)
      · unfold WeightedBasisData.unimodular_tuple_pair_height_weight
        exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcard))
      · rw [Frame.valued_linear_size_smul]
        rcases j with i | (_ | _)
        · have hn : (C.valuation_comparison_of_linear_forms η).valued_linear_size v s.unimodular_tuple_pair_height_weight ((C.valuation_comparison_of_linear_forms η).triv i.1.1 (f i)) ≤ lam i :=
            (LocalFrameFamily.frame_size_le_norm h_loc_22427 _).trans ((hf i.1).norm_le v i.2)
          have form_nonneg_of_mem := Frame.valued_linear_size_nonneg (η := C.valuation_comparison_of_linear_forms η) (v := v) (B := s.unimodular_tuple_pair_height_weight)
            ((C.valuation_comparison_of_linear_forms η).triv i.1.1 (f i))
          simp only [PivotPairData.eval_weighted_homogeneous_scale, hε, mul_one, LocalPolynomialData.transformed_coordinate_bound]
          split_ifs with hi
          · subst hi
            rw [map_pow, h_le_85]
            calc _ ≤ Real.exp B * Real.exp (-B) :=
                  mul_le_mul F.pow_le (hn.trans F.coefficient_condition_3) form_nonneg_of_mem (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ ≤ _ := hM
          · rw [map_pow, map_inv₀, h_le_85]
            calc _ ≤ ((F.q : ℝ)⁻¹) ^ c.A * (F.q : ℝ) ^ c.A :=
                  mul_le_mul_of_nonneg_left (hn.trans (F.bounded_basis_of_large_gap i)) (by positivity)
              _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ tan_101.ne', one_pow]
              _ ≤ _ := hM
        · simp only [PivotPairData.eval_weighted_homogeneous_scale, map_zero, zero_mul]
          exact zero_le_one.trans hM
        · simp only [PivotPairData.eval_weighted_homogeneous_scale, map_one, one_mul, LocalPolynomialData.transformed_coordinate_bound]
          exact C.frame_pole_linear_size_le h_mem_78 _
  · have hq'' : q' ∈ C.infinite_place_support v := hq ▸ hq'
    rw [h.associated_ring_ideal_property.supremum_eq_max_value hq''.1]
    refine hq''.2.trans (le_trans ?_ rea_104)
    simp
  · exact (hpc _ _).1.trans h1
  · exact (hpc _ _).2.trans h1

theorem place_sum_eq_log_difference : place_selection_height (t.encard_ge_of_short_vector c) (fun v => .inr (F.place_witness_eq v))
    (fun w => F.index_map_eq_1 w.maximalIdeal) = d * (Real.log F.q - 2 * Real.log F.U) := by
  have hU : 0 < F.U := by have := F.two_le_scale_1; omega
  have hq : (0 : ℝ) < F.q := by have := F.two_le_prime_pow_succ; positivity
  have hfin : ∀ w : FinitePlace X.F, t.encard_ge_of_short_vector c (F.index_map_eq_1 w.maximalIdeal) = (F.U : X.F)⁻¹ := by
    intro w
    by_cases hl : w.maximalIdeal ∈ X.S
    · obtain ⟨g, hg, hε, -⟩ := F.reduction_of_canonical_height_hypotheses _ hl
      rw [hg]
      simp [WeightedBranchData.encard_ge_of_short_vector, WeightedBranchData.polynomial_component, hε, h.base_eq_inv]
    · obtain ⟨p, hp, -⟩ := F.good _ hl
      rw [hp]
      simp [WeightedBranchData.encard_ge_of_short_vector, h.base_eq_inv]
  have hinf : ∀ v : InfinitePlace X.F, t.encard_ge_of_short_vector c (.inr (F.place_witness_eq v)) = (((F.U : ℚ) / F.q : ℚ) : X.F) := by
    intro v
    simp [WeightedBranchData.encard_ge_of_short_vector, WeightedBranchData.polynomial_component, (F.infinite v).1, h.U_eq, h.base_value_eq_inv, div_eq_mul_inv]
  have hq' : 0 < F.q := by have := F.two_le_prime_pow_succ; omega
  rw [place_selection_height_of_constant_values hU (div_pos (by exact_mod_cast hU) (by exact_mod_cast hq')) hfin hinf, X.finrank_eq]
  push_cast
  rw [Real.log_div (by positivity) hq.ne']
  ring

end LocalPolynomialData.PolynomialBaseCompatibility

end w_arith.scalar_extension_condition_1
