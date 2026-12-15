module
public import P.LocalValueMul_M78433
public import P.KernelEmbeddingEstimate_M95409

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.RelativeNumberFields
open Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma quadratic_product_le_iterate (hG : Num_100 G) (g : ℕ) :
    (1 + g + 2 * g * g) * (2 * g) ≤ G^[6] g := by
  have h1 : (1 + g + 2 * g * g) * (2 * g) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g <;> norm_num
    · calc (1 + g + 2 * g * g) * (2 * g) = 4 * g ^ 3 + 2 * g ^ 2 + 2 * g := by ring
        _ ≤ g ^ 4 + 8 * g ^ 3 + 24 * g ^ 2 + 32 * g + 16 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
        _ = (g + 2) ^ 4 := by ring
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G g ≤ G^[6] g := by
    simpa using (polynomial_presentation_property G hG).2.2.2.1 1 6 g g (by norm_num) le_rfl
  exact h1.trans ((hG.2 g).trans h2)

omit [NumberField F] in
lemma degree_le_derivative {P : F[X][X]} {g : ℕ} (hP : DegreeLe_1 P g) :
    DegreeLe_1 (derivative P) g := by
  refine ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP.1), fun i => ?_⟩
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : F[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hP.2 _

lemma exceptional_places_encard_le (hV : ded_100) (hG : Num_100 G) {P : F[X][X]} {t y : K} {g : ℕ}
    (hM : IntegralProjectiveFamily P t y) (hP : DegreeLe_1 P g) {D : Derivation F K K} (hD : D t = 1) :
    {O : poi_100 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨hfin, hrank⟩ := IntegralProjectiveFamily.exists_finite_generators_affine_image hM
  have trace_bound_of_entry_bounds := hM.transcendental
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have h_ne_zero_311 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have h_le_2920 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  obtain ⟨V, R, hlo_118, h_loc_23105, h_loc_18732⟩ :=
    exists_bounded_eliminant_2 hM hP (degree_le_derivative hP) (chart_derivative_ne_zero_1 hM)
  have h_loc_7251 : chart_pair_evaluation t y (V * derivative P) = chart_pair_evaluation t y (C R) := by
    simpa [chart_pair_evaluation, eval₂_mul, eval₂_C] using h_loc_18732
  have hsub : {O : poi_100 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ⊆
      ({O : poi_100 F K | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (value_1 O t) = 0}) ∪
        {O | R.eval (value_1 O t) = 0} := by
    intro O hO
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hO ⊢
    by_cases h_mem_1748 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl h_mem_1748)
    by_cases hl : P.leadingCoeff.eval (value_1 O t) = 0
    · exact Or.inl (Or.inr hl)
    have h_mem_1530 : y ∈ O.1 := root_mem_of_leading_coeff hV hM h_mem_1748 hl
    refine Or.inr ?_
    by_contra h_loc_16840
    apply hO
    refine ⟨h_mem_1748, h_mem_1530, derivation_preserves_regular_place hV hM hD h_mem_1748 h_mem_1530 fun hs => h_loc_16840 ?_⟩
    have e1 := (residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 (V * derivative P)).2
    have e2 := (residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 (C R)).2
    have spe_100 := (residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 (derivative P)).2
    calc R.eval (value_1 O t) = (C R).evalEval (value_1 O t) (value_1 O y) := by rw [evalEval_C]
      _ = value_1 O (chart_pair_evaluation t y (C R)) := e2.symm
      _ = value_1 O (chart_pair_evaluation t y (V * derivative P)) := by rw [h_loc_7251]
      _ = (V * derivative P).evalEval (value_1 O t) (value_1 O y) := e1
      _ = V.evalEval (value_1 O t) (value_1 O y) *
          (derivative P).evalEval (value_1 O t) (value_1 O y) := evalEval_mul _   _ _ _
      _ = 0 := by rw [← spe_100, hs, mul_zero]
  have hn : finrank F⟮t⟯ K ≤ g := by rw [hrank]; exact hP.1
  have h_loc_18314 : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
      R.natDegree * (2 * finrank F⟮t⟯ K) ≤ G^[6] g := by
    refine le_trans ?_ (quadratic_product_le_iterate hG g)
    have e : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
        R.natDegree * (2 * finrank F⟮t⟯ K) =
        (1 + P.leadingCoeff.natDegree + R.natDegree) * (2 * finrank F⟮t⟯ K) := by ring
    rw [e]
    exact Nat.mul_le_mul (add_le_add (add_le_add le_rfl h_le_2920) h_loc_23105) (Nat.mul_le_mul_left 2 hn)
  have h1 := poles_card_le_twice_finrank hV trace_bound_of_entry_bounds hfin
  have h2 := card_vanishing_places_le hV trace_bound_of_entry_bounds hfin h_ne_zero_311
  have h3 := card_vanishing_places_le hV trace_bound_of_entry_bounds hfin hlo_118
  refine (Set.encard_le_encard hsub).trans ?_
  refine (Set.encard_union_le _ _).trans ?_
  refine (add_le_add (Set.encard_union_le _ _) h3).trans ?_
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans ?_
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr h_loc_18314

lemma residue_value_mul (hV : ded_100) {O : poi_100 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : value_1 O (x * z) = value_1 O x * value_1 O z := by
  obtain ⟨φ, hφ, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  simpa using h

lemma cubic_le_iterate (hG : Num_100 G) (g : ℕ) : 8 * (g + 1) ^ 3 ≤ G^[6] g := by
  have hmono : G^[2] g ≤ G^[6] g := (polynomial_presentation_property G hG).2.2.2.1 2 6 g g (by norm_num) le_rfl
  have h2 : G^[2] g = G (G g) := rfl
  have h_le_5658 := hG.2 (G g)
  have h_le_422 := hG.2 g
  have homogeneous_component_eq_self_1 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
  have h4 : g + 4 ≤ G g + 2 := by omega
  have e1 : (g + 4) ^ 4 ≤ (g + 4) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (g + 4) ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h4 _
  have spe_100 : 8 * (g + 1) ^ 3 ≤ (g + 4) ^ 4 := by nlinarith [sq_nonneg (g + 1), sq_nonneg (g + 4)]
  omega

lemma point_value_bound (hV : ded_100) (hG : Num_100 G) {P : F[X][X]} {t y : K} {g : ℕ}
    {H : ℝ} (hM : IntegralProjectiveFamily P t y) (hP : DegreeLe_1 P g) (h_loc_14008 : height_1 P ≤ H) {a : K}
    (ha : SubmoduleLimitModel F t y g H a) (ha0 : a ≠ 0) :
    {O : poi_100 F K | value_1 O a = 0 ∨
      G^[6] g * (1 + H + ht (value_1 O t) + ht (value_1 O y)) < ht (value_1 O a)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨A, B, hB0, valuation_test_element, h_le_2249, h_loc_8034, h_ne_zero_85, hrep⟩ := ha
  have hH : 0 ≤ H := (coeff_height_le_binary_height P 0 0).1.trans h_loc_14008
  obtain ⟨hfin, hrank⟩ := IntegralProjectiveFamily.exists_finite_generators_affine_image hM
  have hng : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have trace_bound_of_entry_bounds := hM.transcendental
  have hBt : aeval t B ≠ 0 := fun h => trace_bound_of_entry_bounds ⟨B, hB0, h⟩
  have hCB : chart_pair_evaluation t y (C B) = aeval t B := by simp [chart_pair_evaluation]
  have h_loc_13598 : aeval t B * a = chart_pair_evaluation t y A := hrep
  have h_ne_zero_861 : chart_pair_evaluation t y A ≠ 0 := by rw [← h_loc_13598]; exact mul_ne_zero hBt ha0
  obtain ⟨V, R, hlo_118, h_loc_13445, h_loc_18732⟩ := exists_bounded_eliminant_2 hM hP valuation_test_element h_ne_zero_861
  have projective_scalar_extension : chart_pair_evaluation t y (C R) = aeval t R := by simp [chart_pair_evaluation]
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have h_ne_zero_311 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have h_le_3463 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hA : UniformBasisBound A g H := ⟨valuation_test_element, h_loc_8034⟩
  have hBs : UniformBasisBound (C B) g H := uniform_basis_bound_const h_le_2249 h_ne_zero_85 hH
  have h_le_1215 := cubic_le_iterate hG g
  have hsub : {O : poi_100 F K | value_1 O a = 0 ∨
      G^[6] g * (1 + H + ht (value_1 O t) + ht (value_1 O y)) < ht (value_1 O a)} ⊆
      ({O | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (value_1 O t) = 0}) ∪
      ({O | B.eval (value_1 O t) = 0} ∪ {O | R.eval (value_1 O t) = 0}) := by
    intro O hO
    by_cases h_mem_1748 : t ∈ O.1
    swap
    · exact Or.inl (Or.inl h_mem_1748)
    by_cases hlc : P.leadingCoeff.eval (value_1 O t) = 0
    · exact Or.inl (Or.inr hlc)
    by_cases h_loc_12674 : B.eval (value_1 O t) = 0
    · exact Or.inr (Or.inl h_loc_12674)
    by_cases h_loc_16840 : R.eval (value_1 O t) = 0
    · exact Or.inr (Or.inr h_loc_16840)
    exfalso
    have h_mem_1530 := root_mem_of_leading_coeff hV hM h_mem_1748 hlc
    obtain ⟨h_loc_7295, hAv⟩ := residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 A
    obtain ⟨h_loc_21923, h_loc_21580⟩ := residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 (C B)
    obtain ⟨h_loc_15536, -⟩ := residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 V
    obtain ⟨-, h_loc_9787⟩ := residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 (C R)
    rw [hCB, evalEval_C] at h_loc_21580
    rw [hCB] at h_loc_21923
    rw [projective_scalar_extension, evalEval_C] at h_loc_9787
    have h_ne_zero_769 : A.evalEval (value_1 O t) (value_1 O y) ≠ 0 := by
      intro h0
      apply h_loc_16840
      rw [← h_loc_9787, ← h_loc_18732, residue_value_mul hV h_loc_15536 h_loc_7295, hAv, h0, mul_zero]
    obtain ⟨h_arg_4022, h_loc_2263⟩ := value_inv hV h_loc_21923 (by rw [h_loc_21580]; exact h_loc_12674)
    have h_loc_14304 : a = (aeval t B)⁻¹ * chart_pair_evaluation t y A := by
      rw [← h_loc_13598, ← mul_assoc, inv_mul_cancel₀ hBt, one_mul]
    have hva : value_1 O a = (B.eval (value_1 O t))⁻¹ * A.evalEval (value_1 O t) (value_1 O y) := by
      rw [h_loc_14304, residue_value_mul hV h_arg_4022 h_loc_7295, h_loc_2263, h_loc_21580, hAv]
    rcases hO with h0 | hhi
    · rw [hva] at h0
      exact mul_ne_zero (inv_ne_zero h_loc_12674) h_ne_zero_769 h0
    · rw [hva] at hhi
      have hx := abc_height_nonneg (value_1 O t)
      have hz := abc_height_nonneg (value_1 O y)
      have e1 := height_mul_le (B.eval (value_1 O t))⁻¹ (A.evalEval (value_1 O t) (value_1 O y))
      rw [number_field_ht_inv] at e1
      have e2 := height_eval_eval_le hBs (value_1 O t) (value_1 O y)
      rw [evalEval_C] at e2
      have spe_100 := height_eval_eval_le hA (value_1 O t) (value_1 O y)
      have exh_100 : Real.log (g + 1) ≤ g := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity)
        linarith
      set c : ℝ := ((G^[6] g : ℕ) : ℝ) with hc
      have h_loc_13647 : (8 * (g + 1) ^ 3 : ℝ) ≤ c := by rw [hc]; exact_mod_cast h_le_1215
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have shifted_commutator_sandwich_eq_zero : (4 * g : ℝ) ≤ c := by nlinarith
      have mul_106 : (2 * (g + 1) ^ 2 : ℝ) ≤ c := by nlinarith
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (2 * (g + 1) ^ 2 * g : ℝ) ≤ c := by nlinarith
      have dot_product_singleton_words := mul_le_mul_of_nonneg_right mul_106 hH
      have ad_cube_apply_eq_ad_apply := mul_le_mul_of_nonneg_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection hx
      have number_field_polynomial_data_2 := mul_le_mul_of_nonneg_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection hz
      nlinarith
  have h1 := poles_card_le_twice_finrank hV trace_bound_of_entry_bounds hfin
  have h2 := card_vanishing_places_le hV trace_bound_of_entry_bounds hfin h_ne_zero_311
  have h3 := card_vanishing_places_le hV trace_bound_of_entry_bounds hfin hB0
  have h4 := card_vanishing_places_le hV trace_bound_of_entry_bounds hfin hlo_118
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans
    ((add_le_add ((Set.encard_union_le _ _).trans (add_le_add h1 h2))
      ((Set.encard_union_le _ _).trans (add_le_add h3 h4))).trans ?_))
  norm_cast
  set n := finrank F⟮t⟯ K
  have f2 : P.leadingCoeff.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul h_le_3463 (by omega)
  have map_ring_bifiltration_exp_mul_exp : B.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul h_le_2249 (by omega)
  have lie_bracket_matrix_intertwine : R.natDegree * (2 * n) ≤ 2 * g * g * (2 * g) := Nat.mul_le_mul h_loc_13445 (by omega)
  have bracket_eq_zero_of_fixed : 2 * g + g * (2 * g) + (g * (2 * g) + 2 * g * g * (2 * g)) ≤ 8 * (g + 1) ^ 3 := by
    nlinarith [sq_nonneg g]
  omega

end Corollaries_1.Curves_1.RelativeNumberFields
