import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace IdealGenerators_2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def is_term_sum_1 {ι : Type} (z : F) (s : Finset ι) (e : ι → ℤ) (d : ι → k) : F :=
  ∑ j ∈ s, algebraMap k F (d j) * z ^ e j

private noncomputable def finite_laurent_sum {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    LaurentSeries k :=
  ∑ j ∈ s, HahnSeries.single (e j) (d j)

private def mv_polynomial_level_condition (n : ℤ) (x : LaurentSeries k) : Prop := ∀ i < n, x.coeff i = 0

section Laurent

private lemma coeff_sum_laurent_monomials {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) (i : ℤ) :
    (finite_laurent_sum s e d).coeff i = ∑ j ∈ s with e j = i, d j := by
  rw [finite_laurent_sum, HahnSeries.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single]
  by_cases h : e j = i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma polynomial_level_of_exponent_lower_bound {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ}
    (h : ∀ j ∈ s, m ≤ e j) : mv_polynomial_level_condition m (finite_laurent_sum s e d) := by
  intro i hi
  rw [coeff_sum_laurent_monomials]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  have := h j hj.1
  omega

private lemma polynomial_level_mono {m n : ℤ} {x : LaurentSeries k} (hmn : m ≤ n) (h : mv_polynomial_level_condition n x) :
    mv_polynomial_level_condition m x := fun i hi => h i (lt_of_lt_of_le hi hmn)

private lemma polynomial_level_add {n : ℤ} {x y : LaurentSeries k} (hx : mv_polynomial_level_condition n x)
    (hy : mv_polynomial_level_condition n y) : mv_polynomial_level_condition n (x + y) := fun i hi => by
  rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]

private lemma polynomial_level_sub {n : ℤ} {x y : LaurentSeries k} (hx : mv_polynomial_level_condition n x)
    (hy : mv_polynomial_level_condition n y) : mv_polynomial_level_condition n (x - y) := fun i hi => by
  rw [HahnSeries.coeff_sub, hx i hi, hy i hi, sub_zero]

private lemma polynomial_level_mul {m n : ℤ} {x y : LaurentSeries k} (hx : mv_polynomial_level_condition m x)
    (hy : mv_polynomial_level_condition n y) : mv_polynomial_level_condition (m + n) (x * y) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  rw [HahnSeries.mem_support] at hp1 hp2
  have h1 : m ≤ p.1 := not_lt.1 fun h => hp1 (hx _ h)
  have h2 : n ≤ p.2 := not_lt.1 fun h => hp2 (hy _ h)
  omega

private lemma eq_of_all_levels {x y : LaurentSeries k} (h : ∀ N, mv_polynomial_level_condition N (x - y)) : x = y := by
  ext i
  have := h (i + 1) i (lt_add_one i)
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at this

private lemma monomial_sum_mul {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    finite_laurent_sum s e d * finite_laurent_sum t e' d' =
      finite_laurent_sum (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [finite_laurent_sum, Finset.sum_mul_sum, Finset.sum_product, HahnSeries.single_mul_single]

private lemma monomial_sum_add {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    finite_laurent_sum s e d + finite_laurent_sum t e' d' =
      finite_laurent_sum (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [finite_laurent_sum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

end Laurent

variable (P : Place_1 k F)

section ideal_growth_bound

private lemma valuation_eq_exp_neg_order : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.valuation_index 0 = 0 := by
    unfold Place_1.valuation_index
    rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
    rfl
  simp [Place_1.valuation_pow_degree_le_of_total_degree_le, h0]

private lemma ne_zero_of_order_one_1 {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : z ≠ 0 := by
  rintro rfl
  rw [valuation_eq_exp_neg_order] at hz
  exact zero_ne_one hz

private lemma place_order_antitone {m n : ℤ} {a : F} (hmn : m ≤ n) (h : P.finrank_le_sum_local_contributions n a) : P.finrank_le_sum_local_contributions m a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hmn h)

variable [IsCurveFunctionField k F]

private lemma neighborhood_condition_prod (hC : place_order_of_nonzero_constant_eq_zero) : P.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma valuation_exponent_zpow_1 (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (n : ℤ) :
    P.valuation_pow_degree_le_of_total_degree_le (z ^ n) = n := by
  have h_loc_8439 := ne_zero_of_order_one_1 P hz
  have log_height_nat_cast_le_finrank_mul : ∀ m : ℕ, P.valuation_pow_degree_le_of_total_degree_le (z ^ m) = m := by
    intro m
    induction m with
    | zero => simpa using neighborhood_condition_prod P hC
    | succ m ih =>
      rw [pow_succ, hM k F P _ _ (pow_ne_zero _ h_loc_8439) h_loc_8439, ih, hz]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using log_height_nat_cast_le_finrank_mul m
  · have h1 : z ^ (-(m : ℤ)) * z ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ h_loc_8439)]
    have h2 := hM k F P (z ^ (-(m : ℤ))) (z ^ m) (zpow_ne_zero _ h_loc_8439) (pow_ne_zero _ h_loc_8439)
    rw [h1, neighborhood_condition_prod P hC, log_height_nat_cast_le_finrank_mul] at h2
    omega

private lemma place_bound_const_mul (hM : intermediate_field_polynomial_condition_52) {m n : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions m a) (hb : P.finrank_le_sum_local_contributions n b) :
    P.finrank_le_sum_local_contributions (m + n) (a * b) := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases exi_122 : b = 0
  · exact Or.inl (by simp [exi_122])
  right
  rw [hM k F P a b a0 exi_122]
  have h1 := ha.resolve_left a0
  have h2 := hb.resolve_left exi_122
  omega

private lemma constant_regular_at_place_1 (hC : place_order_of_nonzero_constant_eq_zero) (c : k) : P.finrank_le_sum_local_contributions 0 (algebraMap k F c) := by
  by_cases c0 : c = 0
  · exact Or.inl (by simp [c0])
  · exact Or.inr (hC k F P c c0).ge

private lemma power_mem_local_bound (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (n : ℤ) :
    P.finrank_le_sum_local_contributions n (z ^ n) := by
  exact Or.inr (valuation_exponent_zpow_1 P hM hC hz n).ge

private lemma local_bound_sum (hA : place_level_closed_under_add) {ι : Type} {n : ℤ} (s : Finset ι) (x : ι → F)
    (h : ∀ j ∈ s, P.finrank_le_sum_local_contributions n (x j)) : P.finrank_le_sum_local_contributions n (∑ j ∈ s, x j) := by
  exact Finset.sum_induction x (P.finrank_le_sum_local_contributions n) (fun a b ha hb => hA k F P n a b ha hb) (Or.inl rfl) h

private lemma term_sum_order_lower_bound (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ} (h : ∀ j ∈ s, m ≤ e j) :
    P.finrank_le_sum_local_contributions m (is_term_sum_1 z s e d) := by
  refine local_bound_sum P hA s _ fun j hj => ?_
  have := place_bound_const_mul P hM (constant_regular_at_place_1 P hC (d j)) (power_mem_local_bound P hM hC hz (e j))
  rw [zero_add] at this
  exact place_order_antitone P (h j hj) this

private lemma exists_pow_mul_of_coeff_vanish (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {N : ℤ}
    {a : F} (ha : P.finrank_le_sum_local_contributions N a) : ∃ g, P.finrank_le_sum_local_contributions 0 g ∧ a = z ^ N * g := by
  have h_loc_8439 := ne_zero_of_order_one_1 P hz
  refine ⟨z ^ (-N) * a, ?_, ?_⟩
  · have := place_bound_const_mul P hM (power_mem_local_bound P hM hC hz (-N)) ha
    rwa [neg_add_cancel] at this
  · rw [← mul_assoc, ← zpow_add₀ h_loc_8439, add_neg_cancel, zpow_zero, one_mul]

end ideal_growth_bound

private lemma term_sum_mul {z : F} (hz : z ≠ 0) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (e : ι → ℤ) (e' : κ → ℤ) (d : ι → k) (d' : κ → k) :
    is_term_sum_1 z s e d * is_term_sum_1 z t e' d' =
      is_term_sum_1 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [is_term_sum_1, Finset.sum_mul_sum, Finset.sum_product, map_mul, zpow_add₀ hz]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma term_sum_add (z : F) {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    is_term_sum_1 z s e d + is_term_sum_1 z t e' d' =
      is_term_sum_1 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [is_term_sum_1, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

private lemma expansion_coeff_eq (z f : F) (i : ℤ) : (P.exists_dual_tangent_expansion z f).coeff i = P.exists_nonzero_coeff_expansion z i f := by
  have h : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.valuation_pow_degree_le_of_total_degree_le f, fun i hi => ?_⟩).isPWO
    by_contra hlt
    exact hi (by simp [Place_1.exists_nonzero_coeff_expansion, not_le.1 hlt])
  unfold Place_1.exists_dual_tangent_expansion
  simp only [h, ↓reduceDIte]

private lemma expansion_level_of_valuation (z f : F) : mv_polynomial_level_condition (P.valuation_pow_degree_le_of_total_degree_le f) (P.exists_dual_tangent_expansion z f) := by
  intro i hi
  rw [expansion_coeff_eq]
  simp [Place_1.exists_nonzero_coeff_expansion, hi]

variable [IsCurveFunctionField k F]

private lemma expansion_coeff_of_approximation (hU : polynomial_condition_over_intermediate_field) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F} {N : ℤ}
    (h : P.finrank_le_sum_local_contributions N (f - is_term_sum_1 z s e d)) (i : ℤ) (hi : i < N) :
    P.exists_nonzero_coeff_expansion z i f = ∑ j ∈ s with e j = i, d j := by
  obtain ⟨m0, hm0⟩ := (s.image e).bddBelow
  have h_loc_24250 : ∀ j ∈ s, m0 ≤ e j := fun j hj =>
    hm0 (Finset.mem_coe.2 (Finset.mem_image_of_mem e hj))
  obtain ⟨c, hc⟩ : ∃ c : ℤ → k, ∀ i, c i = ∑ j ∈ s with e j = i, d j := ⟨_, fun _ => rfl⟩
  have hsplit : is_term_sum_1 z s e d = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) +
      ∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j := by
    rw [is_term_sum_1, ← Finset.sum_filter_add_sum_filter_not s (fun j => e j < N)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun j => e j < N))
      (t := Finset.Ico (min N m0) N) (g := e) ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hc, map_sum, Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun j hj => ?_
      · exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [(Finset.mem_filter.1 hj).2]
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico]
      exact ⟨le_trans (min_le_right _ _) (h_loc_24250 j hj.1), hj.2⟩
  have h_mem_588 : P.finrank_le_sum_local_contributions N (∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j) := by
    refine local_bound_sum P hA _ _ fun j hj => ?_
    have := place_bound_const_mul P hM (constant_regular_at_place_1 P hC (d j)) (power_mem_local_bound P hM hC hz (e j))
    rw [zero_add] at this
    exact place_order_antitone P (not_lt.1 (Finset.mem_filter.1 hj).2) this
  obtain ⟨g, hg, h_loc_14390⟩ := exists_pow_mul_of_coeff_vanish P hM hC hz (hA k F P N _ _ h h_mem_588)
  have hfeq : f = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) + z ^ N * g := by
    rw [← h_loc_14390, hsplit]
    ring
  obtain ⟨hei_109, hmid⟩ := hU k F P z f g (min N m0) N c hz hg (min_le_left _ _) hfeq
  rw [← hc]
  by_cases has_fderiv_at_im_of_has_deriv_at : i < min N m0
  · rw [hei_109 i has_fderiv_at_im_of_has_deriv_at, hc]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := h_loc_24250 j (Finset.mem_filter.1 hj).1
    have h2 := (Finset.mem_filter.1 hj).2
    have h3 : min N m0 ≤ m0 := min_le_right _ _
    omega
  · exact hmid i (Finset.mem_Ico.2 ⟨not_lt.1 has_fderiv_at_im_of_has_deriv_at, hi⟩)

private lemma level_of_term_sum (hU : polynomial_condition_over_intermediate_field) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F}
    {N : ℤ} (h : P.finrank_le_sum_local_contributions N (f - is_term_sum_1 z s e d)) :
    mv_polynomial_level_condition N (P.exists_dual_tangent_expansion z f - finite_laurent_sum s e d) := by
  intro i hi
  rw [HahnSeries.coeff_sub, expansion_coeff_eq, coeff_sum_laurent_monomials, expansion_coeff_of_approximation P hU hM hA hC hz h i hi,
    sub_self]

private lemma expansion_term_sum (hU : polynomial_condition_over_intermediate_field) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    P.exists_dual_tangent_expansion z (is_term_sum_1 z s e d) = finite_laurent_sum s e d := by
  refine eq_of_all_levels fun N => level_of_term_sum P hU hM hA hC hz ?_
  rw [sub_self]
  exact Or.inl rfl

private lemma exists_laurent_approximation_2 (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (f : F) (N : ℤ) : ∃ (s : Finset ℕ) (e : ℕ → ℤ) (d : ℕ → k),
      (∀ j ∈ s, P.valuation_pow_degree_le_of_total_degree_le f ≤ e j) ∧ P.finrank_le_sum_local_contributions N (f - is_term_sum_1 z s e d) := by
  have h_loc_8439 := ne_zero_of_order_one_1 P hz
  have key : ∀ n : ℕ, P.finrank_le_sum_local_contributions 0 (P.exists_extension_of_bounded_punctured z f n) ∧
      f - is_term_sum_1 z (Finset.range n) (fun j => P.valuation_pow_degree_le_of_total_degree_le f + j) (fun j => P.val (P.exists_extension_of_bounded_punctured z f j)) =
        z ^ (P.valuation_pow_degree_le_of_total_degree_le f + n) * P.exists_extension_of_bounded_punctured z f n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show P.finrank_le_sum_local_contributions 0 (f * z ^ (-P.valuation_pow_degree_le_of_total_degree_le f))
        by_cases pair_eq_code_of_equality : f = 0
        · exact Or.inl (by simp [pair_eq_code_of_equality])
        · have := place_bound_const_mul P hM (Or.inr le_rfl : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le f) f) (power_mem_local_bound P hM hC hz (-P.valuation_pow_degree_le_of_total_degree_le f))
          rwa [add_neg_cancel] at this
      · simp only [is_term_sum_1, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero]
        show f = z ^ P.valuation_pow_degree_le_of_total_degree_le f * (f * z ^ (-P.valuation_pow_degree_le_of_total_degree_le f))
        rw [mul_comm, mul_assoc, ← zpow_add₀ h_loc_8439, neg_add_cancel, zpow_zero, mul_one]
    | succ n ih =>
      obtain ⟨hr, heq⟩ := ih
      refine ⟨?_, ?_⟩
      · show P.finrank_le_sum_local_contributions 0 ((P.exists_extension_of_bounded_punctured z f n - algebraMap k F (P.val (P.exists_extension_of_bounded_punctured z f n))) / z)
        rw [div_eq_mul_inv, ← zpow_neg_one]
        have := place_bound_const_mul P hM (hV k F P _ hr) (power_mem_local_bound P hM hC hz (-1))
        rwa [add_neg_cancel] at this
      · have hs : is_term_sum_1 z (Finset.range (n + 1)) (fun j => P.valuation_pow_degree_le_of_total_degree_le f + j)
            (fun j => P.val (P.exists_extension_of_bounded_punctured z f j)) =
            is_term_sum_1 z (Finset.range n) (fun j => P.valuation_pow_degree_le_of_total_degree_le f + j) (fun j => P.val (P.exists_extension_of_bounded_punctured z f j)) +
              algebraMap k F (P.val (P.exists_extension_of_bounded_punctured z f n)) * z ^ (P.valuation_pow_degree_le_of_total_degree_le f + n) := by
          simp only [is_term_sum_1, Finset.sum_range_succ]
        rw [hs, ← sub_sub, heq]
        show _ = z ^ (P.valuation_pow_degree_le_of_total_degree_le f + ((n + 1 : ℕ) : ℤ)) *
          ((P.exists_extension_of_bounded_punctured z f n - algebraMap k F (P.val (P.exists_extension_of_bounded_punctured z f n))) / z)
        rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ h_loc_8439]
        field_simp
  refine ⟨Finset.range (N - P.valuation_pow_degree_le_of_total_degree_le f).toNat, fun j => P.valuation_pow_degree_le_of_total_degree_le f + j, fun j => P.val (P.exists_extension_of_bounded_punctured z f j),
    fun j _ => by dsimp only; omega, ?_⟩
  obtain ⟨hr, heq⟩ := key (N - P.valuation_pow_degree_le_of_total_degree_le f).toNat
  rw [heq]
  have := place_bound_const_mul P hM (power_mem_local_bound P hM hC hz (P.valuation_pow_degree_le_of_total_degree_le f + (N - P.valuation_pow_degree_le_of_total_degree_le f).toNat)) hr
  rw [add_zero] at this
  exact place_order_antitone P (by omega) this

private lemma expansion_add_1 (hU : polynomial_condition_over_intermediate_field) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hV : intermediate_polynomial_condition_4) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f g : F) :
    P.exists_dual_tangent_expansion z (f + g) = P.exists_dual_tangent_expansion z f + P.exists_dual_tangent_expansion z g := by
  refine eq_of_all_levels fun N => ?_
  obtain ⟨s, e, d, -, hf⟩ := exists_laurent_approximation_2 P hM hC hV hz f N
  obtain ⟨t, e', d', -, hg⟩ := exists_laurent_approximation_2 P hM hC hV hz g N
  have hfg : P.finrank_le_sum_local_contributions N (f + g - is_term_sum_1 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d')) := by
    rw [← term_sum_add]
    have := hA k F P N _ _ hf hg
    rwa [show f - is_term_sum_1 z s e d + (g - is_term_sum_1 z t e' d') =
      f + g - (is_term_sum_1 z s e d + is_term_sum_1 z t e' d') by ring] at this
  have h3 := level_of_term_sum P hU hM hA hC hz hfg
  rw [← monomial_sum_add] at h3
  have key : ∀ A B C S T : LaurentSeries k,
      A - (B + C) = (A - (S + T)) - ((B - S) + (C - T)) := by
    intros
    ring
  rw [key _ _ _ (finite_laurent_sum s e d) (finite_laurent_sum t e' d')]
  exact polynomial_level_sub h3 (polynomial_level_add (level_of_term_sum P hU hM hA hC hz hf)
    (level_of_term_sum P hU hM hA hC hz hg))

private lemma expansion_mul (hU : polynomial_condition_over_intermediate_field) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hV : intermediate_polynomial_condition_4) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f g : F) :
    P.exists_dual_tangent_expansion z (f * g) = P.exists_dual_tangent_expansion z f * P.exists_dual_tangent_expansion z g := by
  refine eq_of_all_levels fun N => ?_
  have h_loc_8439 := ne_zero_of_order_one_1 P hz
  obtain ⟨s, e, d, lie_weight_generator, hf⟩ := exists_laurent_approximation_2 P hM hC hV hz f (N - min (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le g))
  obtain ⟨t, e', d', -, hg⟩ := exists_laurent_approximation_2 P hM hC hV hz g (N - min (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le g))
  have hfg : P.finrank_le_sum_local_contributions N (f * g -
      is_term_sum_1 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2)) := by
    rw [← term_sum_mul h_loc_8439]
    have e1 := place_order_antitone P (show N ≤ N - min (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le g) + P.valuation_pow_degree_le_of_total_degree_le g by omega) (place_bound_const_mul P hM hf (Or.inr le_rfl : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le g) g))
    have e2 := place_order_antitone P (show N ≤ P.valuation_pow_degree_le_of_total_degree_le f + (N - min (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le g)) by omega) (place_bound_const_mul P hM (term_sum_order_lower_bound P hM hA hC hz d lie_weight_generator) hg)
    have := hA k F P N _ _ e1 e2
    rwa [show (f - is_term_sum_1 z s e d) * g + is_term_sum_1 z s e d * (g - is_term_sum_1 z t e' d') =
      f * g - is_term_sum_1 z s e d * is_term_sum_1 z t e' d' by ring] at this
  have h3 := level_of_term_sum P hU hM hA hC hz hfg
  rw [← monomial_sum_mul] at h3
  have h1 := polynomial_level_mono (show N ≤ N - min (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le g) + P.valuation_pow_degree_le_of_total_degree_le g by omega)
    (polynomial_level_mul (level_of_term_sum P hU hM hA hC hz hf) (expansion_level_of_valuation P z g))
  have h2 := polynomial_level_mono (show N ≤ P.valuation_pow_degree_le_of_total_degree_le f + (N - min (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le g)) by omega)
    (polynomial_level_mul (polynomial_level_of_exponent_lower_bound d lie_weight_generator) (level_of_term_sum P hU hM hA hC hz hg))
  have key : ∀ A B C S T : LaurentSeries k,
      A - B * C = (A - S * T) - ((B - S) * C + S * (C - T)) := by
    intros
    ring
  rw [key _ _ _ (finite_laurent_sum s e d) (finite_laurent_sum t e' d')]
  exact polynomial_level_sub h3 (polynomial_level_add h1 h2)

private lemma laurent_expansion_scalar (hU : polynomial_condition_over_intermediate_field) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (c : k) :
    P.exists_dual_tangent_expansion z (algebraMap k F c) = algebraMap k (LaurentSeries k) c := by
  have h := expansion_term_sum P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 0) (fun _ => c)
  simp only [is_term_sum_1, finite_laurent_sum, Finset.sum_singleton, zpow_zero, mul_one] at h
  rw [h, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

private lemma expansion_uniformizer (hU : polynomial_condition_over_intermediate_field) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : P.exists_dual_tangent_expansion z z = HahnSeries.single (1 : ℤ) (1 : k) := by
  have h := expansion_term_sum P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 1) (fun _ => (1 : k))
  simpa [is_term_sum_1, finite_laurent_sum] using h

end IdealGenerators_2

open IdealGenerators_2 in
theorem ideal_subfield_valuation_condition : intermediate_field_valuation_hypothesis_4 := by
  intro _ hU hM hA hC _ hV k F _ _ _ _ P z hz
  refine ⟨{ toFun := P.exists_dual_tangent_expansion z
            map_one' := ?_
            map_mul' := expansion_mul P hU hM hA hC hV hz
            map_zero' := ?_
            map_add' := expansion_add_1 P hU hM hA hC hV hz
            commutes' := laurent_expansion_scalar P hU hM hA hC hz }, fun _ => rfl,
    expansion_uniformizer P hU hM hA hC hz⟩
  · simpa using laurent_expansion_scalar P hU hM hA hC hz 1
  · simpa using laurent_expansion_scalar P hU hM hA hC hz 0

end w_arith.IntermediateFieldIndependence_2
