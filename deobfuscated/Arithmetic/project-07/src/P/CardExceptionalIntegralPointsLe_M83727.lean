module
public import P.Value_M15303
public import P.RightEqOneOfMulEqOne_M63991
public import P.ExceptionalPrimeSetFinite_M90860
public import P.FinitePlaceOrderEstimate_M00611

@[expose] public section

noncomputable section

namespace Corollaries_1.PolynomialAdjoin

open NumberField Height Real Module Polynomial w_arith.V.EffectiveForm_1 w_arith.quadratic_field_conjugate_height_bound Corollaries_1.Curves_1

namespace PolynomialHeights_3

variable {F : Type} [Field F] [NumberField F]

theorem log_height_eval_le_3 (p : F[X]) {m : ℕ} {c : ℝ} (hp : p.natDegree ≤ m)
    (hc : ∀ j, logHeight₁ (p.coeff j) ≤ c) (x : F) :
    logHeight₁ (p.eval x) ≤ finrank ℚ F * log (m + 1) + (m + 1) * (c + m * logHeight₁ x) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr
  calc ∑ j ∈ Finset.range (m + 1), logHeight₁ (p.coeff j * x ^ j)
      ≤ ∑ _j ∈ Finset.range (m + 1), (c + m * logHeight₁ x) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow]
        exact add_le_add (hc j) (mul_le_mul_of_nonneg_right hj' (zero_le_logHeight₁ x))
    _ = (m + 1) * (c + m * logHeight₁ x) := by simp; ring

theorem log_height_eval_le_1 (p : F[X]) {n : ℕ} {c b J : ℝ} (hp : p.natDegree ≤ n)
    (hc : ∀ j, logHeight₁ (p.coeff j) ≤ c) {x : F} (hx : logHeight₁ x ≤ b) (he : (finrank ℚ F : ℝ) ≤ n)
    (blo_104 : 1 ≤ J) : logHeight₁ (p.eval x) ≤ (n + 1) * ((n + 1) * J + c + n * b) := by
  have h := log_height_eval_le_3 p hp hc x
  have exh_100 : log ((n : ℝ) + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : (finrank ℚ F : ℝ) * log (n + 1) ≤ (n + 1) * ((n + 1) * J) := by
    have := mul_le_mul he exh_100 (Real.log_nonneg (by linarith)) hn
    nlinarith
  have h2 : ((n : ℝ) + 1) * (c + n * logHeight₁ x) ≤ (n + 1) * (c + n * b) := by gcongr
  nlinarith


theorem height_bound_of_fraction_representation {n d : ℕ} {J : ℝ} {A : F[X][X]} {B : F[X]}
    (hAB : represents_fraction (fun c : F => logHeight₁ c ≤ J) d n A B) (hd : d ≤ n) (he : (finrank ℚ F : ℝ) ≤ n)
    (blo_104 : 1 ≤ J) {x y : F} (hx : logHeight₁ x ≤ n * J) (hy : logHeight₁ y ≤ n * J) :
    logHeight₁ (A.evalEval x y / B.eval x) ≤ 8 * (n + 1) ^ 4 * J := by
  obtain ⟨valuation_test_element, h_loc_13737, -, h_le_2249, h_le_13, hBS⟩ := hAB
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hc : ∀ i, logHeight₁ ((A.map (evalRingHom x)).coeff i) ≤
      (n + 1) * ((n + 1) * J + J + n * (n * J)) := by
    intro i
    rw [coeff_map, coe_evalRingHom]
    exact log_height_eval_le_1 _ (h_loc_13737 i) (h_le_13 i) hx he blo_104
  have hA : logHeight₁ (A.evalEval x y) ≤
      (n + 1) * ((n + 1) * J + (n + 1) * ((n + 1) * J + J + n * (n * J)) + n * (n * J)) := by
    rw [← map_evalRingHom_eval]
    exact log_height_eval_le_1 _ (natDegree_map_le.trans (by omega)) hc hy he blo_104
  have hB : logHeight₁ (B.eval x) ≤ (n + 1) * ((n + 1) * J + J + n * (n * J)) :=
    log_height_eval_le_1 _ h_le_2249 hBS hx he blo_104
  rw [div_eq_mul_inv]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h0 : 0 ≤ J * (7 * n ^ 4 + 27 * n ^ 3 + 39 * n ^ 2 + 22 * n + 3) := by positivity
  nlinarith

omit [NumberField F] in
theorem normalized_cubic_product (e : Fin 3 → F) (he : e 1 - e 0 ≠ 0) (u : F) :
    specialized_monomial_linear_map ![1, (e 2 - e 0) / (e 1 - e 0)] ((u - e 0) / (e 1 - e 0)) =
      (∏ a, (u - e a)) / (e 1 - e 0) ^ 3 := by
  simp only [specialized_monomial_linear_map, w_arith.quadratic_field_conjugate_height_bound.integral_family_over_fraction_field, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ]
  simp
  field_simp
  ring

theorem field_tuple_one_pair {l : F} (h0 : l ≠ 0) (h1 : l ≠ 1) : field_tuple_condition ![1, l] := by
  refine ⟨rfl, ?_⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [w_arith.quadratic_field_conjugate_height_bound.integral_family_over_fraction_field] at hab ⊢ <;>
    first | exact absurd hab h0 | exact absurd hab.symm h0 | exact absurd hab h1 | exact absurd hab.symm h1

theorem normalized_triple_condition (e : Fin 3 → F) (he : Function.Injective e) :
    field_tuple_condition ![1, (e 2 - e 0) / (e 1 - e 0)] := by
  have hd : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (he.ne (by decide))
  refine field_tuple_one_pair (div_ne_zero (sub_ne_zero.mpr (he.ne (by decide))) hd) fun h => ?_
  exact he.ne (show (2 : Fin 3) ≠ 1 by decide) (by
    have := (div_eq_one_iff_eq hd).mp h
    linear_combination this)

variable {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)}

open scoped Classical in
theorem car_100 (common : dedekind_uniform_bound_2) (hP : P.Monic) (hirr : Irreducible P) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P n)
    (hT : integral_pair_condition P J T) {H : F[X][X]} (hH : H ≠ 0) (hlt : H.natDegree < P.natDegree)
    (hc : ∀ i, (H.coeff i).natDegree ≤ n) :
    (T.filter fun z : Fin 2 → ℤ => H.evalEval (z 0 : F) (z 1 : F) = 0).card ≤ 16 * n ^ 3 := by
  have h := common F n P H hP hirr exists_weighted_homogeneous_monic_relation hH hlt hc
  have hsub : ((T.filter fun z : Fin 2 → ℤ => H.evalEval (z 0 : F) (z 1 : F) = 0 : Finset _) : Set (Fin 2 → ℤ)) ⊆
      {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : F) (z 1 : F) = 0} := by
    intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨(hT z hz.1).2, hz.2⟩
  have := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

theorem card_vertical_fiber_le (common : dedekind_uniform_bound_2) (hP : P.Monic) (hirr : Irreducible P) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P n)
    (hT : integral_pair_condition P J T) (hpos : 0 < P.natDegree) (c : ℤ) :
    (T.filter fun z => z 0 = c).card ≤ 16 * n ^ 3 := by
  have hn : 1 ≤ n := hpos.trans_le exists_weighted_homogeneous_monic_relation.1
  refine le_trans (Finset.card_le_card ?_) (car_100 (F := ℚ) common hP hirr exists_weighted_homogeneous_monic_relation hT
    (H := C (X - C (c : ℚ))) (C_ne_zero.mpr (X_sub_C_ne_zero _)) (by rw [natDegree_C]; exact hpos) ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [evalEval_C]
    simp [hz.2]
  · intro i
    rw [coeff_C]
    split_ifs
    · rw [natDegree_X_sub_C]; exact hn
    · simp

open scoped Classical in
theorem fraction_representation_bound (common : dedekind_uniform_bound_2) (hP : P.Monic) (hirr : Irreducible P) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P n)
    (hT : integral_pair_condition P J T) {S : F → Prop} {A : F[X][X]} {B : F[X]} (hAB : represents_fraction S P.natDegree n A B)
    (hnc : ∀ c, A ≠ C (C c * B)) {s : Finset (Fin 2 → ℤ)} (hs : s ⊆ T)
    (hB : ∀ z ∈ s, B.eval (z 0 : F) ≠ 0) (c : F) :
    (s.filter fun z => value_1 A B z = c).card ≤ 16 * n ^ 3 := by
  obtain ⟨valuation_test_element, h_loc_13737, -, h_le_2249, -, -⟩ := hAB
  refine le_trans (Finset.card_le_card ?_) (car_100 common hP hirr exists_weighted_homogeneous_monic_relation hT
    (H := A - C (C c * B)) (sub_ne_zero.mpr (hnc c)) ?_ ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hs hz.1, ?_⟩
    have h := hz.2
    rw [value_1, div_eq_iff (hB z hz.1)] at h
    rw [evalEval_sub, evalEval_C, h]
    simp
  · refine (natDegree_sub_le _ _).trans_lt ?_
    rw [natDegree_C]
    exact max_lt valuation_test_element (by omega)
  · intro i
    rw [coeff_sub, coeff_C]
    refine (natDegree_sub_le _ _).trans (max_le (h_loc_13737 i) ?_)
    split_ifs
    · exact (natDegree_C_mul_le c B).trans h_le_2249
    · simp

theorem auxiliary_index_card_le {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) :
    16 * n ^ 3 * n + 16 * n ^ 3 * 3 + 16 * n ^ 3 * G (20 * (n + 1) ^ 5) ≤ G' n := by
  have g := hG.1
  have h1 : n + 1 ≤ G^[2] n := g.up (i := 1) (g.weight_lt_of_boundary_bound n) (by norm_num)
  have h5 : 5 ≤ G^[2] n := le_trans (by norm_num) (g.thousand_le_majorant n)
  have h3 : (n + 1) ^ 5 ≤ G^[3] n := g.pow_le_span_bounded_monomials h1 h5
  have h_le_6587 : 20 ≤ G^[3] n := g.up (le_trans (by norm_num) (g.thousand_le_majorant n)) (by norm_num)
  have h4 : 20 * (n + 1) ^ 5 ≤ G^[4] n := g.mat_101 h_le_6587 h3
  have real_log_identity : G (20 * (n + 1) ^ 5) ≤ G^[5] n := g.apply_le_iterate_succ h4
  have hn : n ≤ G^[5] n := g.le_iterate_of_growth 5 n
  have h80 : 80 ≤ G^[5] n := g.up (le_trans (by norm_num) (g.thousand_le_majorant n)) (by norm_num)
  refine hG.le (i := 6) ?_ (by norm_num)
  calc _ ≤ 16 * (G^[5] n) ^ 3 * G^[5] n + 16 * (G^[5] n) ^ 3 * G^[5] n + 16 * (G^[5] n) ^ 3 * G^[5] n := by
        gcongr; omega
    _ = 48 * (G^[5] n) ^ 4 := by ring
    _ ≤ G^[5] n * (G^[5] n) ^ 4 := by gcongr; omega
    _ = (G^[5] n) ^ 5 := by ring
    _ ≤ G^[6] n := g.pow_le_span_bounded_monomials le_rfl (by omega)

end PolynomialHeights_3

open PolynomialHeights_3 in
theorem exponent_pair_of_lift (common : dedekind_uniform_bound_2) (meet : exceptional_prime_weight_bound_of_power_ratio) (G G' : ℕ → ℕ) (hG : Lift G G')
    (line : tuple_card_bound_of_prime_support G) : exponent_pair_criterion G' rational_pair_condition := by
  classical
  intro n J P T F _ _ blo_104 hP hirr exists_weighted_homogeneous_monic_relation hT hF hD
  obtain ⟨A, A', B, e, E, hA, -, hnc, he, bra_100, hE, h_ne_zero_976⟩ := hD
  have hpos : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hA.1
  have hfin : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF.1
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_loc_5194 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_loc_493 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    simpa using mul_le_mul hfin h_loc_5194 (log_nonneg (by norm_num)) hn
  have h_loc_16434 : ∀ z ∈ T, ∀ i, logHeight₁ ((z i : ℤ) : F) ≤ n * J := fun z hz i =>
    (w_arith.number_field_dedekind_domain_condition.dedekind_prime_of_valuation_condition.log_height_int_le_of_abs_le (F := F) (z i) (one_le_exp h_loc_16021)
      ((hT z hz).1 i)).trans (by rw [log_exp]; exact mul_le_mul_of_nonneg_right hfin h_loc_16021)
  have has_matrix_derivative_at_ratio : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (he.ne (by decide))
  have h_le_1599 : ∀ x a, logHeight₁ (x - e a) ≤ n + logHeight₁ x + J := fun x a => by
    have := logHeight₁_sub_le x (e a)
    rw [totalWeight_eq_finrank] at this
    linarith [bra_100 a]
  have h_loc_4154 : ∀ x y : F, logHeight₁ (x / y) ≤ logHeight₁ x + logHeight₁ y := fun x y => by
    rw [div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  obtain ⟨J', hJ'⟩ : ∃ J', J' = 20 * ((n : ℝ) + 1) ^ 4 * J := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = 20 * (n + 1) ^ 5 := ⟨_, rfl⟩
  have harnack_imaginary_part : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have h_mem_733 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 4 * J := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have h_le_2654 : J ≤ ((n : ℝ) + 1) ^ 4 * J := le_mul_of_one_le_left h_loc_16021 harnack_imaginary_part
  have hφ : ∀ z ∈ T, logHeight₁ ((value_1 A B z - e 0) / (e 1 - e 0)) ≤ J' := by
    intro z hz
    have hu : logHeight₁ (value_1 A B z) ≤ 8 * ((n : ℝ) + 1) ^ 4 * J :=
      height_bound_of_fraction_representation hA exists_weighted_homogeneous_monic_relation.1 hfin blo_104 (h_loc_16434 z hz 0) (h_loc_16434 z hz 1)
    have h1 := h_le_1599 (value_1 A B z) 0
    have h2 := h_le_1599 (e 1) 0
    have h3 := h_loc_4154 (value_1 A B z - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [bra_100 1]
  have homogeneous_pred : logHeight₁ ((e 2 - e 0) / (e 1 - e 0)) ≤ J' := by
    have h1 := h_le_1599 (e 2) 0
    have h2 := h_le_1599 (e 1) 0
    have h3 := h_loc_4154 (e 2 - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [bra_100 1, bra_100 2]
  obtain ⟨T₁, hT₁⟩ : ∃ s, s = T.filter fun z => z 0 ∉ E := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ s, s = T₁.filter fun z => ∏ a, (value_1 A B z - e a) ≠ 0 := ⟨_, rfl⟩
  have hm₁ : ∀ z, z ∈ T₁ ↔ z ∈ T ∧ z 0 ∉ E := fun z => by rw [hT₁, Finset.mem_filter]
  have hm₂ : ∀ z, z ∈ T₂ ↔ z ∈ T₁ ∧ ∏ a, (value_1 A B z - e a) ≠ 0 := fun z => by rw [hT₂, Finset.mem_filter]
  have hsq : ∀ z ∈ T₁, value_1 A' B z ^ 2 = ∏ a, (value_1 A B z - e a) := fun z hz =>
    (h_ne_zero_976 z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).2
  have hB₁ : ∀ z ∈ T₁, B.eval (z 0 : F) ≠ 0 := fun z hz => (h_ne_zero_976 z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).1
  have scaled_root_bound : ∀ z ∈ T₂, specialized_monomial_linear_map ![1, (e 2 - e 0) / (e 1 - e 0)] ((value_1 A B z - e 0) / (e 1 - e 0)) =
      value_1 A' B z ^ 2 / (e 1 - e 0) ^ 3 := fun z hz => by
    rw [normalized_cubic_product e has_matrix_derivative_at_ratio, hsq z ((hm₂ z).1 hz).1]
  have wed_100 : ∀ z ∈ T₂, value_1 A' B z ≠ 0 := fun z hz h0 => by
    apply ((hm₂ z).1 hz).2
    rw [← hsq z ((hm₂ z).1 hz).1, h0]
    simp
  have hrn : ∀ z ∈ T₂, specialized_monomial_linear_map ![1, (e 2 - e 0) / (e 1 - e 0)] ((value_1 A B z - e 0) / (e 1 - e 0)) ≠ 0 :=
    fun z hz => by rw [scaled_root_bound z hz]; exact div_ne_zero (pow_ne_zero _ (wed_100 z hz)) (pow_ne_zero _ has_matrix_derivative_at_ratio)
  have hnn' : n + 1 ≤ n' := by
    have : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have h_loc_8274 : ((T₂.image fun z => (value_1 A B z - e 0) / (e 1 - e 0)).card : ℝ) ≤ G n' * exp (J' / (n' + 1)) := by
    refine line 1 n' J' F ![1, (e 2 - e 0) / (e 1 - e 0)] (fun _ => 0) _ (by omega) ⟨hF.1.trans (by omega), ?_⟩
      ?_ (normalized_triple_condition e he) ?_ ?_ ?_
    · rw [hJ']; linarith [hF.2]
    · rw [hJ']; nlinarith
    · intro j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, logHeight₁_one]
        rw [hJ']; positivity
      · simpa using homogeneous_pred
    · intro _
      rw [logHeight₁_zero, hJ']
      positivity
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hrn z hz, hφ z ((hm₁ z).1 ((hm₂ z).1 hz).1).1, fun x₀ hx₀ => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx₀
      have hm := meet F 2 1 _ _ _ (value_1 A' B z / value_1 A' B w) (normalized_triple_condition e he) (hrn z hz) (hrn w hw)
        (by rw [scaled_root_bound z hz, scaled_root_bound w hw]; field_simp [wed_100 w hw, has_matrix_derivative_at_ratio])
      norm_num [Nat.choose] at hm
      refine (w_arith.quadratic_field_conjugate_height_bound.siegel_generator_of_lift.prime_power_weight_bound_mono
        ((w_arith.quadratic_field_conjugate_height_bound.siegel_generator_of_lift.exceptional_prime_set_finite w_arith.IntegralWeierstrassModels_2.finite_place_order_estimate _ (hrn z hz)).subset
          Set.sdiff_subset) (Set.sdiff_subset_sdiff_right Set.subset_union_left)).trans ?_
      have : (n : ℝ) ≤ n' := by exact_mod_cast (Nat.le_succ n).trans hnn'
      linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    rw [exp_le_exp, hJ', hn', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hc1 : (T.filter fun z => z 0 ∈ E).card ≤ 16 * n ^ 3 * n := by
    refine (Finset.card_le_mul_card_image (f := fun z : Fin 2 → ℤ => z 0) _ (16 * n ^ 3)
      fun c _ => ?_).trans ?_
    · refine le_trans (Finset.card_le_card ?_) (card_vertical_fiber_le common hP hirr exists_weighted_homogeneous_monic_relation hT hpos c)
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    · gcongr
      refine (Finset.card_le_card ?_).trans hE
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hz).2
  have nor_101 : (T₁.filter fun z => ¬∏ a, (value_1 A B z - e a) ≠ 0).card ≤ 16 * n ^ 3 * 3 := by
    refine (Finset.card_le_mul_card_image (f := fun z => value_1 A B z) _ (16 * n ^ 3) fun c _ => ?_).trans ?_
    · refine fraction_representation_bound common hP hirr exists_weighted_homogeneous_monic_relation hT hA hnc ?_ ?_ c
      · intro z hz
        exact ((hm₁ z).1 (Finset.mem_filter.mp hz).1).1
      · intro z hz
        exact hB₁ z (Finset.mem_filter.mp hz).1
    · gcongr
      refine (Finset.card_le_card (t := Finset.univ.image e) ?_).trans (Finset.card_image_le.trans (by simp))
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      have h := (Finset.mem_filter.mp hz).2
      obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp (not_not.mp h)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (sub_eq_zero.mp ha).symm⟩
  have hc3 : T₂.card ≤ 16 * n ^ 3 * (T₂.image fun z => (value_1 A B z - e 0) / (e 1 - e 0)).card := by
    refine Finset.card_le_mul_card_image _ _ fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    refine le_trans (Finset.card_le_card ?_) (fraction_representation_bound common hP hirr exists_weighted_homogeneous_monic_relation hT hA hnc
      (s := T₁) (fun z hz => ((hm₁ z).1 hz).1) hB₁ (value_1 A B w))
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨((hm₂ z).1 hz.1).1, ?_⟩
    have h := hz.2
    rwa [div_left_inj' has_matrix_derivative_at_ratio, sub_left_inj] at h
  have hs1 : (T.filter fun z => z 0 ∈ E).card + T₁.card = T.card := by
    rw [hT₁]; exact Finset.card_filter_add_card_filter_not _
  have det_eq_weight_two_minor : (T₁.filter fun z => ¬∏ a, (value_1 A B z - e a) ≠ 0).card + T₂.card = T₁.card := by
    rw [hT₂, add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hN : (T.card : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
      16 * n ^ 3 * (T₂.image fun z => (value_1 A B z - e 0) / (e 1 - e 0)).card := by
    have : T.card ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
        16 * n ^ 3 * (T₂.image fun z => (value_1 A B z - e 0) / (e 1 - e 0)).card := by linarith
    exact_mod_cast this
  have h_le_7775 : ((16 * n ^ 3 * n + 16 * n ^ 3 * 3 + 16 * n ^ 3 * G (20 * (n + 1) ^ 5) : ℕ) : ℝ) ≤ G' n := by
    exact_mod_cast auxiliary_index_card_le hG n
  push_cast at h_le_7775
  rw [hn'] at h_loc_8274
  have number_field_polynomial_4 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hX := h_loc_8274.trans (mul_le_mul_of_nonneg_left (hn' ▸ parabolic_lie_automorphism_exp_of_nilpotent_ad) (Nat.cast_nonneg _))
  have hc : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX hc, mul_le_mul_of_nonneg_right h_le_7775 (exp_pos (J / (n + 1))).le,
    mul_le_mul_of_nonneg_left number_field_polynomial_4 (by positivity : (0 : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3)]

end Corollaries_1.PolynomialAdjoin
