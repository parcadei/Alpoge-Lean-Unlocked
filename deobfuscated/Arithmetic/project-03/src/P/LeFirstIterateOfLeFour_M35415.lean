module
public import P.PointValueBound_M07030
public import P.SubmoduleLimitModelMono_M38186
public import P.HeightZeroAndOne_M66401

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.RelativeNumberFields
open Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}


lemma transcendental_of_derivation_ne_zero_1 {D : Derivation F K K} {a : K} (h_loc_21159 : D a ≠ 0) :
    Transcendental F a := by
  intro halg
  have hsep : (minpoly F a).Separable := (minpoly.irreducible halg.isIntegral).separable
  have h1 := hsep.aeval_derivative_ne_zero (minpoly.aeval F a)
  have h2 := D.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h2
  exact (mul_ne_zero h1 h_loc_21159) h2.symm

lemma window_iterate_mono (hG : Num_100 G) {i j : ℕ} (b : ℕ) (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  (polynomial_presentation_property G hG).2.2.2.1 i j b b hij le_rfl

lemma iterate_succ_bounds_arithmetic (hG : Num_100 G) {i b x z : ℕ} (hx : x ≤ G^[i] b) (hz : z ≤ G^[i] b) :
    x + z ≤ G^[i + 1] b ∧ x * z ≤ G^[i + 1] b ∧ x ^ z ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, -⟩ := (polynomial_presentation_property G hG).2.2.2.2.1 i b x z hx hz
  exact ⟨h1, h2, h3⟩

lemma le_first_iterate_of_le_four (hG : Num_100 G) (b : ℕ) {x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans ((polynomial_presentation_property G hG).2.2.2.2.2.1 b)

omit [NumberField F] in
lemma eval_eval_eq_eval_map (Ψ : F[X][X]) (x z : F) :
    Ψ.evalEval x z = (Ψ.map (evalRingHom x)).eval z := by
  simp only [evalEval, eval_map]
  exact (Polynomial.hom_eval₂ Ψ (RingHom.id _) (evalRingHom x) (C z)).trans (by simp)

lemma height_root_le_of_coeff_bound {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) {D : ℕ}
    {M : ℝ} (hD : c.natDegree ≤ D) (hM : ∀ i, ht (c.coeff i) ≤ M) : ht x ≤ (D + 1) * (1 + M) := by
  have h1 := root_height_le hc hx
  have first_period_eq : 0 ≤ M := (abc_height_nonneg _).trans (hM 0)
  have exh_100 : Real.log (c.natDegree + 1) ≤ c.natDegree := by
    have := Real.log_le_sub_one_of_pos (x := (c.natDegree : ℝ) + 1) (by positivity); linarith
  have hsum : ∑ i ∈ Finset.range (c.natDegree + 1), ht (c.coeff i) ≤ (c.natDegree + 1) * M := by
    calc _ ≤ ∑ i ∈ Finset.range (c.natDegree + 1), M := Finset.sum_le_sum fun i _ => hM i
      _ = _ := by simp
  have hD' : (c.natDegree : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [mul_le_mul_of_nonneg_right hD' first_period_eq]

lemma height_eval_le_of_coeff_bound {q : F[X]} {D : ℕ} {h : ℝ} (hq : q.natDegree ≤ D)
    (hh : ∀ j, ht (q.coeff j) ≤ h) (h0 : 0 ≤ h) (x : F) :
    ht (q.eval x) ≤ 2 * (D + 1) ^ 3 * (1 + h + ht x) := by
  have hS := uniform_basis_bound_const hq hh h0
  have h1 := height_eval_eval_le hS x 0
  rw [evalEval_C, height_zero_and_one.1] at h1
  have hx := abc_height_nonneg x
  have exh_100 : Real.log ((D : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (D : ℝ) + 1) (by positivity); linarith
  have e1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have e2 : ((D : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 3 := pow_le_pow_right₀ e1 (by norm_num)
  have spe_100 : ((D : ℝ) + 1) ^ 2 * D ≤ (D + 1) ^ 3 := by nlinarith
  have finite_prime_condition_of_max_valuation_diff : (D : ℝ) ≤ (D + 1) ^ 3 := by nlinarith
  have a1 : ((D : ℝ) + 1) ^ 2 * h ≤ (D + 1) ^ 3 * h := mul_le_mul_of_nonneg_right e2 h0
  have a2 : ((D : ℝ) + 1) ^ 2 * D * ht x ≤ (D + 1) ^ 3 * ht x := mul_le_mul_of_nonneg_right spe_100 hx
  have a3 : 0 ≤ ((D : ℝ) + 1) ^ 3 * h := by positivity
  have le_one_sub_inv_mul : 0 ≤ ((D : ℝ) + 1) ^ 3 * ht x := by positivity
  nlinarith

lemma limit_model_algebra_map_1 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) (c : F) (hc : ht c ≤ H) :
    SubmoduleLimitModel F t y g H (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_C]; split_ifs
      · exact hc
      · rw [height_zero_and_one.1]; exact hH
    · rw [coeff_zero, height_zero_and_one.1]; exact hH
  · rw [coeff_one]; split_ifs
    · rw [height_zero_and_one.2]; exact hH
    · rw [height_zero_and_one.1]; exact hH
  · simp

lemma value_add_algebra_map (hV : ded_100) {O : poi_100 F K} {f : K} (hf : f ∈ O.1) (c : F) :
    value_1 O (f + algebraMap F K c) = value_1 O f + c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have h_mem_1318 : algebraMap F K c ∈ O.1 := O.2.1 c
  have := map_add φ ⟨f, hf⟩ ⟨_, h_mem_1318⟩
  rw [hφ, hφ, hφ, hc] at this
  exact this

omit [NumberField F] in
lemma value_eq_zero_of_not_mem_2 {O : poi_100 F K} {f : K} (hf : f ∉ O.1) : value_1 O f = 0 := by
  simp [value_1, hf]


lemma limit_model_derivation_bound (hV : ded_100) (hG : Num_100 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : IntegralProjectiveFamily P t y) (hP : DegreeLe_1 P g) (h_loc_14008 : height_1 P ≤ H) {D : Derivation F K K}
    {a b : K} (ha : SubmoduleLimitModel F t y g H a) (hb : SubmoduleLimitModel F t y g H b) (h_loc_21159 : D a ≠ 0) :
    {O : poi_100 F K | G^[20] g * (1 + H + ht (value_1 O a)) < ht (value_1 O b)}.encard ≤ G^[20] g := by
  classical
  have hH : 0 ≤ H := (coeff_height_le_binary_height P 0 0).1.trans h_loc_14008
  have trace_bound_of_entry_bounds := transcendental_of_derivation_ne_zero_1 h_loc_21159
  have ha0 : a ≠ 0 := fun h => trace_bound_of_entry_bounds (h ▸ isAlgebraic_zero)
  have h_loc_3417 : ∀ O : poi_100 F K, value_1 O 0 = 0 := fun O => by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  have mono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => window_iterate_mono hG g h
  have h_lt_1250 : ∀ i, 0 ≤ ((G^[i] g : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have mul_vec_eq_zero_of_det_ne_zero : ∀ {x : ℕ}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun hx => le_first_iterate_of_le_four hG g hx
  have lift_compatibility_of_intertwining : g ≤ G^[3] g := by simpa using mono (i := 0) (j := 3) (by norm_num)
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · subst analytic_polynomial_condition_of_special_linear
    refine (Set.encard_le_encard (t := ∅) fun O hO => ?_).trans (by simp)
    simp only [Set.mem_ofPred_eq, h_loc_3417, height_zero_and_one.1] at hO
    have := abc_height_nonneg (value_1 O a)
    exact absurd hO (not_lt.mpr (mul_nonneg (h_lt_1250 20) (by linarith)))
  obtain ⟨hfin, hrank⟩ := IntegralProjectiveFamily.exists_finite_generators_affine_image hM
  have hP0 : P ≠ 0 := fun h => by have := hM.natDegree_pos; simp [h] at this
  have h_ne_zero_311 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Ψ, h_loc_9102, h_arg_12766, h_loc_4737⟩ := exists_transcendental_relation hG hM hP h_loc_14008 ha trace_bound_of_entry_bounds
  obtain ⟨i0, mul_vec_mem_kernel⟩ : ∃ i, Ψ.coeff i ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact h_loc_9102 (Polynomial.ext fun n => by simp [h n])
  set number_field_extension_property := G^[3] g with matrix_geometry_eq
  set degree_bound_of_mem_box_1 := G^[6] g with h_le_2747
  set S := (Ψ.coeff i0).roots.toFinset with hS
  set NaturalMatrixEmbedding : Set (poi_100 F K) := {O | value_1 O b = 0 ∨
    degree_bound_of_mem_box_1 * (1 + H + ht (value_1 O t) + ht (value_1 O y)) < ht (value_1 O b)} with h_loc_3752
  set coordinate_coefficient_family : Set (poi_100 F K) := {O | value_1 O a = 0 ∨
    degree_bound_of_mem_box_1 * (1 + H + ht (value_1 O t) + ht (value_1 O y)) < ht (value_1 O a)} with h_mem_1674
  set Ti : Set (poi_100 F K) := {O | t ∉ O.1} with hTi
  set complex_span_of_rational_vectors : Set (poi_100 F K) := {O | P.leadingCoeff.eval (value_1 O t) = 0} with h_loc_6968
  set hypersurface_coefficient_family : F → Set (poi_100 F K) := fun c => {O | value_1 O (a + algebraMap F K (-c)) = 0} with hZc
  have hsub : {O : poi_100 F K | G^[20] g * (1 + H + ht (value_1 O a)) < ht (value_1 O b)} ⊆
      NaturalMatrixEmbedding ∪ coordinate_coefficient_family ∪ Ti ∪ complex_span_of_rational_vectors ∪ ⋃ c ∈ S, hypersurface_coefficient_family c := by
    intro O hO
    simp only [Set.mem_ofPred_eq] at hO
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨h_arg_5852, h_arg_12933⟩, h_loc_9731⟩, h_arg_10831⟩, h_mem_1740⟩ := hn
    simp only [h_loc_3752, h_mem_1674, hTi, h_loc_6968, Set.mem_ofPred_eq, not_or, not_lt, not_not] at h_arg_5852 h_arg_12933 h_loc_9731 h_arg_10831
    have h_mem_1530 := root_mem_of_leading_coeff hV hM h_loc_9731 h_arg_10831
    have h_mem_745 : a ∈ O.1 := by
      by_contra h; exact h_arg_12933.1 (value_eq_zero_of_not_mem_2 h)
    have hψ : (Ψ.coeff i0).eval (value_1 O a) ≠ 0 := by
      intro h0; apply h_mem_1740; rw [Set.mem_iUnion₂]
      refine ⟨value_1 O a, ?_, ?_⟩
      · rw [hS, Multiset.mem_toFinset, mem_roots mul_vec_mem_kernel]; exact h0
      · show value_1 O (a + algebraMap F K (-(value_1 O a))) = 0
        rw [value_add_algebra_map hV h_mem_745]; ring
    have hrel := (residue_chart_pair_evaluation hV h_mem_745 h_loc_9731 Ψ).2
    rw [h_loc_4737, h_loc_3417] at hrel
    have hc0 : Ψ.map (evalRingHom (value_1 O a)) ≠ 0 := fun h => hψ (by
      have := congrArg (fun p => coeff p i0) h; simpa [coeff_map] using this)
    have hcx : (Ψ.map (evalRingHom (value_1 O a))).eval (value_1 O t) = 0 := by
      rw [← eval_eval_eq_eval_map]; exact hrel.symm
    have hcd : (Ψ.map (evalRingHom (value_1 O a))).natDegree ≤ number_field_extension_property := natDegree_map_le.trans h_arg_12766.1.1
    have h_loc_5521 : (0 : ℝ) ≤ number_field_extension_property * (1 + H) := mul_nonneg (h_lt_1250 3) (by linarith)
    have hvt := height_root_le_of_coeff_bound hc0 hcx hcd (fun i => by
      rw [coeff_map]; exact height_eval_le_of_coeff_bound (h_arg_12766.1.2 i) (fun j => h_arg_12766.2 i j) h_loc_5521 _)
    have h_le_7967 : chart_pair_evaluation t y P = 0 := hM.root
    have h_loc_9167 := (residue_chart_pair_evaluation hV h_loc_9731 h_mem_1530 P).2
    rw [h_le_7967, h_loc_3417] at h_loc_9167
    have h_ne_zero_96 : P.map (evalRingHom (value_1 O t)) ≠ 0 := fun h => h_arg_10831 (by
      have := congrArg (fun p => coeff p P.natDegree) h; simpa [coeff_map] using this)
    have h_loc_16847 : (P.map (evalRingHom (value_1 O t))).eval (value_1 O y) = 0 := by
      rw [← eval_eval_eq_eval_map]; exact h_loc_9167.symm
    have hvy := height_root_le_of_coeff_bound h_ne_zero_96 h_loc_16847 (natDegree_map_le.trans hP.1) (fun i => by
      rw [coeff_map]
      exact height_eval_le_of_coeff_bound (hP.2 i) (fun j => (coeff_height_le_binary_height P i j).2.trans h_loc_14008) hH _)
    have hvb := h_arg_5852.2
    set X := 1 + H + ht (value_1 O a) with hX
    have hva := abc_height_nonneg (value_1 O a)
    have h_ne_zero_674 := abc_height_nonneg (value_1 O t)
    have hX1 : 1 ≤ X := by linarith
    set e : ℝ := (number_field_extension_property : ℝ) + 1 with he
    have he1 : 1 ≤ e := by linarith [h_lt_1250 3]
    have ist_101 : 1 + (number_field_extension_property : ℝ) * (1 + H) + ht (value_1 O a) ≤ e * X := by
      have := mul_nonneg (h_lt_1250 3) hva; rw [he, hX]; nlinarith
    have ite_101 : 2 * e ^ 3 * (1 + (number_field_extension_property : ℝ) * (1 + H) + ht (value_1 O a)) ≤ 2 * e ^ 4 * X := by
      calc _ ≤ 2 * e ^ 3 * (e * X) := by gcongr
        _ = _ := by ring
    have ite_102 : 1 ≤ e ^ 4 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) hX1
    have h_loc_1500 : ht (value_1 O t) ≤ 3 * e ^ 5 * X := by
      calc _ ≤ e * (1 + 2 * e ^ 3 * (1 + (number_field_extension_property : ℝ) * (1 + H) + ht (value_1 O a))) := hvt
        _ ≤ e * (3 * e ^ 4 * X) := by gcongr; linarith
        _ = _ := by ring
    set m : ℝ := (g : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    set U := (1 + 3 * e ^ 5) * X with hU
    have derivation_coordinate_eq_sum : 1 + H + ht (value_1 O t) ≤ U := by rw [hU]; nlinarith
    have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ e ^ 5 := by positivity
    have dedekind_valuation : 1 ≤ U := by rw [hU]; nlinarith
    have deriv_eq_sub_base_value : 1 ≤ m ^ 3 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) dedekind_valuation
    have h_le_7491 : ht (value_1 O y) ≤ 3 * m ^ 4 * U := by
      calc _ ≤ m * (1 + 2 * m ^ 3 * (1 + H + ht (value_1 O t))) := hvy
        _ ≤ m * (1 + 2 * m ^ 3 * U) := by gcongr
        _ ≤ m * (3 * m ^ 3 * U) := by gcongr; linarith
        _ = _ := by ring
    have hN : ht (value_1 O b) ≤ (degree_bound_of_mem_box_1 : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) * X := by
      calc _ ≤ (degree_bound_of_mem_box_1 : ℝ) * (1 + H + ht (value_1 O t) + ht (value_1 O y)) := hvb
        _ ≤ (degree_bound_of_mem_box_1 : ℝ) * (X + 3 * e ^ 5 * X + 3 * m ^ 4 * U) := by
          gcongr
          linarith
        _ = _ := by rw [hU]; ring
    have nat : degree_bound_of_mem_box_1 * (1 + 3 * (number_field_extension_property + 1) ^ 5 + 3 * (g + 1) ^ 4 * (1 + 3 * (number_field_extension_property + 1) ^ 5)) ≤ G^[20] g := by
      have le_one_sub_inv_mul := (iterate_succ_bounds_arithmetic hG (le_refl number_field_extension_property) (mul_vec_eq_zero_of_det_ne_zero (x := 1) (by norm_num))).1
      have iterate_two_pow_le_ack := (iterate_succ_bounds_arithmetic hG le_one_sub_inv_mul ((mul_vec_eq_zero_of_det_ne_zero (x := 5) (by norm_num)).trans (mono (by norm_num)))).2.2
      have iterate_ack_le_higher_ack := (iterate_succ_bounds_arithmetic hG ((mul_vec_eq_zero_of_det_ne_zero (x := 3) (by norm_num)).trans (mono (by norm_num))) iterate_two_pow_le_ack).2.1
      have a7 := (iterate_succ_bounds_arithmetic hG ((mul_vec_eq_zero_of_det_ne_zero (x := 1) (by norm_num)).trans (mono (by norm_num))) iterate_ack_le_higher_ack).1
      have par_102 := (iterate_succ_bounds_arithmetic hG lift_compatibility_of_intertwining (mul_vec_eq_zero_of_det_ne_zero (x := 1) (by norm_num))).1
      have auxiliary_height_bound := (iterate_succ_bounds_arithmetic hG par_102 ((mul_vec_eq_zero_of_det_ne_zero (x := 4) (by norm_num)).trans (mono (by norm_num)))).2.2
      have polynomial_matrix_data_1 := (iterate_succ_bounds_arithmetic hG ((mul_vec_eq_zero_of_det_ne_zero (x := 3) (by norm_num)).trans (mono (by norm_num))) auxiliary_height_bound).2.1
      have hlo_149 := (iterate_succ_bounds_arithmetic hG (polynomial_matrix_data_1.trans (mono (by norm_num))) a7).2.1
      have polynomial_elimination_of_local_criteria := (iterate_succ_bounds_arithmetic hG (a7.trans (mono (by norm_num))) hlo_149).1
      have h_loc_17742 := (iterate_succ_bounds_arithmetic hG (mono (i := 6) (j := 9) (by norm_num)) polynomial_elimination_of_local_criteria).2.1
      exact h_loc_17742.trans (mono (by norm_num))
    have h_loc_12978 : ((degree_bound_of_mem_box_1 : ℕ) : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) ≤ G^[20] g := by
      have := (Nat.cast_le (α := ℝ)).mpr nat
      rw [he, hm]; push_cast at this ⊢; exact this
    have : ht (value_1 O b) ≤ (G^[20] g : ℝ) * X :=
      hN.trans (mul_le_mul_of_nonneg_right h_loc_12978 (by linarith))
    linarith
  have h_le_7478 : g ≤ G g := ((polynomial_presentation_property G hG).1 g).le
  have h_loc_11205 : ∀ c ∈ S, (hypersurface_coefficient_family c).encard ≤ G^[7] g := by
    intro c _
    set H1 := H + ht (-c) with hle_101
    have hc1 : 0 ≤ ht (-c) := abc_height_nonneg _
    have h_le_7260 : 0 ≤ H1 := by linarith
    have hrep := submodule_limit_model_add hG h_le_7260 (submodule_limit_model_mono_1 ha le_rfl (by linarith))
      (limit_model_algebra_map_1 (t := t) (y := y) (g := g) h_le_7260 (-c) (by linarith))
    have eva_108 : a + algebraMap F K (-c) ≠ 0 := by
      intro h; apply trace_bound_of_entry_bounds
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      rw [h]; exact isAlgebraic_algebraMap c
    have continuous_matrix_eq : (1 : ℝ) ≤ G g := by
      exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt ((polynomial_presentation_property G hG).1 g))
    have h_le_7294 : height_1 P ≤ G g * (1 + H1) := by nlinarith
    have := point_value_bound hV hG hM ⟨hP.1.trans h_le_7478, fun i => (hP.2 i).trans h_le_7478⟩ h_le_7294
      hrep eva_108
    rw [show G^[7] g = G^[6] (G g) from Function.iterate_succ_apply G 6 g]
    exact (Set.encard_le_encard fun O hO => Or.inl hO).trans this
  have hn : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have h_diff_61 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have h_le_4185 : NaturalMatrixEmbedding.encard ≤ degree_bound_of_mem_box_1 := point_value_bound hV hG hM hP h_loc_14008 hb analytic_polynomial_condition_of_special_linear
  have h_le_4885 : coordinate_coefficient_family.encard ≤ degree_bound_of_mem_box_1 := point_value_bound hV hG hM hP h_loc_14008 ha ha0
  have h_loc_9522 : Ti.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := poles_card_le_twice_finrank hV hM.transcendental hfin
  have h_le_7872 : complex_span_of_rational_vectors.encard ≤ (P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) :=
    card_vanishing_places_le hV hM.transcendental hfin h_ne_zero_311
  have h_le_3232 : (⋃ c ∈ S, hypersurface_coefficient_family c).encard ≤ (S.card * G^[7] g : ℕ) := by
    refine (Finset.set_encard_biUnion_le S hypersurface_coefficient_family).trans ?_
    refine (Finset.sum_le_card_nsmul S _ _ h_loc_11205).trans ?_
    simp [nsmul_eq_mul]
  have h_le_2444 : S.card ≤ number_field_extension_property :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h_arg_12766.1.2 i0))
  have u1 := Set.encard_union_le NaturalMatrixEmbedding coordinate_coefficient_family
  have mem_subfield_of_algebraic_sequence := Set.encard_union_le (NaturalMatrixEmbedding ∪ coordinate_coefficient_family) Ti
  have triple_sub_one_mul_eq_zero := Set.encard_union_le (NaturalMatrixEmbedding ∪ coordinate_coefficient_family ∪ Ti) complex_span_of_rational_vectors
  have u4 := Set.encard_union_le (NaturalMatrixEmbedding ∪ coordinate_coefficient_family ∪ Ti ∪ complex_span_of_rational_vectors) (⋃ c ∈ S, hypersurface_coefficient_family c)
  have total : (NaturalMatrixEmbedding ∪ coordinate_coefficient_family ∪ Ti ∪ complex_span_of_rational_vectors ∪ ⋃ c ∈ S, hypersurface_coefficient_family c).encard ≤ ((degree_bound_of_mem_box_1 + degree_bound_of_mem_box_1 + 2 * finrank F⟮t⟯ K +
      P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) + S.card * G^[7] g : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add]
    exact u4.trans (add_le_add (triple_sub_one_mul_eq_zero.trans (add_le_add (mem_subfield_of_algebraic_sequence.trans (add_le_add
      (u1.trans (add_le_add h_le_4185 h_le_4885)) h_loc_9522)) h_le_7872)) h_le_3232)
  have t1 := (iterate_succ_bounds_arithmetic hG (le_refl degree_bound_of_mem_box_1) (le_refl degree_bound_of_mem_box_1)).1
  have t2 := (iterate_succ_bounds_arithmetic hG (mul_vec_eq_zero_of_det_ne_zero (x := 2) (by norm_num)) (hn.trans lift_compatibility_of_intertwining)).2.1
  have matrix_submodule_bound_combined := (iterate_succ_bounds_arithmetic hG ((h_diff_61.trans lift_compatibility_of_intertwining).trans (mono (by norm_num))) t2).2.1
  have integral_base_of_positive_level := (iterate_succ_bounds_arithmetic hG (h_le_2444.trans (mono (i := 3) (j := 7) (by norm_num)))
    (le_refl (G^[7] g))).2.1
  have valuation_of_lie_reduction_1 := (iterate_succ_bounds_arithmetic hG t1 (t2.trans (mono (by norm_num)))).1
  have polynomial_criterion_of_valuation_reduction := (iterate_succ_bounds_arithmetic hG valuation_of_lie_reduction_1 (matrix_submodule_bound_combined.trans (mono (by norm_num)))).1
  have prime_condition_of_torsion_uniformization := (iterate_succ_bounds_arithmetic hG polynomial_criterion_of_valuation_reduction (integral_base_of_positive_level.trans (mono (by norm_num)))).1
  exact (Set.encard_le_encard hsub).trans (total.trans (by exact_mod_cast prime_condition_of_torsion_uniformization.trans (mono (by norm_num))))

end Corollaries_1.Curves_1.RelativeNumberFields
