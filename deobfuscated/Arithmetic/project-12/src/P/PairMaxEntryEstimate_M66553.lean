import P.FiniteStatisticScaleInvariant_M08384
import P.FinitePrefixPermutation_M81749
import P.EvalNeZeroIffEventually_M61561

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem div_sq_div_ratio (X m N : Γ) (hm : m ≠ 0) (hN : N ≠ 0) : X / N ^ 2 / (m / N) = X / (m * N) := by
  have hmN : m / N ≠ 0 := div_ne_zero hm hN
  apply mul_right_cancel₀ (mul_ne_zero hm hN)
  rw [div_mul_cancel₀ X (mul_ne_zero hm hN)]
  rw [show m * N = m / N * N ^ 2 by rw [pow_two, ← mul_assoc, div_mul_cancel₀ m hN]]
  rw [← mul_assoc, div_mul_cancel₀ _ hmN, div_mul_cancel₀ X (pow_ne_zero 2 hN)]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem pair_max_entry_estimate [CharZero F] {b : Fin 4 → F} (s : ExtValProp.Com_101 D b) (side : Bool)
    (hR : ExtValProp.measure_regular_on D v δ (ExtValProp.max_101 side b)) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_le_2117 : v (b j) = max (v (b 2)) (v (b 3))) :
    coefficient_valuation_2 D v b = ExtValProp.derivation_embedding_entry D v b * (max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3))) := by
  have wed_100 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 0)) (le_max_left _ _))
  have par_101 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 2)) (le_max_left _ _))
  have hN := coordinate_max_eq_nested_max v b
  have lie_103 : n746359 v b ≠ 0 := by rw [hN]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hm1) (le_max_left _ _))
  have stable_subspace_of_commuting_span : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 := by
    rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h] <;> assumption
  rw [ExtValProp.derivation_embedding_entry, normalized_pair_value_eq, scaled_from_cols_weight_le, div_sq_div_ratio _ _ _ stable_subspace_of_commuting_span lie_103, hN, min_mul_max, div_mul_cancel₀ _ (mul_ne_zero hm1 par_101)]

theorem scaled_entry_comparison [CharZero F] {b : Fin 4 → F} (s : ExtValProp.Com_101 D b) (side : Bool)
    (hR : ExtValProp.measure_regular_on D v δ (ExtValProp.max_101 side b)) {com_109 : K} {L : Γ} (hL : ExtValProp.derivation_embedding_entry D v b = L)
    (hk : v (algebraMap K F com_109) = L) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_le_2117 : v (b j) = max (v (b 2)) (v (b 3))) :
    v (derivation_pair_entry D b com_109 i j) = 1 := by
  have wed_100 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := pair_max_entry_estimate D v δ s side hR hi hj hmi h_le_2117
  have htop := (maximal_pair_valuation_bound D v δ s side hR).1 i j hi hj hmi h_le_2117
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 0)) (le_max_left _ _))
  have par_101 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 2)) (le_max_left _ _))
  have h_loc_1940 : coefficient_valuation_2 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.mat_109 0 1 (by decide)))) (valuation_minor_le_1 D v b 0 1))
  have h_ne_zero_1224 : ExtValProp.derivation_embedding_entry D v b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hE; exact h_loc_1940 hE
  rw [derivation_pair_entry, map_div₀, map_mul, map_mul, wronskian_value_symm D v b j i, htop, hE, hmi, h_le_2117, hk, ← hL,
    mul_comm (ExtValProp.derivation_embedding_entry D v b)]
  exact div_self (mul_ne_zero (mul_ne_zero hm1 par_101) h_ne_zero_1224)


theorem scaled_pair_estimate [CharZero F] {b : Fin 4 → F} (s : ExtValProp.Com_101 D b) (side : Bool)
    (hR : ExtValProp.measure_regular_on D v δ (ExtValProp.max_101 side b)) {com_109 : K} {L : Γ} (hL : ExtValProp.derivation_embedding_entry D v b = L)
    (hk : v (algebraMap K F com_109) = L) {i j i' j' : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hi' : i' = 0 ∨ i' = 1) (hj' : j' = 2 ∨ j' = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_le_2117 : v (b j) = max (v (b 2)) (v (b 3)))
    (h_exists_85 : v (b i') = max (v (b 0)) (v (b 1))) (h_loc_9377 : v (b j') = max (v (b 2)) (v (b 3))) :
    v (derivation_pair_entry D b com_109 i j - derivation_pair_entry D b com_109 i' j') < 1 := by
  have wed_100 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := pair_max_entry_estimate D v δ s side hR hi hj hmi h_le_2117
  rw [hL] at hE
  obtain ⟨-, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := maximal_pair_valuation_bound D v δ s side hR
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 0)) (le_max_left _ _))
  have par_101 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 2)) (le_max_left _ _))
  have h_loc_1940 : coefficient_valuation_2 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.mat_109 0 1 (by decide)))) (valuation_minor_le_1 D v b 0 1))
  have h_lt_325 : L ≠ 0 := by intro h0; rw [h0, zero_mul] at hE; exact h_loc_1940 hE
  have matrix_comparison_of_local_data : algebraMap K F com_109 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hk; exact h_lt_325 hk.symm
  have e : derivation_pair_entry D b com_109 i j - derivation_pair_entry D b com_109 i' j' =
      exi_101 D b i' i / (b i * b i' * algebraMap K F com_109) - exi_101 D b j' j / (b j * b j' * algebraMap K F com_109) := by
    have h1 := s.ne i
    have h2 := s.ne j
    have h3 := s.ne i'
    have h4 := s.ne j'
    simp only [derivation_pair_entry, exi_101]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
  · by_cases hii : i' = i
    · rw [hii]; simp [exi_101]
    have hp : v (exi_101 D b i' i) = v (exi_101 D b 0 1) := by
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact wronskian_value_symm D v b 1 0
      · rfl
      · exact absurd rfl hii
    rw [map_div₀, map_mul, map_mul, hp, hmi, h_exists_85, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm1 hm1) h_lt_325))).2
    apply lt_of_mul_lt_mul_left_4 (a := max (v (b 2)) (v (b 3)))
    calc max (v (b 2)) (v (b 3)) * v (exi_101 D b 0 1) < max (v (b 0)) (v (b 1)) * coefficient_valuation_2 D v b := map_zeta_ratio_inv_action
      _ = max (v (b 2)) (v (b 3)) * (max (v (b 0)) (v (b 1)) * max (v (b 0)) (v (b 1)) * L) := by
        rw [hE]; ac_rfl
  · by_cases h_loc_15441 : j' = j
    · rw [h_loc_15441]; simp [exi_101]
    have hp : v (exi_101 D b j' j) = v (exi_101 D b 2 3) := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl h_loc_15441
      · exact wronskian_value_symm D v b 3 2
      · rfl
      · exact absurd rfl h_loc_15441
    rw [map_div₀, map_mul, map_mul, hp, h_le_2117, h_loc_9377, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero par_101 par_101) h_lt_325))).2
    apply lt_of_mul_lt_mul_left_4 (a := max (v (b 0)) (v (b 1)))
    calc max (v (b 0)) (v (b 1)) * v (exi_101 D b 2 3) < max (v (b 2)) (v (b 3)) * coefficient_valuation_2 D v b := determinant_product_equations_of_fintype
      _ = max (v (b 0)) (v (b 1)) * (max (v (b 2)) (v (b 3)) * max (v (b 2)) (v (b 3)) * L) := by
        rw [hE]; ac_rfl

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem directional_valuation_constant (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  have n1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have power_growth_estimate_of_le_pow : S.wei_121 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  apply le_antisymm
  · rw [weight_le_of_valuation_le n1 power_growth_estimate_of_le_pow]; exact Or.inr ⟨S.size d _, by rw [S.sum_compl_eq_zero_1, S.const d c]⟩
  · rw [weight_le_of_valuation_le power_growth_estimate_of_le_pow n1]; exact Or.inr ⟨(S.size d _).symm, by rw [S.sum_compl_eq_zero_1, S.const d c]⟩

theorem valuation_le_of_maximal_entry (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) {i : Fin 4} (k : Fin 4)
    (h : S.w d (b i) = max (S.w d (b k)) (S.w d (b i)) ∨ S.w d (b i) = max (S.w d (b i)) (S.w d (b k))) :
    S.wei_121 (b k) ≤ S.wei_121 (b i) := by
  apply optional_place_transition_le S d
  rcases h with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end

theorem norm_field_property : h_arg_14255.finite_orbit_condition := by
  intro K F _ _ _ _ _ _ D S b X L com_109 s hN _ hF hSt hk
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, -, hF0, h_diff_80⟩ := hF
  obtain ⟨h_lt_325, h_loc_13903, -⟩ := hSt
  have entry_bound_and_exists_pullback : ∀ d, S.w d (algebraMap K F com_109) = L := fun d => by rw [directional_valuation_constant, hk]
  obtain ⟨⟨s0, hlo_118, -⟩, -⟩ := hF0
  have h_loc_13445 : ∀ d, ∃ sd, ExtValProp.measure_regular_on D (S.w d) (S.δ d) (ExtValProp.max_101 sd b) := fun d => by
    obtain ⟨⟨sd, h_loc_13445, -⟩, -⟩ := h_diff_80 d
    exact ⟨sd, h_loc_13445⟩
  have ex : ∀ w : Valuation F Γ, ∃ i j, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
      w (b i) = max (w (b 0)) (w (b 1)) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
    intro w
    obtain ⟨i, hi, hmi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ w (b i) = max (w (b 0)) (w (b 1)) := by
      rcases max_choice (w (b 0)) (w (b 1)) with h | h
      · exact ⟨0, Or.inl rfl, h.symm⟩
      · exact ⟨1, Or.inr rfl, h.symm⟩
    obtain ⟨j, hj, h_le_2117⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · exact ⟨2, Or.inl rfl, h.symm⟩
      · exact ⟨3, Or.inr rfl, h.symm⟩
    exact ⟨i, j, hi, hj, hmi, h_le_2117⟩
  have up : ∀ d i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → S.w d (b i) = max (S.w d (b 0)) (S.w d (b 1)) →
      S.w d (b j) = max (S.w d (b 2)) (S.w d (b 3)) →
      S.wei_121 (b i) = max (S.wei_121 (b 0)) (S.wei_121 (b 1)) ∧ S.wei_121 (b j) = max (S.wei_121 (b 2)) (S.wei_121 (b 3)) := by
    intro d i j hi hj hmi h_le_2117
    constructor
    · have a0 : S.wei_121 (b 0) ≤ S.wei_121 (b i) := optional_place_transition_le S d (by rw [hmi]; exact le_max_left _ _)
      have a1 : S.wei_121 (b 1) ≤ S.wei_121 (b i) := optional_place_transition_le S d (by rw [hmi]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a0 a1)
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have a2 : S.wei_121 (b 2) ≤ S.wei_121 (b j) := optional_place_transition_le S d (by rw [h_le_2117]; exact le_max_left _ _)
      have a3 : S.wei_121 (b 3) ≤ S.wei_121 (b j) := optional_place_transition_le S d (by rw [h_le_2117]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a2 a3)
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  obtain ⟨i0, eventually_eq_of_equal_invariants, mul_vec_mem_kernel, hj0, h_ne_zero_183, h_arg_1821⟩ := ex S.wei_121
  have symmetric_shear_conjugation : S.wei_121 (derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants) = 1 := scaled_entry_comparison D S.wei_121 S.δ0 s s0 hlo_118 h_lt_325 hk mul_vec_mem_kernel hj0 h_ne_zero_183 h_arg_1821
  have g_of_lefschetz_and_symmetric_operators : ∀ d, S.w d (derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants) ≤ 1 := by
    intro d
    obtain ⟨i, j, hi, hj, hmi, h_le_2117⟩ := ex (S.w d)
    obtain ⟨sd, hR⟩ := h_loc_13445 d
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := up d i j hi hj hmi h_le_2117
    have h1 : S.w d (derivation_pair_entry D b com_109 i j) = 1 := scaled_entry_comparison D (S.w d) (S.δ d) s sd hR (h_loc_13903 d) (entry_bound_and_exists_pullback d) hi hj hmi h_le_2117
    have h2 : S.w d (derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants - derivation_pair_entry D b com_109 i j) < 1 :=
      direction_weight_lt_one_1 S d (scaled_pair_estimate D S.wei_121 S.δ0 s s0 hlo_118 h_lt_325 hk mul_vec_mem_kernel hj0 hi hj h_ne_zero_183 h_arg_1821 u1 mem_subfield_of_algebraic_sequence)
    calc S.w d (derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants) = S.w d ((derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants - derivation_pair_entry D b com_109 i j) + derivation_pair_entry D b com_109 i j) := by
          rw [sub_add_cancel]
      _ ≤ max (S.w d (derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants - derivation_pair_entry D b com_109 i j)) (S.w d (derivation_pair_entry D b com_109 i j)) := (S.w d).map_add _ _
      _ ≤ 1 := max_le h2.le h1.le
  obtain ⟨c, hc⟩ := S.regular _ g_of_lefschetz_and_symmetric_operators
  have hc1 : S.wei_121 (algebraMap K F c) = 1 := by
    have e2 : algebraMap K F c = derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants - (derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants - algebraMap K F c) := by ring
    rw [e2, Valuation.map_sub_eq_of_lt_left S.wei_121 (by rw [symmetric_shear_conjugation]; exact hc), symmetric_shear_conjugation]
  have uniform_point_valuation_bound : ‖c‖ = 1 := by
    have a := (hN c 1).1 (by rw [hc1, map_one, map_one])
    have b' := (hN 1 c).1 (by rw [hc1, map_one, map_one])
    simp at a b'
    exact le_antisymm a b'
  have span_products_eq_prod_span : local_tuple_condition D b com_109 c S.wei_121 := by
    intro i j hi hj hmi h_le_2117
    have h2 := scaled_pair_estimate D S.wei_121 S.δ0 s s0 hlo_118 h_lt_325 hk hi hj mul_vec_mem_kernel hj0 hmi h_le_2117 h_ne_zero_183 h_arg_1821
    calc S.wei_121 (derivation_pair_entry D b com_109 i j - algebraMap K F c)
        = S.wei_121 ((derivation_pair_entry D b com_109 i j - derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants) + (derivation_pair_entry D b com_109 i0 eventually_eq_of_equal_invariants - algebraMap K F c)) := by ring_nf
      _ ≤ max _ _ := S.wei_121.map_add _ _
      _ < 1 := max_lt h2 hc
  refine ⟨c, uniform_point_valuation_bound, span_products_eq_prod_span, fun d i j hi hj hmi h_le_2117 => ?_⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := up d i j hi hj hmi h_le_2117
  exact direction_weight_lt_one_1 S d (span_products_eq_prod_span i j hi hj u1 mem_subfield_of_algebraic_sequence)

end w_arith.ValueGroupArithmetic
