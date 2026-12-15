import P.EventuallyTransferToAlgClosedFields_M78077

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

theorem lt_of_scaled_seventh_powers {a b c : Γ} (h : (c * a ^ 7) ^ 7 < (c * b ^ 7) ^ 7) : a < b := by
  by_contra hn
  exact absurd h (not_lt.2 (by have := not_lt.1 hn; gcongr))

theorem polynomial_valuation_condition_holds_9 : polynomial_valuation_condition_15 := by
  rintro ⟨⟨⟨hF, -⟩, hS, hC, hN, hA, -⟩, -, -, -, -, hL, hme_109, product_index_transfer, h_loc_6260, hE⟩ K F _ _ _ _ _ D u s f B hB C
  have power_growth_estimate_of_le_pow : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have s0 : ∀ x, (C.S x).wei_121 2 < 1 := fun x => by simpa using (C.S x).small
  have s2 : ∀ x d, (C.S x).w d 2 < 1 := fun x d => by
    simpa using DirectionalValuationData.dir_102 (C.S x) d (g := 2) (h := 1) (by simpa using s0 x)
  have bs : ∀ x, ∃ t, FinitelyIndexedField (C.S x) t := fun x => have ⟨t, h, _⟩ := C.empty_set_condition x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hF K F D u s _ _ t (s0 x) (C.S x).mul_vec_projection h.1
  choose q0 hq using hq
  have sub : ∀ δ q, valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  obtain ⟨d0⟩ := C.differentiable_on_fderiv_apply s hB C.root
  have ist_100 : ∀ x d, sum_109 ((C.S x).w d 2) = 0 := fun x d => by simpa [map_ofNat] using (C.S x).const d 2
  obtain ⟨Z, ScaledDerivationConditions, h_le_585, int_109⟩ := C.max (fun e => (C.S e.1).w e.2 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨by simpa using power_growth_estimate_of_le_pow, by simp only [(C.S x).size]⟩, fun _ => ist_100 x⟩)
    (fun e e' he n => C.valuation_sub_lt_one_of_edge he (sub _ _ (mem_generated_set_of_mem_list (by norm_num) (by simp [exists_finite_bihomogeneous_relations]))) n)
    (fun e => .inr (ist_100 _ _).ge) (e0 := ⟨_, d0⟩) (by simpa using power_growth_estimate_of_le_pow) trivial
  have tendsto_inv_pow_at_top_zero := fun x d => (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1
  have rc := fun x => hC K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
  obtain ⟨X, first_variable_not_mem_ideal, h_loc_13500, hX⟩ := C.max (fun e => arithmetic_compatibility_of_three_comparisons D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) u) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨tendsto_inv_pow_at_top_zero x d', (rc x d').trans (rc x d).symm⟩, fun h d' => by
      obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := hL K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
      exact le_antisymm (eq_zero_of_finsum_nonpos g1 (fun i => (h i).trans (g2 i)) lift_compatibility_of_intertwining d' ▸ g2 d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨a, -, l, -, h⟩ := C.edge e e' he
      obtain ⟨g, hg, g1, g2⟩ := (hE K F D u s _ _ _ (C.q e.1 e.2)).1 fun g hg => (h g (sub _ _ hg)).2.2
      rw [← a, g1, g2]; exact C.valuation_sub_lt_one_of_edge he (sub _ _ hg) (g1 ▸ n))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      rintro (⟨R, h1, h2⟩ | ⟨v, complex_coordinate_components, integral_field_realization_norm_of_coords, h1, h2, h3⟩)
      · exact (hme_109 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).1
          ⟨R, h1, fun g hg => ⟨(h2 g hg).1, (h2 g hg).2.1, (h2 g hg).2.2.2⟩⟩
      · simpa using product_index_transfer K F D u s _ _ v 0 1 7 complex_coordinate_components (by norm_num) (by norm_num) (by simpa using h1)
          (fun g => (h2 g).1) (f v complex_coordinate_components integral_field_realization_norm_of_coords) fun g hg => h3 g (sub _ _ hg))
    (e0 := ⟨_, d0⟩) (tendsto_inv_pow_at_top_zero _ _) trivial
  have auxiliary_polynomial_substitution_1 := fun x => hS K F D u s _ _ _ (s0 x) (C.S x).mul_vec_projection (hq x)
  have h_loc_24386 : ∀ x, arithmetic_compatibility_of_three_comparisons D (C.S x).wei_121 (C.S x).δ0 u = X := fun x => by
    obtain ⟨d⟩ := C.differentiable_on_fderiv_apply s hB x
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).wei_121 _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    exact eq_of_coordinates_eq (auxiliary_polynomial_substitution_1 x).1 first_variable_not_mem_ideal ((rc x d).symm.trans (congrArg eta_100 (hX ⟨x, d⟩))) (by rw [g1, (C.S x).sum_compl_eq_zero_1, h_loc_13500])
  have h_diff : ∀ x, (C.S x).wei_121 2 = Z := fun x => by
    obtain ⟨d⟩ := C.differentiable_on_fderiv_apply s hB x
    exact eq_of_coordinates_eq (by simpa using power_growth_estimate_of_le_pow) ScaledDerivationConditions (((C.S x).size d 2).symm.trans (congrArg eta_100 (int_109 ⟨x, d⟩)))
      (by rw [(C.S x).sum_compl_eq_zero_1, h_le_585])
  set τ := Z ^ 49 * X with hτ
  have h_lt_532 : τ ≠ 0 := mul_ne_zero (pow_ne_zero _ ScaledDerivationConditions) first_variable_not_mem_ideal
  have h_loc_18393 : sum_109 τ = 0 := by rw [mul_103 (pow_ne_zero _ ScaledDerivationConditions) first_variable_not_mem_ideal, sum_compl_coordinates_pow ScaledDerivationConditions, h_le_585, h_loc_13500]; simp
  have h_lt_1032 : eta_100 τ < eta_100 X := by
    have := s0 C.root
    rw [h_diff, lt_iff_lex_of_ne_zero ScaledDerivationConditions one_ne_zero, h_le_585, order_one_of_is_big_o, multiplier_one] at this
    rw [val_131 (pow_ne_zero _ ScaledDerivationConditions) first_variable_not_mem_ideal, matrix_bounds_of_pow ScaledDerivationConditions]
    rcases this with h | h
    · push_cast; linarith
    · exact absurd h.2 (lt_irrefl _)
  let val := fun k (e : Σ x, (C.S x).Dir) => integral_field_realization_norm_of_coords D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) (C.q e.1 e.2) u k
  have form : ∀ k x d, ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧
      valuation_constraint D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ σ) E ∧ val k ⟨x, d⟩ = exists_fixed_tripotent_of_idempotent ((C.S x).w d) (u ∘ σ) E := by
    intro k x d
    obtain ⟨σ, E, h⟩ := (hN K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1 k
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
      valuation_constraint D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), h⟩
    exact ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, dif_pos h'⟩
  have vle : ∀ k e, val k e ≤ X := fun k ⟨x, d⟩ => by
    obtain ⟨σ, E, -, h, e⟩ := form k x d
    rw [e, ← hX ⟨x, d⟩, ← (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2.1 σ]
    exact ((hN K F D _ (s.exists_perm_iff_constant_on_classes σ) _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2 E h).1
  have v2 : ∀ k e e', C.Edge e e' → val k e ≠ 0 →
      val k e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ eta_100 (val k e') = eta_100 (val k e) - l * sum_109 (val k e) := fun k e e' he n => by
    obtain ⟨a, a', l, -, h⟩ := C.edge e e' he
    rcases (hE K F D u s _ _ _ _).2.2 (fun g hg => (h g hg).2.2) k with z | ⟨g, hg, g1, g2⟩
    · exact absurd z.1 n
    · simp only [val] at n ⊢
      rw [← a, ← a', g1, g2]; exact C.valuation_sub_lt_one_of_edge he hg (g1 ▸ n)
  have v3 : ∀ k e, (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (val k e) := fun k e => (C.kinds e.1 e.2).imp_right <| by
    rintro (h | h)
    · exact (hme_109 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).2 h k
    · rcases eq_or_ne (val k e) 0 with z | n
      · rw [z]; simp [sum_109]
      · exact (h_loc_6260 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f e.2 k h n).1
  have exi_138 : ∀ k e, val k e ≠ 0 → eta_100 τ < eta_100 (val k e) → ∃ Y, Y ≠ 0 ∧ sum_109 Y = 0 ∧ ∀ e, val k e = Y := by
    intro k e n c
    refine C.max (val k) (eta_100 τ < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n c => ?_) (v2 k) (v3 k) n c
    obtain ⟨h_loc_2974, inverse_matrix_relations, com_109, h0⟩ := (hN K F D u s _ _ _ (s0 x) (C.S x).mul_vec_projection (hq x)).1 k
    set a := (∏ i, u i) ^ 2 / u k
    have integral_projection_criterion : ∀ d, ∃ E, val k ⟨x, d⟩ = (C.S x).w d ((a * E ^ 7) ^ 7) ∧
        ((C.S x).wei_121 a * (C.S x).wei_121 (inverse_matrix_relations - E) ^ 7) ^ 7 ≤ τ := fun d => by
      obtain ⟨σ, E, shifted_commutator_sandwich_eq_zero, h, e⟩ := form k x d
      have := hA K F D _ (s.exists_perm_iff_constant_on_classes h_loc_2974) _ _ _ (bs x) (hq x) (C.frob x) d (h_loc_2974⁻¹ * σ) inverse_matrix_relations E (by simp [shifted_commutator_sandwich_eq_zero, ← com_109]) h0
        (by convert h using 1; ext; simp)
      rw [valuation_permuted_product, com_109, (auxiliary_polynomial_substitution_1 x).2.1, h_diff, h_loc_24386] at this
      exact ⟨E, by rw [e, valuation_permuted_product, shifted_commutator_sandwich_eq_zero]; simp [a], this⟩
    obtain ⟨E, e, le⟩ := integral_projection_criterion d
    have lt : τ < ((C.S x).wei_121 a * (C.S x).wei_121 E ^ 7) ^ 7 := by
      rw [e] at n c
      rw [← map_pow, ← map_mul, ← map_pow, lt_iff_lex_of_ne_zero h_lt_532 (by simpa using n)]
      exact .inl ((C.S x).size d _ ▸ c)
    rw [← (C.S x).wei_121.map_eq_of_sub_lt (lt_of_scaled_seventh_powers (le.trans_lt lt))] at lt
    have all : ∀ d', val k ⟨x, d'⟩ = (C.S x).w d' ((a * inverse_matrix_relations ^ 7) ^ 7) := fun d' => by
      obtain ⟨E', e', le'⟩ := integral_projection_criterion d'
      have := DirectionalValuationData.dir_102 (C.S x) d' (lt_of_scaled_seventh_powers (le'.trans_lt lt))
      rw [Valuation.map_sub_swap] at this
      rw [e']; simp only [map_pow, map_mul, ((C.S x).w d').map_eq_of_sub_lt this]
    simp only [all] at n ⊢
    exact ⟨fun d' => ⟨by simpa using n, by simp only [(C.S x).size]⟩,
      fun h => eq_zero_of_finsum_nonpos ((C.S x).fin _) h ((C.S x).sum _).le⟩
  have low : ∀ k, (∀ e, val k e ≠ 0 → eta_100 (val k e) ≤ eta_100 τ) → ∀ e, val k e ≤ τ := fun k h e => by
    rcases eq_or_ne (val k e) 0 with z | n
    · rw [z]; exact zero_le'
    rw [weight_le_of_valuation_le n h_lt_532, h_loc_18393]
    refine (h e n).lt_or_eq.imp_right fun c => ⟨c, (v3 k e).elim (fun ⟨e', he⟩ => ?_) id⟩
    obtain ⟨n', l, hl, el⟩ := v2 k e e' he n
    have := h e' n'
    have : (0 : ℝ) ≤ sum_109 (val k e) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨{k | ∀ e, val k e = X}, ⟨X, h_loc_24386⟩, fun x => ⟨fun d => (congrArg sum_109 (hX ⟨x, d⟩)).trans h_loc_13500, fun k d =>
    ⟨fun h => (h ⟨x, d⟩).trans (h_loc_24386 x).symm, fun h => ?_⟩⟩⟩, ?_⟩
  · rw [h_loc_24386]
    by_cases c : ∀ e, val k e ≠ 0 → eta_100 (val k e) ≤ eta_100 τ
    · exact ⟨τ, h_loc_18393, low k c ⟨x, d⟩, (lt_iff_lex_of_ne_zero h_lt_532 first_variable_not_mem_ideal).2 (.inl h_lt_1032)⟩
    · push_neg at c
      obtain ⟨e, n, c⟩ := c
      obtain ⟨Y, -, h_loc_11384, hY⟩ := exi_138 k e n c
      exact ⟨Y, h_loc_11384, (hY ⟨x, d⟩).le, lt_of_le_of_ne (hY e ▸ vle k e) fun z => h fun e => (hY e).trans z⟩
  · by_cases c : ∀ k e, val k e ≠ 0 → eta_100 (val k e) ≤ eta_100 τ
    · refine .inr fun x d k => ?_
      rw [show (C.S x).w d 2 = Z from int_109 ⟨x, d⟩, show arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u = X from hX ⟨x, d⟩]
      exact low k (c k) ⟨x, d⟩
    · push_neg at c
      obtain ⟨k, e, n, c⟩ := c
      obtain ⟨Y, pol_105, h_loc_11384, hY⟩ := exi_138 k e n c
      exact .inl fun x d h => (h_loc_6260 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f d k h
        (fun z => pol_105 ((hY ⟨x, d⟩).symm.trans z))).2 ((congrArg sum_109 (hY ⟨x, d⟩)).trans h_loc_11384)

end w_arith.LevelSeven_1
