import P.ValuationQuadruplePerm_M14349
import P.ValuedDerivationCondition_M73788

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem derivative_order_lower_bound_1 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : sum_109 (v (u n)) = sum_109 (n746359 v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧ -1 ≤ sum_109 (v (D g)) - sum_109 (v g))
    (f : ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = 0 ∨ 7 ≤ valuation_pow_degree_le_of_total_degree_le v u i) (n0 : bounded_aeval_of_common_denominator D u i j n ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le v u i + valuation_pow_degree_le_of_total_degree_le v u j - 7 ≤ sum_109 (v (bounded_aeval_of_common_denominator D u i j n)) := by
  have zero_dependent_over_transport : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := fun z => n0 (by simp [bounded_aeval_of_common_denominator, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => zero_dependent_over_transport (by simp [exists_integral_adjoint_separator, z])
  have tendsto_inv_pow_at_top_zero := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → sum_109 (v (a * b)) = sum_109 (v a) + sum_109 (v b) := fun a b ha hb => by
    rw [map_mul, mul_103 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → sum_109 (v (a ^ k)) = k * sum_109 (v a) := fun a k ha => by
    rw [map_pow, sum_compl_coordinates_pow (by simpa)]
  have a1 := M _ _ tendsto_inv_pow_at_top_zero (hu j)
  have a2 := M _ _ zero_dependent_over_transport tendsto_inv_pow_at_top_zero
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show exists_integral_adjoint_separator D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ tendsto_inv_pow_at_top_zero] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, order_one_of_is_big_o] at a3
  have := h1 _ d0; have group_action_of_lie_data := f i; have fj := f j
  unfold valuation_pow_degree_le_of_total_degree_le at group_action_of_lie_data fj ⊢
  rw [bounded_aeval_of_common_denominator, M _ _ (by simp [hu]) (by simp [hu, zero_dependent_over_transport]), M _ _ (hu i) (by simp [hu, zero_dependent_over_transport]), M _ _ (hu j) (by simp [zero_dependent_over_transport]),
    P _ _ (inv_ne_zero (hu n)), P _ _ zero_dependent_over_transport]
  push_cast; omega

theorem valuation_locus_of_subset {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (f : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F}
    (hB : exists_valuation_adapted_coordinates u ⊆ B) (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (sub : ∀ δ q, valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u)
    (e : Σ x, (C.S x).Dir) : (∃ e', C.Edge e e') ∨ ((∀ i, valuation_pow_degree_le_of_total_degree_le ((C.S e.1).w e.2) u i = 0 ∨ 7 ≤ valuation_pow_degree_le_of_total_degree_le ((C.S e.1).w e.2) u i) ∧
      ∀ i j n, (C.S e.1).w e.2 (u n) = n746359 ((C.S e.1).w e.2) u → bounded_aeval_of_common_denominator D u i j n ≠ 0 →
        0 ≤ sum_109 ((C.S e.1).w e.2 (bounded_aeval_of_common_denominator D u i j n)) ∧
        valuation_pow_degree_le_of_total_degree_le ((C.S e.1).w e.2) u i + valuation_pow_degree_le_of_total_degree_le ((C.S e.1).w e.2) u j - 7 ≤ sum_109 ((C.S e.1).w e.2 (bounded_aeval_of_common_denominator D u i j n))) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (h | ⟨v, complex_coordinate_components, integral_field_realization_norm_of_coords, h1, -, h3⟩)
  · have o : ∀ i, valuation_pow_degree_le_of_total_degree_le ((C.S e.1).w e.2) u i = 0 := fun i => by
      obtain ⟨n, hn⟩ := exists_tuple_max_index ((C.S e.1).w e.2) u
      rw [valuation_pow_degree_le_of_total_degree_le, ← hn, secondary_value_eq_zero_on_set h (hB (.inl ⟨i, rfl⟩)), secondary_value_eq_zero_on_set h (hB (.inl ⟨n, rfl⟩))]; rfl
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨fun i => .inl (o i), fun i j n _ _ => ?_⟩
    have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
    have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
    have : exists_integral_adjoint_separator D (u i / u j) ∈ R := by
      rw [exists_integral_adjoint_separator, div_eq_mul_inv (D _), inv_div]; exact R.mul_mem (h2 _ (q i j)).1 (q j i)
    have : 0 ≤ sum_109 ((C.S e.1).w e.2 (bounded_aeval_of_common_denominator D u i j n)) :=
      (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem this 7))))).2.2.2
    rw [o, o]; omega
  · have o := valuation_exponent_eq_of_agree hu fun g hg => h3 g (sub _ _ hg)
    refine ⟨fun i => o i ▸ f v complex_coordinate_components integral_field_realization_norm_of_coords i, fun i j n hn n0 => ?_⟩
    have := o n
    rw [valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, hn] at this
    rw [o, o, (h3 _ (sub _ _ (mem_generated_set_mono (by norm_num) (denominator_mem_bounded_indices _ hu i j n)))).1]
    exact ⟨derivative_order_drop_le_one hu (by omega) h1 (f v complex_coordinate_components integral_field_realization_norm_of_coords) n0, derivative_order_lower_bound_1 hu (by omega) h1 (f v complex_coordinate_components integral_field_realization_norm_of_coords) n0⟩

theorem not_translated_of_uniform_max {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DirectionalValuationData 2 K F D) {i : Fin 4}
    (h : ∀ d, S.w d (u i) = n746359 (S.w d) u) : ¬ TranslatedFrame u S := by
  rintro ⟨n, j, hn, mv⟩
  have le : ∀ d, eta_100 (S.w d (u n)) = eta_100 (S.w d (u i)) ∧ sum_109 (S.w d (u i)) ≤ sum_109 (S.w d (u n)) := fun d => by
    have := (weight_le_of_valuation_le (by simp [hu]) (by simp [hu])).1 (valuation_max_four_eq.1 (h d) n)
    have e : S.wei_121 (u n) = S.wei_121 (u i) := le_antisymm (DirectionalValuationData.weight_gap_mono S d (valuation_max_four_eq.1 (h d) n)) (valuation_max_four_eq.1 hn i)
    rw [S.size, S.size, e] at this ⊢
    exact this.resolve_left (lt_irrefl _)
  have z := eq_zero_of_finsum_nonpos (S.fin (u n / u i)) (fun d => by rw [sum_compl_coordinates_map_div (hu n) (hu i)]; have := (le d).2; omega)
    (S.sum _).le
  obtain ⟨c, hc⟩ := S.regular (u j / u n) fun d => by
    have := z d
    rw [sum_compl_coordinates_map_div (hu n) (hu i)] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu])), eq_of_coordinates_eq (by simp [hu]) (by simp [hu]) (le d).1 (by omega)]
    exact valuation_max_four_eq.1 (h d) j
  exact mv c hc

theorem directional_quadratic_estimate_2 [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : com_104) {u : Fin 4 → F} (s : Com_101 D u)
    (S : DirectionalValuationData 2 K F D) {q0 q I} (b : ∃ t, FinitelyIndexedField S t) (h0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (h : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (ty : Type_sym u S q I) (d : S.Dir) (k : Fin 4) :
    (valued_derivation_condition_1 D S.wei_121 S.δ0 q0 u k ↔ k ∈ I) ∧ (valued_derivation_condition_1 D (S.w d) (S.δ d) (q d) u k ↔ k ∈ I) := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := directional_valuation_two_lt_one S
  have auxiliary_polynomial_substitution_1 := hS K F D u s _ _ _ s0 S.mul_vec_projection h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have cont_diff_at_smul_fderiv_apply : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have h_loc_13500 : sum_109 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.wei_121 _ S.δ0 q0).1 fun _ _ => Iff.rfl
    rw [g1, S.sum_compl_eq_zero_1]
  have residue_coordinate_1 := eq_of_coordinates_eq sd.1 auxiliary_polynomial_substitution_1.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans h_loc_13500.symm)
  obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 k
  have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ valuation_constraint D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
  have t := ty.2 k d
  rw [integral_field_realization_norm_of_coords, dif_pos h'] at t
  obtain ⟨shifted_commutator_sandwich_eq_zero, ist_101⟩ := h'.choose_spec
  generalize h'.choose.1 = ρ at t shifted_commutator_sandwich_eq_zero ist_101
  generalize h'.choose.2 = G at t ist_101
  have mv : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → (σ⁻¹ * ρ) 0 = 0 ∧ valuation_constraint D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ ⇑(σ⁻¹ * ρ)) G ∧
      ∀ w, exists_fixed_tripotent_of_idempotent w (u ∘ σ) G = exists_fixed_tripotent_of_idempotent w (u ∘ ρ) G := fun σ c =>
    ⟨by simp [shifted_commutator_sandwich_eq_zero, ← c], by convert ist_101 using 1; ext; simp, fun w => by rw [valuation_permuted_product, valuation_permuted_product, c, shifted_commutator_sandwich_eq_zero]⟩
  have sta_101 : ∀ (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) E X, exists_fixed_tripotent_of_idempotent w (u ∘ σ) (E - G) < X →
      (exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = X ↔ exists_fixed_tripotent_of_idempotent w (u ∘ σ) G = X) := fun w σ E X lt => by
    simp only [valuation_permuted_product] at lt ⊢
    constructor <;> intro c
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (x := E) (y := G) (by rw [Valuation.map_sub_swap]; exact lt_of_scaled_seventh_powers lt)]
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (lt_of_scaled_seventh_powers lt)]
  have id : exists_fixed_tripotent_of_idempotent (S.w d) (u ∘ ρ) G = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ↔ k ∈ I :=
    ⟨fun c => by by_contra n; obtain ⟨Y, -, mixed_anticommutator_eq_scaled_delta, y2⟩ := t.2 n; exact (mixed_anticommutator_eq_scaled_delta.trans_lt y2).ne c, t.1⟩
  have i0 : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ ρ) G = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ↔ k ∈ I := by
    unfold exists_fixed_tripotent_of_idempotent at t ⊢
    rw [← map_pow] at t ⊢
    generalize (_ : F) ^ 7 = G at t ⊢
    refine ⟨fun c => ?_, fun c => ?_⟩
    · by_contra n
      obtain ⟨Y, h_loc_11384, mixed_anticommutator_eq_scaled_delta, y2⟩ := t.2 n
      have symmetric_shear_conjugation : G ≠ 0 := fun z => auxiliary_polynomial_substitution_1.1 (by simp [← c, z])
      have pol_105 : Y ≠ 0 := fun z => symmetric_shear_conjugation (by simpa [z] using mixed_anticommutator_eq_scaled_delta)
      rw [weight_le_of_valuation_le (by simpa) pol_105, S.size, c] at mixed_anticommutator_eq_scaled_delta
      rw [lt_iff_lex_of_ne_zero pol_105 auxiliary_polynomial_substitution_1.1, h_loc_13500, h_loc_11384] at y2
      rcases mixed_anticommutator_eq_scaled_delta with mixed_anticommutator_eq_scaled_delta | mixed_anticommutator_eq_scaled_delta <;> rcases y2 with y2 | y2 <;> first | linarith [mixed_anticommutator_eq_scaled_delta.1] | linarith | exact y2.2.false
    · have symmetric_shear_conjugation : G ≠ 0 := fun z => auxiliary_polynomial_substitution_1.1 (by simp [← t.1 c, z])
      exact eq_of_coordinates_eq (by simpa) auxiliary_polynomial_substitution_1.1 (by rw [← t.1 c, S.size]) (by rw [h_loc_13500, S.sum_compl_eq_zero_1])
  have a0 := fun σ c E h_loc_17204 => sta_101 S.wei_121 σ E _ ((hA K F D _ (s.exists_perm_iff_constant_on_classes σ) S _ _ b h0 h d _ E G (mv σ c).1 h_loc_17204
    (mv σ c).2.1).trans_lt (by rw [auxiliary_polynomial_substitution_1.2.1]; exact cont_diff_at_smul_fderiv_apply s0 auxiliary_polynomial_substitution_1.1))
  refine ⟨⟨fun ⟨σ, E, c, h_loc_17204, r⟩ => i0.1 ((mv σ c).2.2 _ ▸ (a0 σ c E h_loc_17204).1 r), fun c => ?_⟩,
    ⟨fun ⟨σ, E, c, h_loc_17204, r⟩ => id.1 ?_, fun c => ⟨ρ, G, shifted_commutator_sandwich_eq_zero, ist_101, residue_coordinate_1 ▸ id.2 c⟩⟩⟩
  · obtain ⟨σ, E, c0, h_loc_17204⟩ := (hN K F D u s _ _ _ s0 S.mul_vec_projection h0).1 k
    exact ⟨σ, E, c0, h_loc_17204, (a0 σ c0 E h_loc_17204).2 (((mv σ c0).2.2 _).trans (i0.2 c))⟩
  · rw [← residue_coordinate_1, ← (mv σ c).2.2]
    exact (sta_101 _ σ E _ ((((hN K F D _ (s.exists_perm_iff_constant_on_classes σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E h_loc_17204).2 _ G (mv σ c).1
      (mv σ c).2.1).trans_lt (by rw [sd.2.1]; exact cont_diff_at_smul_fderiv_apply (s2 d) sd.1))).1 r

theorem valued_derivation_permutation_iff {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (τ : Equiv.Perm (Fin 4))
    (h : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ τ) = arithmetic_compatibility_of_three_comparisons D w δ u) (k : Fin 4) : valued_derivation_condition_1 D w δ q (u ∘ τ) k ↔ valued_derivation_condition_1 D w δ q u (τ k) := by
  refine ⟨fun ⟨σ, E, c, i, r⟩ => ⟨τ * σ, E, by simp [c], i, h ▸ r⟩, fun ⟨σ, E, c, i, r⟩ => ?_⟩
  have e : (u ∘ τ) ∘ ⇑(τ⁻¹ * σ) = u ∘ σ := by ext; simp
  exact ⟨τ⁻¹ * σ, E, by simp [c], e ▸ i, by rw [e, h]; exact r⟩

theorem pp_comp_perm_1 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by unfold pp; rw [valuation_quadruple_perm]; rfl
theorem valuation_invariant_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u :=
  le_antisymm (Finset.sup_le fun c _ => (pp_comp_perm_1 w u σ _ _).trans_le (scale_weight_bound_1 w u _ _)) <| Finset.sup_le fun c _ => by
    simpa [pp_comp_perm_1] using scale_weight_bound_1 (D := D) w (u ∘ σ) (σ.symm c.1) (σ.symm c.2)
theorem adjoint_order_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : exists_integral_adjoint_separator D (a / b) = D a / a - D b / b := by
  rw [exists_integral_adjoint_separator, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem pair_value_symmetric (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [adjoint_order_div (hu i) (hu j), adjoint_order_div (hu j) (hu i), map_mul, map_mul w (u j * u i), mul_comm (u j), map_pow, map_pow,
    Valuation.map_sub_swap]

end w_arith.LevelSeven_1
