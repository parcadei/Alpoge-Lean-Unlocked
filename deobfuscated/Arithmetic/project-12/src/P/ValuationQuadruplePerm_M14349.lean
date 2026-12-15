import P.BoundedAevalOfCommonDenominator_M99343
import P.PolynomialValuationConditionHolds_M74973

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem sum_compl_coordinates_map_div {w : Valuation F Γ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (w (a / b)) = sum_109 (w a) - sum_109 (w b) := by
  have := mul_103 (a := w (a / b)) (b := w b) (by simp [ha, hb]) (by simpa)
  rw [← map_mul, div_mul_cancel₀ _ hb] at this; omega

theorem valuation_quadruple_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  obtain ⟨n, hn⟩ := exists_tuple_max_index w u
  rw [← hn, ← (valuation_max_four_eq (u := u ∘ σ) (i := σ.symm n)).2 fun j => by simpa using valuation_max_four_eq.1 hn (σ j)]; simp

theorem exists_permuted_denominator_bound {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) :
    o153732 D w (u ∘ σ) < f670928 D w u ↔ ∃ k l, w (bounded_aeval_of_common_denominator D u (σ 0) (σ 1) 0) < w (bounded_aeval_of_common_denominator D u k l 0) ∧
      w (bounded_aeval_of_common_denominator D u (σ 2) (σ 3) 0) < w (bounded_aeval_of_common_denominator D u k l 0) := by
  obtain ⟨n, hn⟩ := exists_tuple_max_index w u
  have c0 : 0 < w ((u 0 / u n) ^ 2) := zero_lt_iff.2 (by simp [hu])
  have e : ∀ i j, pp D w u i j = w (bounded_aeval_of_common_denominator D u i j 0) * w ((u 0 / u n) ^ 2) := fun i j => by
    rw [valuation_approximation_eq hn, ← map_mul]; congr 1; unfold bounded_aeval_of_common_denominator; field_simp [hu 0, hu n]
  have p : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := fun i j => by unfold pp; rw [valuation_quadruple_perm]; rfl
  unfold o153732 f670928
  rw [Finset.lt_sup_iff, p, p]
  simp only [max_lt_iff, e, mul_lt_mul_iff_left₀ c0, Finset.mem_univ, true_and, Prod.exists]

theorem directional_strict_comparison_1 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DirectionalValuationData 2 K F D) (d : S.Dir) (σ : Equiv.Perm (Fin 4))
    (h : o153732 D S.wei_121 (u ∘ σ) < f670928 D S.wei_121 u) : o153732 D (S.w d) (u ∘ σ) < f670928 D (S.w d) u :=
  have ⟨k, l, a, b⟩ := (exists_permuted_denominator_bound hu _ σ).1 h
  (exists_permuted_denominator_bound hu _ σ).2 ⟨k, l, DirectionalValuationData.dir_102 S d a, DirectionalValuationData.dir_102 S d b⟩

theorem valuation_le_iff_bounded_tests {L : List F} {w w' : Valuation F Γ} (t : ∀ g ∈ bounded_multi_indices 400 L, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F}
    (ha : a ∈ bounded_multi_indices 200 L) (hb : b ∈ bounded_multi_indices 200 L) : w a ≤ w b ↔ w' a ≤ w' b := by
  rcases eq_or_ne b 0 with rfl | exi_122
  · simp
  have := t _ (mul_mem_bounded_multi_indices (inv_ne_zero exi_122) (inv_mem_bounded_indices hb) ha)
  rwa [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
    div_le_one₀ (zero_lt_iff.2 (by simpa))] at this

theorem strict_bound_iff_change_valuation {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w w' : Valuation F Γ} {δ : F → F}
    (t : ∀ g ∈ valuation_monomial_lt_comparison D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) (σ : Equiv.Perm (Fin 4)) :
    o153732 D w (u ∘ σ) < f670928 D w u ↔ o153732 D w' (u ∘ σ) < f670928 D w' u := by
  have m := fun i j => mem_generated_set_mono (M := 200) (by norm_num) (denominator_mem_bounded_indices (D := D) δ hu i j 0)
  simp only [exists_permuted_denominator_bound hu, ← not_le, valuation_le_iff_bounded_tests t (m _ _) (m _ _)]

theorem permuted_tripotent_estimate (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E E' : F) :
    exists_fixed_tripotent_of_idempotent w (u ∘ σ) E ≤ max (exists_fixed_tripotent_of_idempotent w (u ∘ σ) (E - E')) (exists_fixed_tripotent_of_idempotent w (u ∘ σ) E') := by
  have := w.map_add (E - E') E'
  rw [sub_add_cancel] at this
  simp only [valuation_permuted_product]
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem directional_valuation_two_lt_one [CharZero K] (S : DirectionalValuationData 2 K F D) : S.wei_121 2 < 1 ∧ ∀ d, S.w d 2 < 1 :=
  have s0 : S.wei_121 2 < 1 := by simpa using S.small
  ⟨s0, fun d => by simpa using DirectionalValuationData.dir_102 S d (g := 2) (h := 1) (by simpa using s0)⟩

theorem directional_quadratic_estimate_1 [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : com_104) {u : Fin 4 → F} (s : Com_101 D u) (S : DirectionalValuationData 2 K F D) {q0 q}
    (b : ∃ t, FinitelyIndexedField S t) (h0 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (h : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (ty : Type_sym u S q ∅)
    (d : S.Dir) : wit_100 D S.wei_121 S.δ0 q0 u ∧ wit_100 D (S.w d) (S.δ d) (q d) u := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := directional_valuation_two_lt_one S
  have auxiliary_polynomial_substitution_1 := hS K F D u s _ _ _ s0 S.mul_vec_projection h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have cont_diff_at_smul_fderiv_apply : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have form : ∀ σ : Equiv.Perm (Fin 4), ∃ (τ : Equiv.Perm (Fin 4)) (E : F), τ 0 = 0 ∧
      valuation_constraint D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ τ) E ∧ ∃ Y, sum_109 Y = 0 ∧ exists_fixed_tripotent_of_idempotent (S.w d) (u ∘ σ) E ≤ Y ∧
        Y < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := fun σ => by
    obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧ valuation_constraint D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
    obtain ⟨Y, y⟩ := (ty.2 (σ 0) d).2 (Set.notMem_empty _)
    rw [integral_field_realization_norm_of_coords, dif_pos h', valuation_permuted_product, h'.choose_spec.1, ← valuation_permuted_product] at y
    exact ⟨σ⁻¹ * h'.choose.1, _, by simp [h'.choose_spec.1], by convert h'.choose_spec.2 using 1; ext; simp, Y, y⟩
  have residue_coordinate_1 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.wei_121 _ S.δ0 q0).1 fun _ _ => Iff.rfl
    exact eq_of_coordinates_eq sd.1 auxiliary_polynomial_substitution_1.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans (by rw [g1, S.sum_compl_eq_zero_1]))
  constructor <;> intro σ E hle_121 <;> obtain ⟨τ, E', t0, i', Y, h_loc_11384, mixed_anticommutator_eq_scaled_delta, y2⟩ := form σ <;>
    refine (permuted_tripotent_estimate _ u σ E E').trans_lt (max_lt ?_ ?_)
  · exact (hA K F D _ (s.exists_perm_iff_constant_on_classes σ) S _ _ b h0 h d τ E E' t0 hle_121 i').trans_lt (by rw [auxiliary_polynomial_substitution_1.2.1]; exact cont_diff_at_smul_fderiv_apply s0 auxiliary_polynomial_substitution_1.1)
  · refine lt_of_le_of_lt ?_ y2
    unfold exists_fixed_tripotent_of_idempotent at mixed_anticommutator_eq_scaled_delta ⊢
    rw [← map_pow] at mixed_anticommutator_eq_scaled_delta ⊢
    generalize (_ : F) ^ 7 = G at mixed_anticommutator_eq_scaled_delta ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have pol_105 : Y ≠ 0 := fun z => n (by simpa [z] using mixed_anticommutator_eq_scaled_delta)
    rw [weight_le_of_valuation_le (by simpa) pol_105] at mixed_anticommutator_eq_scaled_delta ⊢
    rw [S.size] at mixed_anticommutator_eq_scaled_delta
    exact mixed_anticommutator_eq_scaled_delta.imp_right fun c => ⟨c.1, by rw [h_loc_11384, S.sum_compl_eq_zero_1]⟩
  · exact (((hN K F D _ (s.exists_perm_iff_constant_on_classes σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E hle_121).2 τ E' t0 i').trans_lt
      (by rw [sd.2.1]; exact cont_diff_at_smul_fderiv_apply (s2 d) sd.1)
  · exact mixed_anticommutator_eq_scaled_delta.trans_lt (residue_coordinate_1 ▸ y2)

theorem secondary_value_eq_zero_on_set {S : DirectionalValuationData 2 K F D} {q : F → F} {B : Set F} {d : S.Dir} (h : directional_base_condition S q B d) {a : F} (ha : a ∈ B) :
    sum_109 (S.w d a) = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rcases eq_or_ne a 0 with rfl | n
  · simp [sum_109]
  have := sum_compl_coordinates_map_div (w := S.w d) one_ne_zero n
  rw [map_one, order_one_of_is_big_o, one_div] at this
  have := (h2 _ (h1 a ha).1).2.2.2; have := (h2 _ (h1 a ha).2).2.2.2
  omega

end w_arith.LevelSeven_1
