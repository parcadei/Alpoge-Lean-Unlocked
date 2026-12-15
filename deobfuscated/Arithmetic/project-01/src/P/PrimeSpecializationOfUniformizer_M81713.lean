import Mathlib
import P.ResidueDerivationData_M00518
import P.PlaceParameterMemUnitBall_M84167
import P.ExistsBoundedEliminantOfInvariantFamil_M51974

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.PolynomialJacobian

open Metric Finset

noncomputable section

variable {n : ℕ}

def matrix_pair_entries (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Fin 8 → ℤ :=
  ![g 0 0, g 0 1, g 1 0, g 1 1, g' 0 0, g' 0 1, g' 1 0, g' 1 1]

theorem first_binary_block (g g' : Matrix (Fin 2) (Fin 2) ℤ) : binary_matrix_block 0 (matrix_pair_entries g g') = g := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem second_binary_block (g g' : Matrix (Fin 2) (Fin 2) ℤ) : binary_matrix_block 1 (matrix_pair_entries g g') = g' := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem identity_add_column_apply (x : Fin 8 → ℤ) (j : Fin 8) : ∃ s a b : Fin 2, binary_matrix_block s x a b = x j := by
  have hj := j.isLt
  refine ⟨⟨j.val / 4, by omega⟩, ⟨j.val % 4 / 2, by omega⟩, ⟨j.val % 2, by omega⟩, ?_⟩
  simp only [binary_matrix_block, Matrix.of_apply]
  exact congrArg x (Fin.ext (show 4 * (j.val / 4) + 2 * (j.val % 4 / 2) + j.val % 2 = j.val by omega))

theorem coordinate_comparison_tail_bound {P : FinitePadicDifferentialData n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : ResidueDerivationData P S i k i' k' v1 v2) :
    (∀ s ∈ evaluation_pair_mem_relation S i k i' k', P.e s = 0) ∨ ∃ polynomial_index_type_3 : ℝ, ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ coordinate_comparison_set P i k i' k' X ∧ polynomial_index_type_3 * X < u.im}.Finite ∧
      ({u | u ∈ coordinate_comparison_set P i k i' k' X ∧ polynomial_index_type_3 * X < u.im}.ncard : ℝ) ≤ polynomial_index_type_3 := by
  by_cases h0 : ∀ s ∈ evaluation_pair_mem_relation S i k i' k', P.e s = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨s, hs0, uniform_points_of_dehomogenization⟩ := h0
  have hz : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∈ evaluation_pair_mem_relation S i k i' k' ∨ P.e a = 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inl (Finset.mem_inter.2 ⟨haS, ha⟩)
    · exact Or.inr (aeval_sum_eq_zero_iff_coeff P a (hs.1 a haS))
  have hpos : 0 < P.e s := Nat.pos_of_ne_zero uniform_points_of_dehomogenization
  have h_le_1065 : s = i ∨ s = k ∨ s = i' ∨ s = k' := by
    have := (Finset.mem_inter.1 hs0).2
    simpa using this
  have h_loc_7251 : (0 < P.e i ∨ 0 < P.e k) ∨ (0 < P.e i' ∨ 0 < P.e k') := by
    rcases h_le_1065 with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hpos))
    · exact Or.inl (Or.inr (h ▸ hpos))
    · exact Or.inr (Or.inl (h ▸ hpos))
    · exact Or.inr (Or.inr (h ▸ hpos))
  rcases h_loc_7251 with hp | hp
  · obtain ⟨C, hC⟩ := EllipticFunctionArithmetic.H.differential_polynomial_condition_holds_1 n P (evaluation_pair_mem_relation S i k i' k') i k hs.2.1 (hz i (by simp))
      (hz k (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ coordinate_comparison_set P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          mobius_relation g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → is_congruence_matrix g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g, hm, hd, hn⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩
  · obtain ⟨C, hC⟩ := EllipticFunctionArithmetic.H.differential_polynomial_condition_holds_1 n P (evaluation_pair_mem_relation S i k i' k') i' k' hs.2.1 (hz i' (by simp))
      (hz k' (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ coordinate_comparison_set P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          mobius_relation g (P.β u i') (P.β u k') ∧ (g.det : ℝ) ≤ X ∧ (i' = k' → is_congruence_matrix g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g', hm', hd', hn'⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩

theorem prime_specialization_of_uniformizer {P : FinitePadicDifferentialData n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : ResidueDerivationData P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (coordinate_comparison_set P i k i' k' X).Finite ∧ ((coordinate_comparison_set P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε := by
  classical
  obtain ⟨curve_critical_locus_bound, T1, nonvanishing_on_closed_ball_of_frequently⟩ := exists_residue_derivation_bounds hs (ε / 42) (by positivity) 6 le_rfl 1 le_rfl
  obtain ⟨exists_small_irreducible_factor_set_1, h_loc_21658⟩ := EllipticFunctionArithmetic.H.finite_matrix_estimate_5 n P
  obtain ⟨polynomial_index_type_3, hCF⟩ : ∃ polynomial_index_type_3 : ℝ, (∀ s ∈ evaluation_pair_mem_relation S i k i' k', P.e s = 0) ∨ ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ coordinate_comparison_set P i k i' k' X ∧ polynomial_index_type_3 * X < u.im}.Finite ∧
      ({u | u ∈ coordinate_comparison_set P i k i' k' X ∧ polynomial_index_type_3 * X < u.im}.ncard : ℝ) ≤ polynomial_index_type_3 := by
    rcases coordinate_comparison_tail_bound hs with h | ⟨polynomial_index_type_3, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨polynomial_index_type_3, Or.inr h⟩
  have hK0 : 0 ≤ |exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6 := by positivity
  refine ⟨|polynomial_index_type_3| + |curve_critical_locus_bound| * (|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)), fun X hX => ?_⟩
  have h_lt_565 : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have h_exists_37 : ∀ u ∈ coordinate_comparison_set P i k i' k' X, ∃ x : Fin 8 → ℤ, ((binary_matrix_block 0 x).det : ℝ) ≤ X ∧
      ((binary_matrix_block 1 x).det : ℝ) ≤ X ∧ mobius_relation (binary_matrix_block 0 x) (P.β u i) (P.β u k) ∧
      mobius_relation (binary_matrix_block 1 x) (P.β u i') (P.β u k') ∧ (i = k → is_congruence_matrix (binary_matrix_block 0 x)) ∧
      (i' = k' → is_congruence_matrix (binary_matrix_block 1 x)) := by
    rintro u ⟨-, g, g', hd, hd', hm, hm', hn, hn'⟩
    refine ⟨matrix_pair_entries g g', ?_⟩
    rw [first_binary_block, second_binary_block]
    exact ⟨hd, hd', hm, hm', hn, hn'⟩
  choose! indexed_field_element hxf using h_exists_37
  have h_le_2526 : T1 ≤ max (max ⌈(|exists_small_irreducible_factor_set_1| + 1) * X ^ 2⌉₊ ⌈(|polynomial_index_type_3| + 1) * X⌉₊) (max T1 2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_345 : (|exists_small_irreducible_factor_set_1| + 1) * X ^ 2 ≤
      ((max (max ⌈(|exists_small_irreducible_factor_set_1| + 1) * X ^ 2⌉₊ ⌈(|polynomial_index_type_3| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
  have h_le_84 : (|polynomial_index_type_3| + 1) * X ≤
      ((max (max ⌈(|exists_small_irreducible_factor_set_1| + 1) * X ^ 2⌉₊ ⌈(|polynomial_index_type_3| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_20281 : ((max (max ⌈(|exists_small_irreducible_factor_set_1| + 1) * X ^ 2⌉₊ ⌈(|polynomial_index_type_3| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) ≤
      (|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) * X ^ 2 := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ (|exists_small_irreducible_factor_set_1| + 1) * X ^ 2 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ (|polynomial_index_type_3| + 1) * X by positivity)
    have evr_100 := abs_nonneg exists_small_irreducible_factor_set_1
    have blm_100 := abs_nonneg polynomial_index_type_3
    have def_100 : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    push_cast
    apply max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  set automorphy_factor_submodule : ℕ := max (max ⌈(|exists_small_irreducible_factor_set_1| + 1) * X ^ 2⌉₊ ⌈(|polynomial_index_type_3| + 1) * X⌉₊) (max T1 2) with h_loc_13634
  have ten_101 : (automorphy_factor_submodule : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1)) ≤
      (|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
    have e1 : 3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1) = 21 * (ε / 42) := by push_cast; ring
    rw [e1]
    calc (automorphy_factor_submodule : ℝ) ^ (21 * (ε / 42)) ≤ ((|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) * X ^ 2) ^ (21 * (ε / 42)) :=
          Real.rpow_le_rpow (by positivity) h_loc_20281 (by positivity)
      _ = (|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * (X ^ 2) ^ (21 * (ε / 42)) :=
          Real.mul_rpow hK0 (by positivity)
      _ = (|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
          congr 1
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul h_lt_565.le]
          congr 1
          push_cast
          ring
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h_loc_17391 : ∀ (Sub : Finset ℂ), (curve_critical_locus_bound * (automorphy_factor_submodule : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1))) ≤
      |curve_critical_locus_bound| * ((|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by
    intro _
    exact (mul_le_mul_of_nonneg_right (le_abs_self curve_critical_locus_bound) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ten_101 (abs_nonneg _))
  have hsplit : (|polynomial_index_type_3| + |curve_critical_locus_bound| * (|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) ^ (21 * (ε / 42))) * X ^ ε =
      |polynomial_index_type_3| * X ^ ε + |curve_critical_locus_bound| * ((|exists_small_irreducible_factor_set_1| + |polynomial_index_type_3| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by ring
  have h_le_2359 : |polynomial_index_type_3| ≤ |polynomial_index_type_3| * X ^ ε := le_mul_of_one_le_right (abs_nonneg _) hXe
  apply finite_of_bounded_finset_card
  intro Adj_101 h_mem_2392
  have hbound : ∀ u ∈ Adj_101, ∀ j, |(indexed_field_element u j : ℝ)| ≤ (automorphy_factor_submodule : ℝ) := by
    intro u hu j
    have hu' := h_mem_2392 hu
    obtain ⟨hd, hd', hm, hm', -, -⟩ := hxf u hu'
    obtain ⟨s, a, b, hab⟩ := identity_add_column_apply (indexed_field_element u) j
    rw [← hab]
    have log_height_le_of_size_bound : |(binary_matrix_block s (indexed_field_element u) a b : ℝ)| ≤ exists_small_irreducible_factor_set_1 * X ^ 2 := by
      fin_cases s
      · exact h_loc_21658 X u (binary_matrix_block 0 (indexed_field_element u)) i k hX hu'.1 hm hd a b
      · exact h_loc_21658 X u (binary_matrix_block 1 (indexed_field_element u)) i' k' hX hu'.1 hm' hd' a b
    have : exists_small_irreducible_factor_set_1 * X ^ 2 ≤ (|exists_small_irreducible_factor_set_1| + 1) * X ^ 2 := by nlinarith [le_abs_self exists_small_irreducible_factor_set_1]
    linarith
  have mk : ∀ Sub : Finset ℂ, Sub ⊆ Adj_101 → ((∀ s ∈ evaluation_pair_mem_relation S i k i' k', P.e s = 0) ∨
      ∀ u ∈ Sub, u.im ≤ (automorphy_factor_submodule : ℝ)) → CubicSplittingHeightData P S i k i' k' Sub indexed_field_element automorphy_factor_submodule := by
    intro Sub hsub hlast
    exact ⟨fun u hu => (h_mem_2392 (hsub hu)).1, fun u hu => (hxf u (h_mem_2392 (hsub hu))).2.2.1,
      fun u hu => (hxf u (h_mem_2392 (hsub hu))).2.2.2.1,
      fun e u hu => (hxf u (h_mem_2392 (hsub hu))).2.2.2.2.1 e,
      fun e u hu => (hxf u (h_mem_2392 (hsub hu))).2.2.2.2.2 e,
      fun u hu => hbound u (hsub hu), hlast⟩
  by_cases hz : ∀ s ∈ evaluation_pair_mem_relation S i k i' k', P.e s = 0
  · have hc := nonvanishing_on_closed_ball_of_frequently automorphy_factor_submodule Adj_101 indexed_field_element h_le_2526 (mk Adj_101 (subset_refl _) (Or.inl hz)) (rational_shadow_of_large_dimension _ _ (by norm_num) _ _)
    have := h_loc_17391 Adj_101
    have : 0 ≤ |polynomial_index_type_3| * X ^ ε := by positivity
    linarith
  · have hF := hCF.resolve_left hz
    obtain ⟨h_ne_138, h_loc_4166⟩ := hF X hX
    have hl := nonvanishing_on_closed_ball_of_frequently automorphy_factor_submodule (Adj_101.filter (fun u => u.im ≤ (automorphy_factor_submodule : ℝ))) indexed_field_element h_le_2526
      (mk _ (Finset.filter_subset _ _) (Or.inr fun u hu => (Finset.mem_filter.1 hu).2))
      (rational_shadow_of_large_dimension _ _ (by norm_num) _ _)
    have h_loc_17397 : ((Adj_101.filter (fun u => ¬ u.im ≤ (automorphy_factor_submodule : ℝ)) : Finset ℂ) : Set ℂ) ⊆
        {u | u ∈ coordinate_comparison_set P i k i' k' X ∧ polynomial_index_type_3 * X < u.im} := by
      intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      refine ⟨h_mem_2392 hu'.1, ?_⟩
      have h1 : polynomial_index_type_3 * X ≤ (|polynomial_index_type_3| + 1) * X := by nlinarith [le_abs_self polynomial_index_type_3]
      push Not at hu'
      linarith [hu'.2]
    have hh : ((Adj_101.filter (fun u => ¬ u.im ≤ (automorphy_factor_submodule : ℝ))).card : ℝ) ≤ polynomial_index_type_3 := by
      have := Set.ncard_le_ncard h_loc_17397 h_ne_138
      rw [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast this) h_loc_4166
    have hu : Adj_101 ⊆ Adj_101.filter (fun u => u.im ≤ (automorphy_factor_submodule : ℝ)) ∪ Adj_101.filter (fun u => ¬ u.im ≤ (automorphy_factor_submodule : ℝ)) := by
      intro u hu
      by_cases h : u.im ≤ (automorphy_factor_submodule : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have hcu := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have h_loc_21659 : (Adj_101.card : ℝ) ≤ ((Adj_101.filter (fun u => u.im ≤ (automorphy_factor_submodule : ℝ))).card : ℝ) +
        ((Adj_101.filter (fun u => ¬ u.im ≤ (automorphy_factor_submodule : ℝ))).card : ℝ) := by exact_mod_cast hcu
    have := h_loc_17391 Adj_101
    have := le_abs_self polynomial_index_type_3
    linarith

end

end EllipticFunctionArithmetic.H.PolynomialJacobian

namespace EllipticFunctionArithmetic.H

theorem polynomial_derivative_estimate : polynomial_derivative_bound := by
  intro n P S i k i' k' v1 v2 hc hI h_arg_5344 hv1 h_arg_8906 h_arg_7546 h_arg_6182 polynomial_span_condition_holds ε hε
  exact PolynomialJacobian.prime_specialization_of_uniformizer ⟨hc, hI, h_arg_5344, hv1, h_arg_8906, h_arg_7546, h_arg_6182, polynomial_span_condition_holds⟩ ε hε

end EllipticFunctionArithmetic.H
