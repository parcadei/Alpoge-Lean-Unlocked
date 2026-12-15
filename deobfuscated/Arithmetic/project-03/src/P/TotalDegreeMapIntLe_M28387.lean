module
public import P.ExistsFactorialMultipleMemSpan_M95279
public import P.AevalMapIntCoefficients_M67652
public import Mathlib.Data.Fintype.Option
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

private theorem total_degree_map_int_le {σ : Type} (p : MvPolynomial σ ℤ) : (map_int_coefficients ℚ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem derivation_index_decomposition {g M : ℕ} {η : Type} [DecidablePred (derivation_index_compatibility (g := g) (M := M))]
    (n : (Der_100 g 2 → Der_100 g M) → ℤ) (hn : ∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) :
    map_int_coefficients ℚ (derivation_exponent_polynomial (η := η) n) =
      ∑ i : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ},
        n i.1 • map_int_coefficients ℚ (characteristic_variable_polynomial (η := η) i.1) := by
  have h_loc_5629 : ∀ σ, map_int_coefficients ℚ (C (n σ) * characteristic_variable_polynomial (η := η) σ) = n σ • map_int_coefficients ℚ (characteristic_variable_polynomial (η := η) σ) := by
    intro σ
    rw [map_mul, map_int_coefficients, map_C, zsmul_eq_mul]
    congr 1
  rw [derivation_exponent_polynomial, map_sum]
  simp_rw [h_loc_5629]
  rw [← Fintype.sum_subtype_add_sum_subtype (derivation_index_compatibility (g := g) (M := M))]
  have house_zero_2 : ∑ i : {σ : Der_100 g 2 → Der_100 g M // ¬ derivation_index_compatibility σ},
      n i.1 • map_int_coefficients ℚ (characteristic_variable_polynomial (η := η) i.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : n i.1 = 0 := by
      by_contra h
      exact i.2 (hn i.1 h)
    rw [this, zero_smul]
  rw [house_zero_2, add_zero]

theorem pair_of_derivation_basis : pair_of_lift_and_polynomial_growth := by
  classical
  intro G G' hL hT g M s P hg hP
  have h_loc_21843 : Num_100 G := hL.1
  obtain ⟨σ₀, n₂, h_loc_7251⟩ := hg.2.2.2.2.2.2.2.2 P
  obtain ⟨f, hf, hgen⟩ := hP.exists_factorial_multiple_mem_span hT
  have hlo_136 : ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f) := fun F hF => by
    obtain ⟨a, ha⟩ := hgen F hF
    exact ⟨(G s)! ^ a, pow_pos (Nat.factorial_pos _) _, ha⟩
  have hfP : ∀ j, f j ∈ P.valuation_approximation_of_dedekind := fun j => (hf j).1
  obtain ⟨h_ne_zero_819, hn₂, h₀, -, hreg⟩ := (weighted_generator_level_change f hfP hlo_136 σ₀ n₂).1 h_loc_7251
  have hidx : card P.sta_100 ≤ s := by
    obtain ⟨τ, _, y, hy, extended_function_family⟩ := hP.sized
    exact le_trans (Fintype.card_le_of_injective Sum.inl Sum.inl_injective) extended_function_family.2.1
  let ν := {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ}
  have hν : card ν ≤ G^[2] s := (Fintype.card_subtype_le _).trans (card_characteristic_maps_le h_loc_21843 (hP.level))
  have h4 : 4 ^ g ≤ G s := card_pow_le_rank_bound h_loc_21843 (by have := hP.level; omega)
  have hs1 : s ≤ G^[2] s := h_loc_21843.le_iterate_of_growth 2 s
  have det_eq_weight_two_minor : G s + 1 ≤ G^[2] s := by
    have := h_loc_21843.add_two_le_majorant_1 (G s)
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
    omega
  have hsum : card P.sta_100 + card (Option (Fin (G s))) + card ν ≤ G^[4] s := by
    rw [Fintype.card_option, Fintype.card_fin]
    have h3 : card P.sta_100 + (G s + 1) ≤ G^[3] s := h_loc_21843.lev_100 (hidx.trans hs1) det_eq_weight_two_minor
    have h_loc_24669 : card ν ≤ G^[3] s := h_loc_21843.up hν (by norm_num)
    exact h_loc_21843.lev_100 h3 h_loc_24669
  have h_le_3485 : G s ≤ G^[4] s := h_loc_21843.up (x := G s) (i := 1) (by simp) (by norm_num)
  let jet_eval : Option (Fin (G s)) → MvPolynomial P.sta_100 ℚ := fun o =>
    o.elim (map_int_coefficients ℚ (characteristic_variable_polynomial (η := P.η) σ₀)) fun j => map_int_coefficients ℚ (f j)
  let h : ν → MvPolynomial P.sta_100 ℚ := fun i => map_int_coefficients ℚ (characteristic_variable_polynomial (η := P.η) i.1)
  have h_loc_13924 : ∀ o, (jet_eval o).totalDegree ≤ G^[4] s := by
    rintro (_ | j)
    · exact (total_degree_map_int_le _).trans ((derivation_rank_substitution σ₀).trans (h4.trans h_le_3485))
    · exact (total_degree_map_int_le _).trans (((hf j).2.1).trans h_le_3485)
  have h_le_6853 : ∀ i, (h i).totalDegree ≤ G^[4] s := fun i =>
    (total_degree_map_int_le _).trans ((derivation_rank_substitution i.1).trans (h4.trans h_le_3485))
  have h_loc_13664 : ∀ x, (∑ i, n₂ i.1 • h i) * x ∈ Ideal.span (Set.range jet_eval) → x ∈ Ideal.span (Set.range jet_eval) := by
    intro x hx
    rw [← derivation_index_decomposition n₂ hn₂] at hx
    exact hreg x hx
  obtain ⟨n', h_arg_9983, hn'⟩ := hT.2.1.2.2.2.2.2.2.2.1 (G^[4] s) P.sta_100 (Option (Fin (G s))) ν jet_eval h
    (fun i => n₂ i.1) hsum h_loc_13924 h_le_6853 h_loc_13664
  let n₃ : (Der_100 g 2 → Der_100 g M) → ℤ := fun σ =>
    if hσ : derivation_index_compatibility σ then n' ⟨σ, hσ⟩ else 0
  have hn₃ : ∀ σ, n₃ σ ≠ 0 → derivation_index_compatibility σ := fun σ eva_108 => by
    by_contra hσ
    simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ)] at eva_108
    exact eva_108 rfl
  have h_loc_23676 : map_int_coefficients ℚ (derivation_exponent_polynomial (η := P.η) n₃) = ∑ i, n' i • h i := by
    rw [derivation_index_decomposition n₃ hn₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₃ i.1 = n' i from dite_eq_left_of_eq_true (eq_true i.2)]
  have h_loc_20306 : ∀ x, map_int_coefficients ℚ (derivation_exponent_polynomial (η := P.η) n₃) * x ∈ weighted_generator_transform P f σ₀ → x ∈ weighted_generator_transform P f σ₀ := by
    intro x hx
    rw [h_loc_23676] at hx
    exact hn' x hx
  refine ⟨σ₀, n₃, (weighted_generator_level_change f hfP hlo_136 σ₀ n₃).2 ⟨h_ne_zero_819, hn₃, h₀,
    weighted_generator_specialization f hfP hlo_136 σ₀ n₃ h_loc_20306, h_loc_20306⟩, fun σ => ?_⟩
  have hb : (n₃ σ).natAbs ≤ G (G^[4] s) := by
    by_cases hσ : derivation_index_compatibility σ
    · simp only [n₃, dite_eq_left_of_eq_true (eq_true hσ)]
      exact h_arg_9983 _
    · simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ), Int.natAbs_zero]
      exact Nat.zero_le _
  exact hL.le (i := 5) (hb.trans (le_of_eq (Function.iterate_succ_apply' G 4 s).symm)) (by norm_num)

end w_arith.AbelianHeights_1.PolynomialRelations_11
