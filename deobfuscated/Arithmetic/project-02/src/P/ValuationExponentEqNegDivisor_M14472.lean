module
public import P.FinrankMapMulLeft_M74835

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

private theorem dimension_sub_point_add_one {W D : Isr_100 k F} (hW : LevelIndexedCoordinateFamily W) (P : PadicComplexValuation k F)
    (hD : (W - D + field_range_le_of_ratios_generate P).degree < 0) : lie_residual_commutes (D - field_range_le_of_ratios_generate P) + 1 = lie_residual_commutes D := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (field_range_le_of_ratios_generate P).degree = 1 := by simp
  have e1 : lie_residual_commutes (W - D) = 0 := by
    rw [lie_residual_commutes, space_eq_bot_of_negative_degree ?_, finrank_bot]
    rw [map_add, exists_ad_nilpotent_eigenvector_of_row_pairings] at hD
    omega
  have e2 : lie_residual_commutes (W - (D - field_range_le_of_ratios_generate P)) = 0 := by
    rw [lie_residual_commutes, space_eq_bot_of_negative_degree ?_, finrank_bot]
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]
  have h1 := hW D
  have h2 := hW (D - field_range_le_of_ratios_generate P)
  rw [e1] at h1
  rw [e2, map_sub, exists_ad_nilpotent_eigenvector_of_row_pairings] at h2
  omega

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem valuation_exponent_eq_neg_divisor {D : Isr_100 k F} {P : PadicComplexValuation k F} {f : F} (hf : f ∈ galois_double_theta_translate D)
    (hP : f ∉ galois_double_theta_translate (D - field_range_le_of_ratios_generate P)) : P.valuation_pow_degree_le_of_total_degree_le f = -D P := by
  have pair_eq_code_of_equality : f ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  rw [mem_divisor_space_iff_2 pair_eq_code_of_equality] at hf
  by_contra eva_108
  refine hP ((mem_divisor_space_iff_2 pair_eq_code_of_equality).2 fun Q => ?_)
  by_cases hQ : Q = P
  · subst hQ
    have := hf Q
    simp
    omega
  · simpa [Finsupp.single_apply, Ne.symm hQ] using hf Q

private theorem mem_support_of_dimension_drop {D : Isr_100 k F} {P : PadicComplexValuation k F} {f : F} (pair_eq_code_of_equality : f ≠ 0)
    (h : f ∈ galois_double_theta_translate (D - field_range_le_of_ratios_generate P)) : P ∈ (exists_monic_division_degree_bound k f + D).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, local_order_eq_valuation_exponent]
  have := (mem_divisor_space_iff_2 pair_eq_code_of_equality).1 h P
  simp at this
  omega

theorem exists_pair_attaining_pole_order {x : F} (hx : valuation_tuple_condition k x) {n : ℕ} (hn : 2 ≤ n)
    (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F) :
    ∃ s ∈ power_span_1 k x n, ∃ s' ∈ power_span_1 k x n, s ≠ 0 ∧ s' ≠ 0 ∧
      ∀ P : PadicComplexValuation k F, P.valuation_pow_degree_le_of_total_degree_le s = -((n : ℤ) • relative_derivation_at k x) P ∨ P.valuation_pow_degree_le_of_total_degree_le s' = -((n : ℤ) • relative_derivation_at k x) P := by
  have hW := graded_relative_derivation hx
  obtain ⟨exists_weighted_homogeneous_monic_relation, -⟩ := hW.finrank_adjoin_le_card_of_galois_labels
  set W := relative_derivation_at k x
  set D : Isr_100 k F := (n : ℤ) • W with hD
  have hneg (P : PadicComplexValuation k F) : (W - D + field_range_le_of_ratios_generate P).degree < 0 := by
    have e : (W - D + field_range_le_of_ratios_generate P).degree = (1 - (n : ℤ)) * W.degree + 1 := by
      simp [D, map_sub]
      ring
    rw [e, exists_weighted_homogeneous_monic_relation]
    have h1 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
    nlinarith
  have h_loc_758 (P : PadicComplexValuation k F) : ¬ galois_double_theta_translate D ≤ galois_double_theta_translate (D - field_range_le_of_ratios_generate P) := fun h => by
    have a := Submodule.finrank_mono h
    have b := dimension_sub_point_add_one hW P (hneg P)
    unfold lie_residual_commutes at b
    omega
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (PadicComplexValuation k F))
  have hbot : galois_double_theta_translate D ≠ ⊥ := fun h => h_loc_758 P₀ (h ▸ bot_le)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let p : Option (exists_monic_division_degree_bound k s + D).support → Submodule k (galois_double_theta_translate D) := fun i =>
    i.elim ⊥ fun P => (galois_double_theta_translate (D - field_range_le_of_ratios_generate P.1)).comap (galois_double_theta_translate D).subtype
  have hcov : ⋃ i, (p i : Set (galois_double_theta_translate D)) ≠ Set.univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    rcases i with _ | P
    · have : (⟨s, hs⟩ : galois_double_theta_translate D) ∈ (⊥ : Submodule k (galois_double_theta_translate D)) := by
        simp only [p, Option.elim] at hi
        rw [hi]
        trivial
      exact hs0 (by simpa using this)
    · exact h_loc_758 P.1 (Submodule.comap_subtype_eq_top.1 hi)
  obtain ⟨v, wed_100⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcov
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at wed_100
  have height_cons_one_le_sum : (v : F) ≠ 0 := fun h => wed_100 none (by simp [p, Subtype.ext_iff, h])
  refine ⟨s, hs, v, v.2, hs0, height_cons_one_le_sum, fun P => ?_⟩
  by_cases h : s ∈ galois_double_theta_translate (D - field_range_le_of_ratios_generate P)
  · right
    refine valuation_exponent_eq_neg_divisor v.2 fun hv' => wed_100 (some ⟨P, mem_support_of_dimension_drop hs0 h⟩) ?_
    simpa [p] using hv'
  · exact Or.inl (valuation_exponent_eq_neg_divisor hs h)

theorem span_mul_power_span {x : F} (hx : valuation_tuple_condition k x) {n m : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F) :
    Submodule.span k (Set.image2 (· * ·) (power_span_1 k x n : Set F) (power_span_1 k x m)) = power_span_1 k x (n + m) := by
  obtain ⟨s, hs, s', hs', hs0, h_ne_zero_1215, hme_109⟩ := exists_pair_attaining_pole_order hx hn hg
  have hW := graded_relative_derivation hx
  obtain ⟨exists_weighted_homogeneous_monic_relation, -⟩ := hW.finrank_adjoin_le_card_of_galois_labels
  set W := relative_derivation_at k x
  have hsum : (m : ℤ) • W + (n : ℤ) • W = ((n + m : ℕ) : ℤ) • W := by
    push_cast
    rw [← add_smul, add_comm (m : ℤ)]
  have h_mem_816 : lie_residual_commutes (W - (m : ℤ) • W + (n : ℤ) • W) = 0 := by
    rw [lie_residual_commutes, space_eq_bot_of_negative_degree ?_, finrank_bot]
    have e : (W - (m : ℤ) • W + (n : ℤ) • W).degree = (1 - (m : ℤ) + n) * W.degree := by
      simp [map_sub]
      ring
    rw [e, exists_weighted_homogeneous_monic_relation]
    have h1 : (n : ℤ) + 2 ≤ m := by exact_mod_cast hm
    have h2 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
    nlinarith
  have key := pair_of_prescribed_orders (D := (m : ℤ) • W) (D' := (n : ℤ) • W) hW hs hs' hs0 h_ne_zero_1215 hme_109 h_mem_816
  rw [hsum] at key
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := mul_mem_divisor_space_add ha hb
    rwa [add_comm, hsum] at this
  · change galois_double_theta_translate _ ≤ _
    rw [key]
    refine sup_le ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s, hs, b, hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s', hs', b, hb, rfl⟩

end IntermediateFieldArithmetic
