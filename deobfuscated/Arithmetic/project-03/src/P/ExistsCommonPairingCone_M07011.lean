module
public import P.EncardLeIterateOfLe_M77105
public import P.UniformBasisBound_M24525
public import P.WeightedSizeLe_M80595

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R S : Type} [CommRing R] [CommRing S]

def WeightedRingFiltration.weighted_valuation_condition (ν : WeightedRingFiltration R) (ρ : R →+* S) (Z : Set S) : Prop := ∀ z ∈ Z, ∃ r, ν.size r ≤ 1 ∧ ρ r = z

private theorem solution_size_le_degree_add (ν : WeightedRingFiltration R) (ρ : R →+* S) {q : S[X]} {c : ℕ}
    (h : ∀ k, ∃ r, ν.size r ≤ c ∧ ρ r = q.coeff k) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.map_pow_and_aeval_of_map_mul_right.size q₀ ≤ q.natDegree + c := by
  choose r hr hρ using h
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), monomial k (r k), ?_, ?_⟩
  · rw [Polynomial.map_sum]
    simp only [map_monomial, hρ]
    exact (q.as_sum_range' _ (Nat.lt_succ_self _)).symm
  · refine ν.polynomial_size_le_add ?_ fun k => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · exact hr k
      · rw [ν.size_zero]
        exact Nat.zero_le _

namespace WeightedRingFiltration.weighted_valuation_condition

variable {ν : WeightedRingFiltration R} {ρ : R →+* S} {Z W : Set S}

theorem mono (h : ν.weighted_valuation_condition ρ Z) (hW : W ⊆ Z) : ν.weighted_valuation_condition ρ W :=
  fun z hz => h z (hW hz)

variable {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

theorem exists_coordinate_representative (h : ν.weighted_valuation_condition ρ Z) {z : S} (hz : z ∈ Z) : ∃ r, ρ r = z ∧ ν.size r ≤ G^[i + 5] b := by
  obtain ⟨r, hr, e⟩ := h z hz
  exact ⟨r, e, hr.trans (hG.one_le_log_norm_discr_sum (i := i + 4))⟩

theorem polynomial_relation_of_independent_subfamily {q : S[X]} (h : ν.weighted_valuation_condition ρ (complex_coeff_set q)) (hq : (weighted_degree_filtration_3 S).map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.map_pow_and_aeval_of_map_mul_right.size q₀ ≤ G^[i + 5] b := by
  obtain ⟨q₀, e, hs⟩ := solution_size_le_degree_add ν ρ fun k => h _ (Set.mem_range_self k)
  rw [weighted_size_eq_nat_degree] at hq
  exact ⟨q₀, e, hs.trans (hG.up (hG.step_succ_le_step hq) (by omega))⟩

theorem exists_common_pairing_cone {q : S[X][Y]} (h : ν.weighted_valuation_condition ρ (specialization_set q)) (hq : (weighted_degree_filtration_3 S).energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) :
    ∃ q₀ : R[X][Y], q₀.map (mapRingHom ρ) = q ∧ ν.energy_gap_le_perturbed_norm_sq.size q₀ ≤ G^[i + 5] b := by
  have hc : ∀ j, ∃ p : R[X], ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i + 2] b ∧ mapRingHom ρ p = q.coeff j := by
    intro j
    obtain ⟨p, e, hp⟩ := solution_size_le_degree_add ν ρ (q := q.coeff j) fun k => h _ ⟨(k, j), rfl⟩
    refine ⟨p, hp.trans ?_, by rw [coe_mapRingHom, e]⟩
    have h₁ := (weighted_degree_filtration_3 S).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hq j
    rw [weighted_size_eq_nat_degree] at h₁
    exact hG.step_succ_le_step h₁
  obtain ⟨q₀, e, hs⟩ := solution_size_le_degree_add ν.map_pow_and_aeval_of_map_mul_right (mapRingHom ρ) hc
  refine ⟨q₀, e, hs.trans ?_⟩
  have h₂ : q.natDegree ≤ G^[i] b := (weighted_degree_filtration_3 S).map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hq
  exact hG.up (hG.lev_100 (hG.up h₂ (by omega)) le_rfl) (by omega)

end WeightedRingFiltration.weighted_valuation_condition

variable {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData}
include hG

theorem BranchCoordinateData.UniformBasisBound.exists_branch_coordinate_data {t : BranchCoordinateData s S} (ht : t.UniformBasisBound (weighted_degree_filtration_3 S) (G^[i] b))
    (hs : s.UniformBasisBound (G^[i] b)) : ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : WeightedRingFiltration R) (ρ : R →+* S), ν.weighted_valuation_condition ρ Z →
        ∃ t₀ : BranchCoordinateData s R, t₀.map_abelian_variety_points ρ = t ∧ t₀.UniformBasisBound ν (G^[i + 5] b) := by
  refine ⟨Set.range t.core ∪ Set.range t.branch ∪
      Set.range (fun p : Σ k : ValuationUnitChart s.σ.g, Fin (two_mul_sub_one_mul_pred s.σ.g k.1) × degree_polynomial_data (k.1 * s.σ.eight_times_genus_sub_one ^ 2) =>
        t.left p.1 p.2.1 p.2.2) ∪ {t.U, t.size_le_2, t.q, t.computable_inv} ∪
      ⋃ η, specialization_set (t.polynomial_list_entry η) ∪ complex_coeff_set (t.denom η) ∪ complex_coeff_set (t.family_size_le η), ?_, ?_⟩
  · have hA := hG.encard_range_le_iterate (hs.model.card_chart_coefficients_le_iterate hG) t.core
    have hB := hG.encard_range_le_iterate (hG.up (hs.branch.card_root_variables_le_iterate hG) (by omega : i + 3 ≤ i + 16)) t.branch
    have hg := hs.model.prime_matrix_condition_of_siegel_geometry
    have hp := hs.model.genus_expression_le_iterate_add_three hG
    have hL : Nat.card (Σ k : ValuationUnitChart s.σ.g, Fin (two_mul_sub_one_mul_pred s.σ.g k.1) × degree_polynomial_data (k.1 * s.σ.eight_times_genus_sub_one ^ 2)) ≤
        G^[i + 16] b := by
      refine hG.up (hG.card_sigma_le_iterate (hG.up (card_valuation_unit_chart_le hG hg) (by omega : i + 6 ≤ i + 10)) fun k => ?_)
        (by omega)
      have hk := exponent_le_sum_exponent_of_injective hG hg k
      have hd : k.1 * s.σ.eight_times_genus_sub_one ^ 2 ≤ G^[i + 6] b :=
        hG.mat_101 (hG.up hk (by omega))
          (hG.pow_le_span_bounded_monomials (hG.up hp (by omega)) (show 2 ≤ G^[i + 4] b from hG.exists_uniform_auxiliary_threshold (by norm_num)))
      exact hG.card_prod_finset_le (hG.card_fin_le_iterate (hG.up (polynomial_index_le_iterate hG (i := i + 5) (hG.up hg (by omega)) hk)
        (by omega))) (hG.up (hG.degree_data_card_le_iterate hd) (by omega))
    have hC := hG.encard_range_le_iterate hL fun p => t.left p.1 p.2.1 p.2.2
    have hD : ({t.U, t.size_le_2, t.q, t.computable_inv} : Set S).encard ≤ (G^[i + 4] b : ℕ) :=
      hG.encard_insert_le_iterate _ (hG.encard_insert_le_iterate _ (hG.encard_insert_le_iterate _ (hG.encard_singleton_le_growth (i := i) _)))
    have hE : (⋃ η, specialization_set (t.polynomial_list_entry η) ∪ complex_coeff_set (t.denom η) ∪ complex_coeff_set (t.family_size_le η)).encard ≤
        (G^[i + 8] b : ℕ) := by
      refine hG.encard_union_le_iterate (hG.up (hs.card_polynomial_index_le_2 hG) (by omega)) fun η => ?_
      refine hG.encard_union_le_iterate_succ (hG.encard_union_le_iterate_succ ((weighted_degree_filtration_3 S).specialization_encard_le_iterate hG (ht.polynomial_list_entry η))
        (hG.encard_le_iterate_of_le ((weighted_degree_filtration_3 S).encard_complex_coeff_set_le hG (ht.denom η)) (by omega))) ?_
      exact hG.encard_le_iterate_of_le ((weighted_degree_filtration_3 S).encard_complex_coeff_set_le hG (ht.family_size_le η)) (by omega)
    have h₁ := hG.encard_union_le_iterate_succ hA hB
    have h₂ := hG.encard_union_le_iterate_succ h₁ (hG.encard_le_iterate_of_le hC (by omega))
    have h₃ := hG.encard_union_le_iterate_succ h₂ (hG.encard_le_iterate_of_le hD (by omega))
    exact hG.encard_le_iterate_of_le (hG.encard_union_le_iterate_succ h₃ (hG.encard_le_iterate_of_le hE (by omega))) (by omega)
  intro R _ ν ρ hρ
  choose core h_loc_9143 h_arg_10353 using fun l => hρ (t.core l) (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))
  choose branch h_loc_1534 h_arg_5841 using fun l => hρ (t.branch l) (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
  choose left hleft h_arg_9623 using fun k a c => hρ (t.left k a c) (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))
  obtain ⟨U, hU, log_104⟩ := hρ t.U (Or.inl (Or.inr (Or.inl rfl)))
  obtain ⟨size_le_2, hUinv, h_arg_5867⟩ := hρ t.size_le_2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨q, hq, eq⟩ := hρ t.q (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨computable_inv, h_loc_19775, h_arg_753⟩ := hρ t.computable_inv (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  choose cof h_arg_1544 h_loc_11972 using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩)).exists_common_pairing_cone hG (ht.polynomial_list_entry η)
  choose den h_arg_11718 hden using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩)).polynomial_relation_of_independent_subfamily hG (ht.denom η)
  choose exists_bounded_degree_coefficients h_arg_3334 hwit using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩)).polynomial_relation_of_independent_subfamily hG (ht.family_size_le η)
  have h₁ : 1 ≤ G^[i + 5] b := hG.one_le_log_norm_discr_sum (i := i + 4)
  refine ⟨⟨core, branch, left, U, size_le_2, q, computable_inv, cof, den, exists_bounded_degree_coefficients, t.index_le⟩, ?_, ?_⟩
  · simp only [BranchCoordinateData.map_abelian_variety_points, h_arg_10353, h_arg_5841, h_arg_9623, log_104, h_arg_5867, eq, h_arg_753, h_arg_1544, h_arg_11718, h_arg_3334]
  · exact ⟨fun l => (h_loc_9143 l).trans h₁, fun l => (h_loc_1534 l).trans h₁, fun k a c => (hleft k a c).trans h₁,
      hU.trans h₁, hUinv.trans h₁, hq.trans h₁, h_loc_19775.trans h₁, h_loc_11972, hden, hwit,
      fun η => hG.up (ht.index_le η) (by omega)⟩

end w_arith.scalar_extension_condition_1
