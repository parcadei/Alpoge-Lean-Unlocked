import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem valued_extension_of_finite_support : valuation_frame_condition_1 := by
  intro T h_loc_12207 hW h_loc_21030 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS E hE
  have hC := T.exists_map_of_projective_relations.has_100
  have hP := hM.pre
  have sk := T.loc.skel L S
  have transfer_invariant_valuation_predicate := T.exists_map_of_projective_relations.form.valuation_independence_1 L Ω F t hB X b S M hP
  have block_diagonal_adjoint := (h_loc_12207 L Ω F t hB X b S M hP 15).1
  have wr := (hW L Ω F t hB X b S M hP).1
  have en : ∀ {β}, β ∈ S.level_seven_fiber_relations ↔ β ∈ S.filtration_data_of_injective_cast ∧ 0 < S.d β.1 := Finset.mem_filter
  have h_loc_1262 : ∀ (γ : S.monodromy_comparison_condition) (y : S.K γ.1), y ≠ 0 → γ.2.valuation_pow_degree_le_of_total_degree_le y = 0 → γ.2.val y ≠ 0 := fun γ y h0 h =>
    (γ.2.value_ne_zero_iff_order_eq_zero hC h0 ((γ.2.filtration_iff_le_valuation h0).mpr h.ge)).mpr h
  have key : ∀ q ∈ exists_ball_differentiable_scaled_chart X b.1 15, ∀ γ : S.monodromy_comparison_condition, ∃ u : S.K γ.1, u ≠ 0 ∧ γ.2.valuation_pow_degree_le_of_total_degree_le u = 0 ∧
      local_sections_eq_near_of_eq X M 15 γ q = M.cusp_norm_bounds X ((15 : ℕ) : ℤ) q γ.1 * S.gen γ ^ ((15 : ℕ) : ℤ) * u := by
    intro q hq γ
    obtain ⟨u, u0, u1, -, hu⟩ := (transfer_invariant_valuation_predicate γ ((15 : ℕ) : ℤ) q).2.2.2
    have e1 := (transfer_invariant_valuation_predicate γ ((15 : ℕ) : ℤ) q).1
    rw [zpow_natCast] at e1 hu
    exact ⟨u, u0, u1, hu (e1 ▸ ((block_diagonal_adjoint q).mp hq γ).2.1)⟩
  have h_mem_604 : ∀ q ∈ exists_ball_differentiable_scaled_chart X b.1 15, ∀ γ : S.monodromy_comparison_condition, local_sections_eq_near_of_eq X M 15 γ q ≠ 0 → M.cusp_norm_bounds X ((15 : ℕ) : ℤ) q γ.1 ≠ 0 := by
    intro q hq γ h h0
    obtain ⟨u, -, -, e⟩ := key q hq γ
    exact h (by rw [e, h0, zero_mul, zero_mul])
  let pt : S.ι → S.monodromy_comparison_condition := fun i => ⟨i, (S.unmarked_fiber_infinite hC.algebraic_field_condition_1 i).nonempty.some⟩
  have graded_fraction_relation_of_inequalities : ∀ i, pt i ∉ S.filtration_data_of_injective_cast := fun i => (S.unmarked_fiber_infinite hC.algebraic_field_condition_1 i).nonempty.some_mem
  let Z₁ : Finset S.monodromy_comparison_condition := S.level_seven_fiber_relations ∪ (Finset.univ.filter fun i => 0 < S.d i).image pt
  have pt₁ : ∀ i, 0 < S.d i → pt i ∈ Z₁ := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have h_loc_16244 : ∀ γ ∈ Z₁, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp h).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  obtain ⟨s, hs, hs1, -⟩ := h_loc_21030 L Ω F t hB hg X b S M hM hS Z₁ h_loc_16244
  have h_loc_3816 := (wr s hs).1
  have h_lt_847 : ∀ i, 0 < S.d i → M.cusp_norm_bounds X ((15 : ℕ) : ℤ) s i ≠ 0 := fun i hi =>
    h_mem_604 s h_loc_3816 (pt i) (hs1 (pt i) (pt₁ i hi)).1
  let A : ∀ i, Set (Place_1 L (S.K i)) := fun i =>
    {P | 0 < S.d i ∧ (P.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X ((15 : ℕ) : ℤ) s i) ≠ 0 ∨ ((S.X i).K + S.component_divisor i) P ≠ 0)}
  have hA : ∀ i, (A i).Finite := by
    intro i
    by_cases hi : 0 < S.d i
    · refine ((hC.algebraic_relation L (S.K i) _ (h_lt_847 i hi)).union
        ((S.X i).K + S.component_divisor i).support.finite_toSet).subset ?_
      rintro P ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Finsupp.mem_support_iff.mpr h)
    · exact Set.finite_empty.subset fun P hP => hi hP.1
  let integral_matrix_candidates : Set S.monodromy_comparison_condition := {γ | γ ∉ S.filtration_data_of_injective_cast ∧ 0 < S.d γ.1 ∧ γ.2.val (local_sections_eq_near_of_eq X M 15 γ s) = 0}
  have h_le_7113 : integral_matrix_candidates.Finite := by
    refine (Set.finite_iUnion fun i => (hA i).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨-, hd, wed_100⟩
    refine Set.mem_iUnion.mpr ⟨i, P, ⟨hd, ?_⟩, rfl⟩
    by_contra hc
    push Not at hc
    obtain ⟨u, u0, u1, e⟩ := key s h_loc_3816 ⟨i, P⟩
    obtain ⟨symmetric_shear_conjugation, g1⟩ := sk.2.2.1 ⟨i, P⟩
    have tendsto_inv_pow_at_top_zero := h_lt_847 i hd
    have h2 : (S.X i).K P + S.component_divisor i P = 0 := by simpa using hc.2
    have m0 : M.cusp_norm_bounds X ((15 : ℕ) : ℤ) s i * S.gen ⟨i, P⟩ ^ ((15 : ℕ) : ℤ) ≠ 0 :=
      mul_ne_zero tendsto_inv_pow_at_top_zero (zpow_ne_zero _ symmetric_shear_conjugation)
    refine h_loc_1262 ⟨i, P⟩ _ ?_ ?_ wed_100
    · rw [e]
      exact mul_ne_zero m0 u0
    · rw [e, hC.intermediate_field_polynomial_condition_holds_6 _ _ P _ _ m0 u0, hC.intermediate_field_polynomial_condition_holds_6 _ _ P _ _ tendsto_inv_pow_at_top_zero (zpow_ne_zero _ symmetric_shear_conjugation),
        P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 symmetric_shear_conjugation]
      simp only at g1
      rw [g1, h2, u1, hc.1]
      simp
  let Z₂ : Finset S.monodromy_comparison_condition := (S.level_seven_fiber_relations \ E) ∪ h_le_7113.toFinset
  have h_loc_9389 : ∀ γ ∈ Z₂, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp (Finset.mem_sdiff.mp h).1).2
    · exact ((h_le_7113.mem_toFinset).mp h).2.1
  obtain ⟨r, hr, hr1, rea_104⟩ := h_loc_21030 L Ω F t hB hg X b S M hM hS Z₂ h_loc_9389
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < S.d i := by
    by_contra h
    push Not at h
    have h1 := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [T.loc.degree L Ω F t hB X b S M hP] at h1
    omega
  have s0 : s ≠ 0 := by
    rintro rfl
    apply (hs1 (pt i₀) (pt₁ i₀ hi₀)).1
    simp only [local_sections_eq_near_of_eq, zero_mul]
    exact hM.toCompatibleValuationReductions.red_zero _
  have sum_109 : ∀ β ∈ S.level_seven_fiber_relations, ∀ y : S.K β.1, weighted_order_bound β y → β.2.valuation_pow_degree_le_of_total_degree_le y = 1 := fun β hβ y h => by
    simpa [(en.mp hβ).1] using h.2
  refine ⟨s, hs, r, hr, ⟨⟨h_loc_3816, (wr r hr).1, s0⟩, fun β hβ => ⟨(wr s hs).2 β hβ, (wr r hr).2 β hβ⟩,
    fun β hβ => ⟨?_, ?_⟩, fun β hβ hle_121 => ⟨?_, ?_⟩, fun β hn hd => ?_⟩⟩
  · exact sum_109 β (hE hβ) _ (hs1 β (Finset.mem_union_left _ (hE hβ)))
  · refine rea_104 β (en.mp (hE hβ)).1 fun h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 hβ
    · exact ((h_le_7113.mem_toFinset).mp h).1 (en.mp (hE hβ)).1
  · exact sum_109 β hβ _ (hs1 β (Finset.mem_union_left _ hβ))
  · exact sum_109 β hβ _ (hr1 β (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hβ, hle_121⟩)))
  · by_cases wed_100 : β.2.val (local_sections_eq_near_of_eq X M 15 β s) = 0
    · right
      have h := hr1 β (Finset.mem_union_right _ ((h_le_7113.mem_toFinset).mpr ⟨hn, hd, wed_100⟩))
      exact h_loc_1262 β _ h.1 (by simpa [hn] using h.2)
    · exact Or.inl wed_100

end w_arith.ValuedFieldExtensions_5.Loc
