import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem valued_linear_independence_criterion : independent_family_bound_1 := by
  intro GradedFractionGenerators K transfer_invariant_valuation_predicate L Ω F _ _ _ _ _ _ t ht X b S M hP n E hE q hq wed_100
  have cl := GradedFractionGenerators.has_100
  have hM := K.fill L Ω F t ht X b S M hP
  by_cases q0 : q = 0
  · rw [show M.cusp_norm_bounds X n q = 0 from funext fun i => by simp [q0, AnalyticLocalSection.cusp_norm_bounds, hP.toCompatibleValuationReductions.red_zero]]
    exact zero_mem _
  choose a1 a2 a3 u u0 u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun β => transfer_invariant_valuation_predicate L Ω F t ht X b S M hP β n q
  have sg := (K.skel L S).2.2.1
  have low : ∀ β x, M.Over x β → 0 ≤ x.valuation_pow_degree_le_of_total_degree_le (q * M.gen X β ^ n) + E x := fun β x hx => by
    have := (x.filtration_iff_le_valuation q0).1 ((mem_place_ring_iff cl).1 hq x)
    rw [a3 β q0 x hx]
    omega
  have inverse_matrix_relations : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ x, M.Over x β → E x = 0 := fun β hβ x hx =>
    by_contra fun c => hE x c (hx.elim (· ▸ hβ) (· ▸ S.adjoint_mem_iff.2 hβ))
  have mem : ∀ β ∈ S.filtration_data_of_injective_cast, q * M.gen X β ^ n ∈ M.Pol_101 β := fun β hβ =>
    ⟨fun x hx => Or.inr (by simpa [inverse_matrix_relations β hβ x hx] using low β x hx), a1 β ▸ wed_100 _, a2 β ▸ wed_100 _⟩
  have sum_109 : ∀ β : S.monodromy_comparison_condition, M.cusp_norm_bounds X n q β.1 ≠ 0 → M.red β.1 (q * M.gen X β ^ n) ≠ 0 ∧
      β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (q * M.gen X β ^ n)) =
        β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q β.1) + n * ((S.X β.1).K β.2 + S.component_divisor β.1 β.2) := fun β h => by
    have h1 := mul_ne_zero h (zpow_ne_zero n (sg β).1)
    rw [triple_sub_one_mul_eq_zero β (wed_100 _), cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ h1 (u0 β), cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ h (zpow_ne_zero n (sg β).1),
      β.2.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 (sg β).1, (sg β).2, u1, add_zero]
    exact ⟨mul_ne_zero h1 (u0 β), rfl⟩
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ β ∈ S.filtration_data_of_injective_cast, β.2.val (M.cusp_norm_bounds X n q β.1 * S.gen β ^ n) = β.2.val (M.red β.1 (q * M.gen X β ^ n)) :=
    fun β hβ => by
      rw [← mul_div_cancel_right₀ (_ * _) (u0 β), ← triple_sub_one_mul_eq_zero β (wed_100 _),
        β.2.val_aeval_div cl (hM.value β _ (mem β hβ)).1 (u0 β) (u1 β), mem_subfield_of_algebraic_sequence β hβ, div_one]
  refine Submodule.subset_span ⟨fun i => (mem_place_ring_iff cl).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
  · obtain ⟨tendsto_inv_pow_at_top_zero, e⟩ := sum_109 ⟨i, P⟩ h0
    suffices 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (M.red i (q * M.gen X ⟨i, P⟩ ^ n)) + M.exi_113 ⟨i, P⟩ E by
      rw [Finsupp.add_apply, Finsupp.smul_apply, M.push_eq_fiber_sum, smul_eq_mul]
      simp only [] at e
      linarith
    by_cases hβ : (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast
    · rw [M.specialized_divisor_zero_off_support fun x hx c => hE x (Finsupp.mem_support_iff.1 hx) (c ▸ hβ), add_zero]
      exact (P.filtration_iff_le_valuation tendsto_inv_pow_at_top_zero).1 (hM.value _ _ (mem _ hβ)).1
    · have v1 := (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero (a1 ⟨i, P⟩ ▸ wed_100 i)).2 tendsto_inv_pow_at_top_zero
      replace low := low ⟨i, P⟩
      generalize q * M.gen X ⟨i, P⟩ ^ n = a at *
      have a0 : a ≠ 0 := fun h => by simp [h] at v1
      have e1 := hM.slope ⟨i, P⟩ a 1 1 (by rwa [one_smul]) (by rwa [S.not_mem_iff_fixed.1 hβ, one_smul])
      have e2 := M.divisor_fiber_sum_decomposition (hol_100 Ω a) ⟨i, P⟩
      simp only [if_neg hβ, add_zero, holomorphic_order_eq_valuation_exponent cl.algebraic_relation a0, one_smul] at e1 e2
      have spe_100 : M.exi_113 ⟨i, P⟩ (hol_100 Ω a + E) = M.exi_113 ⟨i, P⟩ (hol_100 Ω a) + M.exi_113 ⟨i, P⟩ E :=
        Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
      rw [← e1, e2, ← spe_100]
      refine Finset.sum_nonneg fun x _ => ?_
      simp only [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent cl.algebraic_relation a0]
      split_ifs with c
      exacts [low x (Or.inl c), le_rfl]
  · have hβ' := S.adjoint_mem_iff.2 hβ
    rw [eigenvalue_valuation_eq_of_integral_left_mul β hβ, eigenvalue_valuation_eq_of_integral_left_mul _ hβ', hM.reduction_val_transport b.2.1 (mem β hβ), ← Place_1.exists_integral_fraction_of_valuation_le_one _ cl _ (hM.value _ _ (mem _ hβ')).1,
      ← (residue_algebra_map_mul hM (square_corner_bounds_algebra_map _) (mem _ hβ').2.1).2, (K.finite_valuation_condition_8 L Ω F t ht X b S M hP β hβ).1, Algebra.smul_def,
      map_zpow₀, map_zpow₀, mul_left_comm, ← mul_zpow]
    simp

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
