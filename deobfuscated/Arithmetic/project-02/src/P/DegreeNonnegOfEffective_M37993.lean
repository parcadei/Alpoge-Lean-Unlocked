import P.CutOutInWeight_M09808
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module

namespace FinsuppSubmoduleSpan

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
theorem degree_nonneg_of_effective {D : CartierDivisor k F} (h : 0 ≤ D) : 0 ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  exact Finset.sum_nonneg fun P _ => Finsupp.le_def.mp h P

omit [IsCurveFunctionField k F] in
theorem weight_single_1 (P : Place_1 k F) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P (1 : ℤ) : CartierDivisor k F) = 1 := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_single_index rfl

theorem exists_elimination_subinterval {D : CartierDivisor k F} (hD : 0 ≤ D) :
    ∀ n : ℕ, (n : ℤ) ≤ D.finrank_adjoin_le_card_of_galois_labels → ∃ D' : CartierDivisor k F, 0 ≤ D' ∧ D' ≤ D ∧ D'.finrank_adjoin_le_card_of_galois_labels = n := by
  classical
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, le_rfl, hD, by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]⟩
  | succ n ih =>
    intro hn
    push_cast at hn
    obtain ⟨D', h0, hle, exists_weighted_homogeneous_monic_relation⟩ := ih (by omega)
    obtain ⟨P, hP⟩ : ∃ P, D' P < D P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have h_loc_5482 : D' = D := le_antisymm hle (Finsupp.le_def.mpr hc)
      rw [h_loc_5482] at exists_weighted_homogeneous_monic_relation
      omega
    refine ⟨D' + Finsupp.single P 1, ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp h0 Q
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp hle Q
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    · rw [CartierDivisor.support_partial_degree_add, exists_weighted_homogeneous_monic_relation, weight_single_1]
      push_cast
      ring

end FinsuppSubmoduleSpan

open FinsuppSubmoduleSpan in
theorem valuation_of_finsupp_span : valued_field_density_condition := by
  intro hL k F _ _ _ _ X U c hU hdim hc
  have : FiniteDimensional k (X.R 2 0) := hL.field_algebra_condition_18 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hpos : 0 < finrank k U := by omega
  let b : Fin (finrank k U) → F := fun i => (Module.finBasis k U i : F)
  have analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0 := fun i h =>
    (Module.finBasis k U).ne_zero i (Subtype.ext (by simpa [b] using h))
  have h_subset_15 : ∀ i, b i ∈ U := fun i => (Module.finBasis k U i).2
  have eva_108 : (Finset.univ : Finset (Fin (finrank k U))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let φ : Place_1 k F → ℤ := fun P => Finset.univ.sup' eva_108 fun i => -P.valuation_pow_degree_le_of_total_degree_le (b i)
  have hφ : (Function.support φ).Finite := by
    refine (Set.finite_iUnion fun i => hL.algebraic_relation k F (b i) (analytic_polynomial_condition_of_special_linear i)).subset ?_
    intro P hP
    simp only [Set.mem_iUnion]
    by_contra szp_100
    have h_mem_2285 : ∀ i, P.valuation_pow_degree_le_of_total_degree_le (b i) = 0 := fun i => by
      by_contra h
      exact szp_100 ⟨i, h⟩
    apply hP
    simp only [φ, h_mem_2285, neg_zero, Finset.sup'_const]
  let E : CartierDivisor k F := CartierDivisor.witt_vector_of_family φ
  have hE : ∀ P, E P = φ P := CartierDivisor.divisor_of_function_apply φ hφ
  have has_independent_restrictions : ∀ P i, -P.valuation_pow_degree_le_of_total_degree_le (b i) ≤ E P := fun P i => by
    rw [hE]
    exact Finset.le_sup' (fun i => -P.valuation_pow_degree_le_of_total_degree_le (b i)) (Finset.mem_univ i)
  have h_exists_82 : ∀ P, ∃ i, E P = -P.valuation_pow_degree_le_of_total_degree_le (b i) := fun P => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' eva_108 fun i => -P.valuation_pow_degree_le_of_total_degree_le (b i)
    exact ⟨i, (hE P).trans hi⟩
  have h_mem_701 : ∀ i, b i ∈ galois_double_theta_translate k E := fun i => by
    rw [hL.algebraic_extension_condition_1]
    intro P
    exact Or.inr (by have := has_independent_restrictions P i; omega)
  have h_le_2338 : U ≤ galois_double_theta_translate k E := by
    intro u hu
    have h' := congrArg Subtype.val ((Module.finBasis k U).sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_mem_701 i)
  have h_le_5250 : E ≤ (2 : ℤ) • X.K := by
    rw [Finsupp.le_def]
    intro P
    obtain ⟨i, hi⟩ := h_exists_82 P
    have hm : b i ∈ galois_double_theta_translate k ((2 : ℤ) • X.K + 0) := hU (h_subset_15 i)
    have h1 := (((hL.algebraic_extension_condition_1 k F _ _).mp hm) P).resolve_left (analytic_polynomial_condition_of_special_linear i)
    simp only [add_zero] at h1
    omega
  have h_loc_4770 : ((2 : ℤ) • X.K).finrank_adjoin_le_card_of_galois_labels = 4 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 4 := by
    rw [CartierDivisor.integral_relation_over_fraction_field, hL.algebraic_extension_condition_2 k F X]
    ring
  have hD0 : 0 ≤ (2 : ℤ) • X.K - E := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp h_le_5250 P
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h_loc_13957 : E.finrank_adjoin_le_card_of_galois_labels ≤ 4 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 4 := by
    have := degree_nonneg_of_effective hD0
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, h_loc_4770] at this
    omega
  refine ⟨E, ⟨h_le_2338, fun P => ?_⟩, ?_, h_loc_13957⟩
  · obtain ⟨i, hi⟩ := h_exists_82 P
    exact ⟨b i, h_subset_15 i, analytic_polynomial_condition_of_special_linear i, by omega⟩
  by_contra hlt
  obtain ⟨D, h0, hle, exists_weighted_homogeneous_monic_relation⟩ := exists_elimination_subinterval hD0 (c + 1) (by
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, h_loc_4770]
    push_cast
    omega)
  have h_lt_1275 : E ≤ (2 : ℤ) • X.K - D := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hle P
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
    omega
  have h_le_8723 : U ≤ galois_double_theta_translate k ((2 : ℤ) • X.K - D) := h_le_2338.trans (theta_translate_mono hL.algebraic_extension_condition_1 h_lt_1275)
  have h_loc_2402 : ((2 : ℤ) • X.K - D).finrank_adjoin_le_card_of_galois_labels = 4 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 4 - (c + 1) := by
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, h_loc_4770, exists_weighted_homogeneous_monic_relation]
    push_cast
    ring
  have h_le_986 := hL.field_algebra_condition_16 k F ((2 : ℤ) • X.K - D) (by rw [h_loc_2402]; omega)
  have : FiniteDimensional k (galois_double_theta_translate k ((2 : ℤ) • X.K - D)) := hL.field_algebra_condition_18 k F _
  have hmono := Submodule.finrank_mono h_le_8723
  rw [h_loc_2402] at h_le_986
  have : (finrank k U : ℤ) ≤ finrank k (galois_double_theta_translate k ((2 : ℤ) • X.K - D)) := by exact_mod_cast hmono
  omega

end w_arith.IntermediateFieldIndependence_2.Pair
