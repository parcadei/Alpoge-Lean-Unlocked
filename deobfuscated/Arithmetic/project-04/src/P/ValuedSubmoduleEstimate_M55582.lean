import P.TransferOfSurjectiveReindexing_M53535
import P.ValuationHeightTransfer_M69745

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition
open w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction (alg_of_size_inv_1 bounded_quotient_algebraic_size)

theorem valued_submodule_estimate : compatibility_hypothesis_1 := by
  intro present dual ext pole G G' hL exists_bihomogeneous_coordinates global_valuation_condition_holds_1 alg model s n m N r X e t hs he ht hm f hfe exh_100 O hO
  have hG := hL.1
  obtain ⟨k, x, T, h₀, hx, top, hT, extended_function_family⟩ := present.witt_level_evaluation X hs
  have h₁ : s ≤ G (G s) := hG.le_iterate_of_growth 2 s
  have h₂ : 2 * s + 2 ≤ G (G s) := linear_le_window_iterate hG s
  obtain ⟨hP, hD⟩ := Mie_100.unit_decomposition_admissible h₀ hx top hT (s := G (G s)) ⟨extended_function_family.1.trans h₂, fun b => alg_111 h₂ (extended_function_family.2 b)⟩
  have hn : n ≤ G' s := hL.le (i := 0) hs.2.1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨x ∘ T, ⟨hn, fun i => alg_111 (hL.le (i := 2) h₂ (by norm_num)) (extended_function_family.2 _)⟩, by simp [Mie_100.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have five_dimensional_bracket : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : FinitelyIndexedField := ⟨X.K, Fin n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := valuation_height_transfer dual ext pole hG exists_bihomogeneous_coordinates global_valuation_condition_holds_1 alg model hP hD (hm.trans h₁) (b := (e i)⁻¹)
    (hT ▸ alg_111 (hG.weight_lt_of_boundary_bound _).le (alg_of_size_inv_1 exists_bihomogeneous_coordinates E (he.2 i))) (inv_ne_zero five_dimensional_bracket) O hO.1
    (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hT ▸ bounded_quotient_algebraic_size hG exists_bihomogeneous_coordinates E (he.2 j) (he.2 i), ?_⟩)
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi j) zero_le) hf
    fun O₁ h h' => by
      simpa only [Mie_100.jacobian_eq_derivation_height, Mie_100.Le] using
        exh_100 O₁ h ⟨h.1, fun j => h' _ (hO.2 j) (hT ▸ alg_111 h₁ (ht.2 j))⟩
  exact ⟨u, ⟨hn, fun l => alg_111 (hL.le (i := 8) le_rfl (by norm_num)) (hT ▸ hu l)⟩,
    by simpa only [Mie_100.jacobian_eq_derivation_height, Mie_100.Le] using hle⟩

end w_arith.PolynomialLinearAlgebra_1.Cone
