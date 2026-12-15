import P.CommonValuationCriteria_M26430

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.ValuationDeterminant

open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem valuation_smul_basis {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V} (h : valued_family_condition b ν e) (k : Fin r) (a : Ω) :
    ν (a • e k) = b a := by
  have := h (Pi.single k a)
  simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.le_sup_of_le (Finset.mem_univ k) (by simp))
  by_cases hi : i = k
  · simp [hi]
  · simp [hi]

theorem valuation_det_le_mul_prod {s : ℕ} (M : Matrix (Fin s) (Fin s) Ω) (c : Fin s → ℝ≥0) (h : ∀ i j, b (M i j) ≤ c j) :
    b M.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun π _ => ?_
  have hp : b (∏ i, M (π i) i) ≤ ∏ j, c j := by
    rw [map_prod]
    exact Finset.prod_le_prod fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> rw [h1]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, Valuation.map_neg]

end w_arith.IntermediateFieldIndependence_2.ValuationDeterminant

namespace w_arith.IntermediateFieldIndependence_2

open ValuationDeterminant
open scoped NNReal

theorem valuation_matrix_extension : common_intermediate_field_valuation_condition := by
  intro _ h_arg_4230 Ω V _ _ _ b ν ν' W s l c σ hν hν' hle hc hσ hD
  obtain ⟨r, e, c', hlo_136, h_loc_1051, h_loc_6880, h_loc_14014⟩ := h_arg_4230 Ω V b ν ν' W hν hν'
  rw [h_loc_14014]
  set D := (Matrix.of fun i j => l j (σ i)).det
  set f : Fin r → V := fun k => c' k • e k
  have h_le_6316 : ∀ k, e k ∈ W := fun k => hlo_136 ▸ Submodule.subset_span ⟨k, rfl⟩
  have h_mem_1994 : ∀ k, f k ∈ W := fun k => W.smul_mem _ (h_le_6316 k)
  have hf1 : ∀ k, ν' (f k) = 1 := fun k => by
    simpa using valuation_smul_basis h_loc_6880 k 1
  have h_le_2307 : ∀ k, b (c' k) ≤ 1 := fun k => by
    rw [← valuation_smul_basis h_loc_1051 k, ← hf1 k]
    exact hle _ (h_mem_1994 k)
  have h_ne_zero_1184 : ∀ k, c' k ≠ 0 := fun k hk => by
    have h1 := valuation_smul_basis h_loc_6880 k 1
    have h0 := valuation_smul_basis h_loc_6880 k 0
    simp only [one_smul, zero_smul, map_one, map_zero] at h1 h0
    simp only [f, hk, zero_smul] at h1
    exact one_ne_zero (h1.symm.trans h0)
  have height_matrix_bound_of_local_estimates : ∀ j k, b (l j (f k)) ≤ c j := fun j k => by
    simpa [hf1 k] using (hc j).2 _ (h_mem_1994 k)
  have hS : ∀ i, ∃ S : Fin r → Ω, ∑ k, S k • e k = σ i := fun i => by
    rw [← Submodule.mem_span_range_iff_exists_fun, hlo_136]
    exact (hσ i).1
  choose S h_loc_17533 using hS
  have hS1 : ∀ i k, b (S i k) ≤ 1 := fun i k => by
    refine le_trans ?_ (hσ i).2
    rw [← h_loc_17533 i, h_loc_1051 (S i)]
    exact Finset.le_sup (f := fun k => b (S i k)) (Finset.mem_univ k)
  let A := Matrix.detRowAlternating.compLinearMap (LinearMap.pi l)
  have hg : ∀ g : Fin s → Fin r, Function.Injective g →
      b (A (fun i => e (g i)) * ∏ k, c' k) ≤ ∏ j, c j := by
    intro g hgi
    have h_finite_2 : (∏ i, c' (g i)) * A (fun i => e (g i)) = A (fun i => f (g i)) := by
      rw [← smul_eq_mul]
      exact (A.toMultilinearMap.map_smul_univ _ _).symm
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image g),
      Finset.prod_image fun x _ y _ h => hgi h, ← mul_assoc, mul_comm (A _), h_finite_2, map_mul, map_prod]
    calc _ ≤ (∏ j, c j) * 1 :=
          mul_le_mul' (valuation_det_le_mul_prod _ c fun i j => height_matrix_bound_of_local_estimates j (g i))
            (Finset.prod_le_one fun k _ => h_le_2307 k)
      _ = _ := mul_one _
  have h_loc_2216 : D = ∑ g : Fin s → Fin r, (∏ i, S i (g i)) * A (fun i => e (g i)) := by
    show A σ = _
    have h_loc_10511 : σ = fun i => ∑ k, S i k • e k := funext fun i => (h_loc_17533 i).symm
    rw [h_loc_10511]
    show A.toMultilinearMap _ = _
    rw [A.toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [A.toMultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have H : b (D * ∏ k, c' k) ≤ ∏ j, c j := by
    rw [h_loc_2216, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun g _ => ?_
    by_cases hgi : Function.Injective g
    · rw [mul_assoc, map_mul]
      calc _ ≤ 1 * ∏ j, c j :=
            mul_le_mul' (by
              rw [map_prod]
              exact Finset.prod_le_one fun i _ => hS1 i (g i)) (hg g hgi)
        _ = _ := one_mul _
    · rw [A.map_eq_zero_of_not_injective (fun i => e (g i))
        fun h => hgi (Function.Injective.of_comp (f := e) h)]
      simp
  have hlt_101 : (0 : ℝ) < b D := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 hD))
  have h_loc_25093 : ∀ k, (0 : ℝ) < b (c' k) := fun k =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 (h_ne_zero_1184 k)))
  rw [map_mul, map_prod] at H
  have H' : (b D : ℝ) * ∏ k, (b (c' k) : ℝ) ≤ ∏ j, (c j : ℝ) := by exact_mod_cast H
  have hl := Real.log_le_log (mul_pos hlt_101 (Finset.prod_pos fun k _ => h_loc_25093 k)) H'
  rw [Real.log_mul hlt_101.ne' (Finset.prod_pos fun k _ => h_loc_25093 k).ne',
    Real.log_prod fun k _ => (h_loc_25093 k).ne',
    Real.log_prod fun j _ => (NNReal.coe_pos.2 (hc j).1).ne'] at hl
  simp only [eta_100]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  linarith

end w_arith.IntermediateFieldIndependence_2
