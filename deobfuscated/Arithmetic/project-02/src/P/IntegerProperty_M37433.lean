import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem integer_property : dedekind_condition_of_valuation_restriction := by
  intro c hA hB hI hT h_mem_380 hS hL L Ω F _ _ _ _ _ _ t ht hg C p hp h_loc_21325 a a' n α α' ha' ha hF hN hN'
  have ad : ∀ m : ℤ, 2 ≤ m → is_bounded_subspace (C.ν m) (C.X.R m 0) := fun m hm => (hB L Ω F t ht hg C m hm).1
  have h1 := ad a (by omega)
  have h2 := ad a' (by omega)
  have hτ := h_mem_380 Ω F F L t ht _ _ _ _ h1 h2
  have e0 : rel_101 C.X a a' 0 = box (C.X.R a 0) (C.X.R a' 0) := by rw [rel_101, eq_zero_of_valuation_independence, inf_top_eq]
  have h_loc_15485 := (hA.degree L Ω t ht F F (F ⊗[Ω] F)).tensor _ _ _ (TensorProduct.mk Ω F F) _ _ α α' h1 h2 hτ
    (fun b v wed_100 v' hv' => (hT Ω F F b.1 _ _ _ _ (h1.1 b) (h2.1 b)).2.2 v wed_100 v' hv') hN hN'
  have := hS Ω (F ⊗[Ω] F) F L t ht _ (fun i => C.ν (a + a' + i)) (rel_101 C.X a a') (exists_congruent_lift_of_small_coordinates C.X.D) p
    (fun i => ((i * (i - a) : ℕ) : ℝ) / 2) (α + α') n (e0 ▸ hτ) (fun i => by rw [rel_101, filtration_inf_ker, rel_101, inf_assoc])
    (e0 ▸ h_loc_15485) hp fun i hi => by
      rw [hF i hi]
      exact ⟨ad _ (by omega), fun b => hL L Ω F t ht C.X b hg _ (h_loc_21325 b) a a' i ha' ha (hF i hi)⟩
  refine this.trans (add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  · rw [hF i (Finset.mem_range.1 hi)]
  · have rk : ∀ m : ℕ, 2 ≤ m → (finrank Ω (C.X.R m 0) : ℝ) ≤ 2 * prime_matrix_condition_of_siegel_geometry Ω F * m := by
      intro m hm
      have hd : ((m : ℤ) • C.X.K + 0).finrank_adjoin_le_card_of_galois_labels = m * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) := by rw [add_zero, galois_rank_mul, c.algebraic_extension_condition_2]
      have hg' : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have := c.field_algebra_condition_16 Ω F _ (by rw [hd]; nlinarith)
      rw [hd] at this
      have h' : (finrank Ω (C.X.R m 0) : ℤ) ≤ 2 * prime_matrix_condition_of_siegel_geometry Ω F * m := by
        unfold Frame.R
        nlinarith
      exact_mod_cast h'
    rw [e0, ((hI Ω F F _).2 _).1]
    push_cast
    refine (mul_le_mul (rk a (by omega)) (rk a' (by omega)) (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
