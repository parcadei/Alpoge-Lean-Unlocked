module

public import P.MarkedEmbeddingCastSucc_M68495
public import P.SumBiUnionLe_M33863

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.BoundedResidueSums

open com_125 ExtendedRiemannHypothesis_1.BlockNormalForm

theorem fresh_integer_coordinate (ω : indexed_polynomial_family_parameter_condition) {k : ℕ} (ν : Fin k → ℤ) (h_inj_91 : Function.Injective ν) {H : ℝ} (hle_101 : 1 ≤ H)
    (h_arg_2908 : ∀ u, (|ν u| : ℝ) ≤ H) (s : ℤ) (h_le_8393 : (|s| : ℝ) ≤ H) (h_le_951 : ∀ u, s ≠ ν u) (v : ℤ)
    (wed_100 : v = 0 ∨ v = 1) (h_lt_346 : ∀ u, ν u ≠ v) (intermediate_field_valuation_condition_holds_3 : s ≠ v) :
    ω.hol_101 (((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / ω.Λ) fun P =>
      Function.Injective (fun u => ((PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v u : ℤ) : ZMod (P : ℕ))) ∧
      ∀ u, ((PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ)) := by
  classical
  have hle_124 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := ω.lambda_pos
  have h_inj_68 : Function.Injective (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [PrimeMeasureEstimates_5.marked_fiber_embedding_last, PrimeMeasureEstimates_5.marked_embedding_cast_succ] at hab
        exact absurd hab.symm (h_lt_346 b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [PrimeMeasureEstimates_5.marked_fiber_embedding_last, PrimeMeasureEstimates_5.marked_embedding_cast_succ] at hab
        exact absurd hab (h_lt_346 a)
      | cast b =>
        simp only [PrimeMeasureEstimates_5.marked_embedding_cast_succ] at hab
        rw [h_inj_91 hab]
  have hs : ∀ u : Fin (k + 1), s ≠ PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [PrimeMeasureEstimates_5.marked_fiber_embedding_last]; exact intermediate_field_valuation_condition_holds_3
    | cast u => rw [PrimeMeasureEstimates_5.marked_embedding_cast_succ]; exact h_le_951 u
  have hsN : s ∉ Finset.univ.image (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v) := by
    rw [Finset.mem_image]; rintro ⟨u, -, hu⟩; exact hs u hu.symm
  have h_loc_1383 : ∀ x ∈ Finset.univ.image (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v), |(x : ℝ)| ≤ H := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, -, rfl⟩ := hx
    induction u using Fin.lastCases with
    | last =>
      rw [PrimeMeasureEstimates_5.marked_fiber_embedding_last]
      rcases wed_100 with h | h <;> rw [h] <;> norm_num <;> linarith
    | cast u => rw [PrimeMeasureEstimates_5.marked_embedding_cast_succ]; exact h_arg_2908 u
  have hcard : (((Finset.univ.image (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v)).card : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
    have h1 : (Finset.univ.image (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v)).card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ.image (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v)).card : ℝ) ≤ k + 1 := by exact_mod_cast h1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (inj_on_outside_small_exception ω hle_101 h_loc_1383 hsN h_le_8393)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hle_124) hΛ.le)
    fun P _ hP => ⟨fun a b hab => h_inj_68 ?_, fun u hu => hs u ?_⟩
  · exact hP (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hab
  · exact (hP (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))) hu.symm)

theorem scale_estimate_of_bounds {T σ' lo exists_unit_intertwiner_2 S a P X : ℝ} (hT : 100 ≤ T) (h_le_6533 : 0 ≤ σ') (hle_130 : 0 ≤ lo) (hlo : lo ≤ σ' * T / 4)
    (hsn : exists_unit_intertwiner_2 ≤ T) (hS : S ≤ 4 * T ^ 2) (ha : a ≤ 6 * T ^ 2) (h_le_4943 : σ' * T * T ^ 4 ≤ X ^ 3)
    (h_loc_13603 : 0 ≤ exists_unit_intertwiner_2) (h_loc_18716 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ P) :
    8 * exists_unit_intertwiner_2 * (σ' * S + lo * a) ≤ P := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have evr_100 := mul_le_mul_of_nonneg_left hS h_le_6533
  have blm_100 := mul_le_mul_of_nonneg_left ha hle_130
  have def_100 := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 6 * T ^ 2 by positivity)
  have hI : σ' * S + lo * a ≤ 2 * (σ' * T ^ 3) := by
    have h5 : 0 ≤ σ' * T ^ 2 := by positivity
    have integral_polynomial_hypothesis_of_aux_conditions : σ' * T ^ 3 = T * (σ' * T ^ 2) := by ring
    have eval_zero_combination_eq_sq : σ' * T / 4 * (6 * T ^ 2) = 3 / 2 * (σ' * T ^ 3) := by ring
    have abv_100 := mul_le_mul_of_nonneg_right hT h5
    nlinarith only [evr_100, blm_100, def_100, h5, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, abv_100]
  have hS0 : 0 ≤ 2 * (σ' * T ^ 3) := by positivity
  have c1 := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 8 * exists_unit_intertwiner_2)
  have c2 := mul_le_mul_of_nonneg_right (show 8 * exists_unit_intertwiner_2 ≤ 8 * T by linarith) hS0
  refine c1.trans (c2.trans (h_loc_18716 _ (by positivity) ?_))
  have h5 : 0 ≤ σ' * T ^ 4 := by positivity
  have finite_prime_condition_of_max_valuation_diff : σ' * T * T ^ 4 = T * (σ' * T ^ 4) := by ring
  have eval_zero_combination_eq_sq : 2 * (8 * T * (2 * (σ' * T ^ 3))) = 32 * (σ' * T ^ 4) := by ring
  have abv_100 := mul_le_mul_of_nonneg_right hT h5
  nlinarith only [finite_prime_condition_of_max_valuation_diff, eval_zero_combination_eq_sq, h5, abv_100, h_le_4943]

end ExtendedRiemannHypothesis_1.BlockNormalForm.BoundedResidueSums
