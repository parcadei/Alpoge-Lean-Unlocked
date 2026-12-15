module
public import P.SuccessorVectorDot_M33259

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem log_weight_insert_le (T : Finset (FinitePlace K)) (v : FinitePlace K) :
    Real.log (finite_place_finset_weight (insert v T)) ≤
      Real.log (finite_place_finset_weight T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have hN : ∀ v' : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v'.maximalIdeal.asIdeal : ℝ) := fun v' =>
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v'.maximalIdeal.ne_bot))
  have hpos : 0 < finite_place_finset_weight T := Finset.prod_pos fun v' _ => one_pos.trans_le (hN v')
  by_cases wed_100 : v ∈ T
  · rw [Finset.insert_eq_of_mem wed_100]
    linarith [Real.log_nonneg (hN v)]
  · unfold finite_place_finset_weight at hpos ⊢
    rw [Finset.prod_insert wed_100, Real.log_mul (one_pos.trans_le (hN v)).ne' hpos.ne']
    linarith

open Classical in
theorem finite_place_ideal_estimate : number_field_root_condition_2 := by
  intro K _ _ m hm y hy hu T hT v
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, v (y l) = finite_place_vector_value v y := exists_eq_ciSup_of_finite
  have hT' : ∀ v' : FinitePlace K, (∃ l l', v' (y l) ≠ v' (y l')) → v' ∈ insert v T :=
    fun v' h => Finset.mem_insert_of_mem (hT v' h)
  refine ⟨fun _ => (0 : Fin (m + 1)).succAbove,
    fun v' => (if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove,
    ⟨fun _ => successor_family_independent m 0,
      fun _ _ => successor_family_independent m _⟩, ?_, log_weight_insert_le T v⟩
  have hinf : ∀ w : InfinitePlace K, ∑ i : Fin m,
      (w.mult : ℝ) * Real.log (infiniteNorm_1 w y / w (successor_vector_family m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm_1 w y / w (y j)) := by
    intro w
    simp only [Fin.succAbove_zero_apply, successor_vector_dot]
  have hfin : ∀ v' : FinitePlace K, ∑ i : Fin m, Real.log (finite_place_vector_value v' y /
      v' (successor_vector_family m ((if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finite_place_vector_value v' y / v' (y j)) +
        if v' = v then Real.log (finite_place_vector_value v y / v (∑ l, y l)) else 0 := by
    intro v'
    have h := sum_succ_above_eq_sum_succ_add_sub
      (fun r => Real.log (finite_place_vector_value v' y / v' (successor_vector_family m r ⬝ᵥ y))) (if v' = v then l₀.succ else 0)
    rw [h]
    simp only [successor_vector_dot, successor_zero_dot_product]
    by_cases wed_100 : v' = v
    · rw [if_pos wed_100, if_pos wed_100, wed_100, successor_vector_dot, ← hl₀,
        div_self ((FinitePlace.pos_iff (w := v)).mpr (hy l₀)).ne', Real.log_one, sub_zero]
    · rw [if_neg wed_100, if_neg wed_100, successor_zero_dot_product, sub_self]
  have key := weighted_infinite_place_log_sum_bound y hy (insert v T) hT' hm0
  unfold linear_forms_place_weight affineHeight_1
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self v T), ← add_assoc, key]
  apply le_of_eq
  ring

end w_arith.Roth_1.Subspace_1
