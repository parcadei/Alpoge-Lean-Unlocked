module
public import P.SelectedPolynomialValues_M28522
public import P.FinitePlaceSumLe_M40724

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem successor_family_independent (m : ℕ) (k : Fin (m + 1)) :
    LinearIndependent K fun i => successor_vector_family (K := K) m (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, h_loc_16545, h_le_3485⟩ : ∃ G : Fin (m + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • successor_vector_family (K := K) m r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, h_loc_16545, zero_smul, zero_add]
    simpa only [h_le_3485] using hg
  have h_loc_18213 : ∀ j : Fin m, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, successor_vector_family, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ h_loc_16545
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := h_loc_18213 s
      rw [h_loc_16545, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := h_loc_18213 j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← h_le_3485 i]
  exact hG _

theorem successor_zero_dot_product {m : ℕ} (y : Fin m → K) : successor_vector_family m 0 ⬝ᵥ y = ∑ l, y l := by
  simp [dotProduct, successor_vector_family]

theorem successor_vector_dot {m : ℕ} (y : Fin m → K) (j : Fin m) :
    successor_vector_family m j.succ ⬝ᵥ y = y j := by
  simp [dotProduct, successor_vector_family, Fin.succ_ne_zero, Fin.succ_inj]

theorem sum_succ_above_eq_sum_succ_add_sub {m : ℕ} (F : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    ∑ i : Fin m, F (p.succAbove i) = ∑ j : Fin m, F j.succ + (F 0 - F p) := by
  have h1 := Fin.sum_univ_succAbove F p
  have h2 := Fin.sum_univ_succ F
  linarith

theorem weighted_infinite_place_log_sum_bound {m : ℕ} (y : Fin m → K) (hy : ∀ l, y l ≠ 0)
    (T : Finset (FinitePlace K)) (hT : ∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T)
    (hm : 0 < m) :
    (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm_1 w y / w (y j))) +
      ∑ v ∈ T, ∑ j : Fin m, Real.log (finite_place_vector_value v y / v (y j)) = m * Real.log (relativeLogHeight_1 y) := by
  classical
  let U : Finset (FinitePlace K) := T ∪ Finset.univ.biUnion fun l =>
    (show (Function.mulSupport fun v : FinitePlace K => v (y l)).Finite from
      FinitePlace.hasFiniteMulSupport (hy l)).toFinset
  have hTU : T ⊆ U := Finset.subset_union_left
  have hU : ∀ l, ∀ v, v ∉ U → v (y l) = 1 := by
    intro l v wed_100
    by_contra h
    exact wed_100 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simpa using h⟩))
  have hy0 : y ≠ 0 := fun h => hy ⟨0, hm⟩ (congrFun h _)
  have hI : ∀ w : InfinitePlace K, 0 < infiniteNorm_1 w y := fun w =>
    (InfinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) ⟨0, hm⟩)
  have hF : ∀ v : FinitePlace K, 0 < finite_place_vector_value v y := fun v =>
    (FinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) ⟨0, hm⟩)
  have bounded_field_representation_one : ∀ v, v ∉ U → finite_place_vector_value v y = 1 := fun v wed_100 =>
    finite_place_vector_value_eq_one hy0 v fun i _ => hU i v wed_100
  have hoff : ∀ v, v ∉ T → ∀ j, finite_place_vector_value v y = v (y j) := by
    intro v wed_100 j
    have heq : ∀ l, v (y l) = v (y j) := fun l => by
      by_contra h
      exact wed_100 (hT v ⟨l, j, h⟩)
    haveI : Nonempty (Fin m) := ⟨j⟩
    unfold finite_place_vector_value
    simp only [heq]
    exact ciSup_const
  have hsplit : ∀ f : FinitePlace K → ℝ, ∑ v ∈ U, f v = ∑ v ∈ U \ T, f v + ∑ v ∈ T, f v :=
    fun f => (Finset.sum_sdiff hTU).symm
  have hR := log_relative_height_eq_sum y U hI hF bounded_field_representation_one
  have hj : ∀ j, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w y / w (y j))) +
      ∑ v ∈ T, Real.log (finite_place_vector_value v y / v (y j)) = Real.log (relativeLogHeight_1 y) := by
    intro j
    have hP := log_product_formula_of_finite_support (hy j) U (fun v wed_100 => hU j v wed_100)
    have h_mem_2356 : ∑ v ∈ U \ T, Real.log (finite_place_vector_value v y) = ∑ v ∈ U \ T, Real.log (v (y j)) :=
      Finset.sum_congr rfl fun v wed_100 => by rw [hoff v (Finset.mem_sdiff.mp wed_100).2 j]
    have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w y / w (y j)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w y) -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Real.log_div (hI w).ne' (InfinitePlace.pos_iff.mpr (hy j)).ne', mul_sub]
    have e2 : ∑ v ∈ T, Real.log (finite_place_vector_value v y / v (y j)) =
        ∑ v ∈ T, Real.log (finite_place_vector_value v y) - ∑ v ∈ T, Real.log (v (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ =>
        Real.log_div (hF v).ne' (FinitePlace.pos_iff.mpr (hy j)).ne'
    rw [hsplit] at hP
    rw [hR, hsplit, h_mem_2356, e1, e2]
    linarith
  have c1 : (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm_1 w y / w (y j))) =
      ∑ j : Fin m, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w y / w (y j)) :=
    Finset.sum_comm
  have c2 : (∑ v ∈ T, ∑ j : Fin m, Real.log (finite_place_vector_value v y / v (y j))) =
      ∑ j : Fin m, ∑ v ∈ T, Real.log (finite_place_vector_value v y / v (y j)) :=
    Finset.sum_comm
  rw [c1, c2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hj j]
  simp

theorem number_field_polynomial_condition_holds_9 : polynomial_condition_over_number_fields_3 := by
  intro K _ _ m hm y hy hu T hT w
  classical
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, w (y l) = infiniteNorm_1 w y := exists_eq_ciSup_of_finite
  refine ⟨fun w' => (if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove,
    fun _ => (0 : Fin (m + 1)).succAbove,
    ⟨fun w' => successor_family_independent m _,
      fun _ _ => successor_family_independent m 0⟩, ?_⟩
  have hinf : ∀ w' : InfinitePlace K, ∑ i : Fin m, (w'.mult : ℝ) * Real.log (infiniteNorm_1 w' y /
      w' (successor_vector_family m ((if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w'.mult : ℝ) * Real.log (infiniteNorm_1 w' y / w' (y j)) +
        if w' = w then (w.mult : ℝ) * Real.log (infiniteNorm_1 w y / w (∑ l, y l)) else 0 := by
    intro w'
    have h := sum_succ_above_eq_sum_succ_add_sub
      (fun r => (w'.mult : ℝ) * Real.log (infiniteNorm_1 w' y / w' (successor_vector_family m r ⬝ᵥ y)))
      (if w' = w then l₀.succ else 0)
    rw [h]
    simp only [successor_vector_dot, successor_zero_dot_product]
    by_cases hw : w' = w
    · rw [if_pos hw, if_pos hw, hw, successor_vector_dot, ← hl₀,
        div_self ((InfinitePlace.pos_iff (w := w)).mpr (hy l₀)).ne', Real.log_one, mul_zero, sub_zero]
    · rw [if_neg hw, if_neg hw, successor_zero_dot_product, sub_self]
  have hfin : ∀ v : FinitePlace K, ∑ i : Fin m,
      Real.log (finite_place_vector_value v y / v (successor_vector_family m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finite_place_vector_value v y / v (y j)) := by
    intro v
    simp only [Fin.succAbove_zero_apply, successor_vector_dot]
  have key := weighted_infinite_place_log_sum_bound y hy T hT hm0
  unfold linear_forms_place_weight affineHeight_1
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ w), add_right_comm, key]
  apply le_of_eq
  ring

end w_arith.Roth_1.Subspace_1
