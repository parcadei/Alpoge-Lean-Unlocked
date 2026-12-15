module
public import P.ExistsIterateCloseToConstant_M32518
public import P.ExistsUniformApproximationExponent_M63189

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.FiniteConfigurations_3
open coefficient_order_condition

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem fiber_mass_pos (f : A → α) (a : A) : 0 < complex_function_condition_2.thi_100 fun u => f u = f a := by
  unfold complex_function_condition_2.thi_100
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem frame_matrix_mul_1 (p : A → Prop) (q : B → Prop) :
    complex_function_condition_2.thi_100 (fun z : A × B => p z.1 ∧ q z.2) = complex_function_condition_2.thi_100 p * complex_function_condition_2.thi_100 q := by
  classical
  unfold complex_function_condition_2.thi_100
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← Finset.card_product]
  congr 3
  ext z
  simp

theorem entropy_prod_eq_add [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    complex_function_condition_2.H (fun z : A × B => (f z.1, g z.2)) = complex_function_condition_2.H f + complex_function_condition_2.H g := by
  classical
  have h_loc_16640 : complex_function_condition_2.thi_100 (fun _ : A => True) = 1 := by unfold complex_function_condition_2.thi_100; simp
  have h_loc_11509 : complex_function_condition_2.thi_100 (fun _ : B => True) = 1 := by unfold complex_function_condition_2.thi_100; simp
  have h1 : ∀ a, complex_function_condition_2.thi_100 (fun z : A × B => f z.1 = a) = complex_function_condition_2.thi_100 (f · = a) := fun a => by
    simpa [h_loc_11509] using frame_matrix_mul_1 (f · = a) fun _ : B => True
  have h2 : ∀ b, complex_function_condition_2.thi_100 (fun z : A × B => g z.2 = b) = complex_function_condition_2.thi_100 (g · = b) := fun b => by
    simpa [h_loc_16640] using frame_matrix_mul_1 (fun _ : A => True) (g · = b)
  rw [complex_function_condition_2.entropy_pair_eq_add_of_independent fun a b => by rw [frame_matrix_mul_1 (f · = a) (g · = b), h1, h2]]
  unfold complex_function_condition_2.H
  simp only [h1, h2]
  congr 2 <;> ext <;> simp

theorem eq_of_entropy_le_of_eq {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : complex_function_condition_2.H f ≤ complex_function_condition_2.H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ Finset.univ,
      -Real.log (complex_function_condition_2.thi_100 fun v => g v = g u) ≤ -Real.log (complex_function_condition_2.thi_100 fun v => f v = f u) :=
    fun u _ => neg_le_neg (Real.log_le_log (fiber_mass_pos f u) (by
      unfold complex_function_condition_2.thi_100
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card fun v wed_100 => ?_)) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at wed_100 ⊢
      exact h v u wed_100))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [complex_function_condition_2.entropy_eq_average_neg_log_1, complex_function_condition_2.entropy_eq_average_neg_log_1, div_le_div_iff_of_pos_right hc] at e
  have hp := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) e) a (by simp)
  have hq := Real.log_injOn_pos (fiber_mass_pos g a) (fiber_mass_pos f a) (neg_inj.1 hp)
  unfold complex_function_condition_2.thi_100 at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  have hs := Finset.eq_of_subset_of_card_le (fun v wed_100 => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at wed_100 ⊢
    exact h v a wed_100) hq.le
  rw [Finset.ext_iff] at hs
  simpa [eq_comm] using (hs a').2 (by simpa using hg.symm)

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' : Finset N} {Y Y' : RelationTerm N}

private theorem affine_ratio_cover_compatibility {Z : RelationTerm N} {J : Finset N} (int_109 : Z.power_series_evaluation_condition J) {x x' y y' : local_residue_space N}
    (hx : exists_integral_tuple_of_valuation_bound J x x') (hy : exists_integral_tuple_of_valuation_bound J y y') : Z x y ↔ Z x' y' :=
  ⟨fun q => Z.trans' (Z.symm' (int_109 hx)) (Z.trans' q (int_109 hy)),
    fun q => Z.trans' (int_109 hx) (Z.trans' q (Z.symm' (int_109 hy)))⟩

theorem residue_extension_agrees (I : Finset N) (ω : local_residue_space N) : exists_integral_tuple_of_valuation_bound I (exists_countable_compatible_extension I fun n => ω n) ω :=
  funext fun n => by simp [exists_countable_compatible_extension]

theorem quotient_entropy_eq (I : Finset N) (Y : RelationTerm N) :
    exists_uniform_residue_bound I Y =
      complex_function_condition_2.H fun a : (n : I) → Fin (SizedAtLeastTwo.size (n : N)) => Quotient.mk Y (exists_countable_compatible_extension I a) := by
  classical
  rw [complex_function_condition_2.entropy_eq_average_neg_log_1, exists_uniform_residue_bound, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.dens, complex_function_condition_2.thi_100]
  push_cast
  congr 5
  ext b
  simp [Quotient.eq, Setoid.comm' Y]

theorem residue_bound_antitone (I : Finset N) (h : Y ≤ Y') : exists_uniform_residue_bound I Y' ≤ exists_uniform_residue_bound I Y := by
  rw [quotient_entropy_eq, quotient_entropy_eq]
  exact complex_function_condition_2.entropy_le_of_fiber_refinement fun a b e => Quotient.eq.2 (h (Quotient.eq.1 e))

theorem residue_bound_top_1 (I : Finset N) : exists_uniform_residue_bound I (⊤ : RelationTerm N) = 0 := by
  simp [exists_uniform_residue_bound]

theorem eq_of_residue_bound_le (hY : Y.power_series_evaluation_condition I) (h : Y ≤ Y') (e : exists_uniform_residue_bound I Y ≤ exists_uniform_residue_bound I Y') : Y = Y' := by
  rw [quotient_entropy_eq, quotient_entropy_eq] at e
  refine Setoid.ext fun x y => ⟨fun q => h q, fun q => ?_⟩
  have hx := hY (residue_extension_agrees I x)
  have hy := hY (residue_extension_agrees I y)
  have k := eq_of_entropy_le_of_eq (fun a b q => Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy)))))
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 k) hy)

theorem residue_bound_union_inf (hd : Disjoint I I') (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I') :
    exists_uniform_residue_bound (I ∪ I') (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (SizedAtLeastTwo.size n)) hd
  rw [quotient_entropy_eq, quotient_entropy_eq, quotient_entropy_eq, ← entropy_prod_eq_add,
    ← complex_function_condition_2.entropy_reindex_equiv e fun c => Quotient.mk (Y ⊓ Y') (exists_countable_compatible_extension (I ∪ I') c)]
  refine complex_function_condition_2.entropy_eq_of_same_fibers fun z z' => ?_
  have l : ∀ z, exists_integral_tuple_of_valuation_bound I (exists_countable_compatible_extension I z.1) (exists_countable_compatible_extension (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, exists_countable_compatible_extension, Equiv.piFinsetUnion_left]
  have r : ∀ z, exists_integral_tuple_of_valuation_bound I' (exists_countable_compatible_extension I' z.2) (exists_countable_compatible_extension (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, exists_countable_compatible_extension, Equiv.piFinsetUnion_right]
  simp only [Function.comp_apply, Prod.mk.injEq, Quotient.eq]
  exact and_congr (affine_ratio_cover_compatibility hY (l z) (l z')) (affine_ratio_cover_compatibility hY' (r z) (r z'))

theorem residue_bound_eq_of_evaluation (h : I ⊆ I') (hY : Y.power_series_evaluation_condition I) : exists_uniform_residue_bound I' Y = exists_uniform_residue_bound I Y := by
  have := residue_bound_union_inf Finset.disjoint_sdiff hY (le_top : exists_integral_tuple_of_valuation_bound (I' \ I) ≤ ⊤)
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, residue_bound_top_1, add_zero] at this

end Ari_102.FiniteConfigurations_3
