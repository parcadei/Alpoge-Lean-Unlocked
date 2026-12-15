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

private theorem realization_order_pos {p : A → Prop} {a : A} (h : p a) : 0 < complex_function_condition_2.thi_100 p := by
  unfold complex_function_condition_2.thi_100
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem fiber_mass_pos (f : A → α) (a : A) : 0 < complex_function_condition_2.thi_100 fun u => f u = f a := realization_order_pos (a := a) rfl

private theorem frame_matrix_mul_1 (p : A → Prop) (q : B → Prop) :
    complex_function_condition_2.thi_100 (fun z : A × B => p z.1 ∧ q z.2) = complex_function_condition_2.thi_100 p * complex_function_condition_2.thi_100 q := by
  classical
  unfold complex_function_condition_2.thi_100
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem entropy_prod_eq_add [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    complex_function_condition_2.H (fun z : A × B => (f z.1, g z.2)) = complex_function_condition_2.H f + complex_function_condition_2.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z : A × B, -Real.log (complex_function_condition_2.thi_100 fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (complex_function_condition_2.thi_100 fun a => f a = f z.1) + -Real.log (complex_function_condition_2.thi_100 fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [frame_matrix_mul_1 (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (fiber_mass_pos f _).ne' (fiber_mass_pos g _).ne', neg_add]
  rw [complex_function_condition_2.entropy_eq_average_neg_log_1, complex_function_condition_2.entropy_eq_average_neg_log_1 f, complex_function_condition_2.entropy_eq_average_neg_log_1 g]
  simp only [exists_ad_nilpotent_eigenvector_of_row_pairings, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem eq_of_entropy_le_of_eq {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : complex_function_condition_2.H f ≤ complex_function_condition_2.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (complex_function_condition_2.thi_100 fun u => f u = f b) ≤ complex_function_condition_2.thi_100 fun u => g u = g b := fun b => by
    unfold complex_function_condition_2.thi_100
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (complex_function_condition_2.thi_100 fun u => g u = g b) ≤ -Real.log (complex_function_condition_2.thi_100 fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (fiber_mass_pos f b) (hpr b))
  rw [complex_function_condition_2.entropy_eq_average_neg_log_1, complex_function_condition_2.entropy_eq_average_neg_log_1, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (fiber_mass_pos g a') (fiber_mass_pos f a') (neg_injective heq)
  unfold complex_function_condition_2.thi_100 at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have h_loc_4613 := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [h_loc_4613]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' : Finset N} {Y Y' : RelationTerm N}

theorem residue_extension_agrees (I : Finset N) (ω : local_residue_space N) : exists_integral_tuple_of_valuation_bound I (exists_countable_compatible_extension I fun n => ω n) ω :=
  invariant_pair_approximation_iff.2 fun n hn => by simp [exists_countable_compatible_extension, hn]

theorem quotient_entropy_eq (I : Finset N) (Y : RelationTerm N) :
    exists_uniform_residue_bound I Y = complex_function_condition_2.H fun a : (n : I) → Fin (SizedAtLeastTwo.size (n : N)) => Quotient.mk Y (exists_countable_compatible_extension I a) := by
  rw [exists_uniform_residue_bound, complex_function_condition_2.entropy_eq_average_neg_log_1, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, complex_function_condition_2.thi_100]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem residue_bound_antitone (I : Finset N) (h : Y ≤ Y') : exists_uniform_residue_bound I Y' ≤ exists_uniform_residue_bound I Y := by
  rw [quotient_entropy_eq, quotient_entropy_eq]
  exact complex_function_condition_2.entropy_le_of_fiber_refinement fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem residue_bound_top_1 (I : Finset N) : exists_uniform_residue_bound I (⊤ : RelationTerm N) = 0 := by
  rw [exists_uniform_residue_bound]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem eq_of_residue_bound_le (hY : Y.power_series_evaluation_condition I) (h : Y ≤ Y') (e : exists_uniform_residue_bound I Y ≤ exists_uniform_residue_bound I Y') : Y = Y' := by
  rw [quotient_entropy_eq, quotient_entropy_eq] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (residue_extension_agrees I a)
  have hb := hY (residue_extension_agrees I b)
  have key := eq_of_entropy_le_of_eq (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem residue_bound_union_inf (hd : Disjoint I I') (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I') :
    exists_uniform_residue_bound (I ∪ I') (Y ⊓ Y') = exists_uniform_residue_bound I Y + exists_uniform_residue_bound I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (SizedAtLeastTwo.size n)) hd
  have left : ∀ z, Y (exists_countable_compatible_extension (I ∪ I') (e z)) (exists_countable_compatible_extension I z.1) := fun z => hY (invariant_pair_approximation_iff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [exists_countable_compatible_extension, exists_countable_compatible_extension, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (exists_countable_compatible_extension (I ∪ I') (e z)) (exists_countable_compatible_extension I' z.2) := fun z => hY' (invariant_pair_approximation_iff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [exists_countable_compatible_extension, exists_countable_compatible_extension, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [quotient_entropy_eq, quotient_entropy_eq, quotient_entropy_eq, ← entropy_prod_eq_add, ← complex_function_condition_2.entropy_reindex_equiv e]
  refine complex_function_condition_2.entropy_eq_of_same_fibers fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem residue_bound_eq_of_evaluation (h : I ⊆ I') (hY : Y.power_series_evaluation_condition I) : exists_uniform_residue_bound I' Y = exists_uniform_residue_bound I Y := by
  have := residue_bound_union_inf (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, residue_bound_top_1, add_zero] at this

end Ari_102.FiniteConfigurations_3
