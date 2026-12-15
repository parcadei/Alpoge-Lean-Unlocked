import P.ModelLiftingPrinciples_M72197
import P.MemMapIffLinearTests_M01535
import P.PairCostLeOfMinimal_M67697

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma gen_mul_self (i : Fin d) : gen i * gen i = (1 : Order.DirectionalValuationData d) := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma generator_inv (i : Fin d) : (gen i)⁻¹ = (gen i : Order.DirectionalValuationData d) :=
  inv_eq_of_mul_eq_one_left (gen_mul_self i)

private lemma word_reverse_eq_inv (l : List (Fin d)) : exists_eventual_affine_exponent l.reverse = (exists_eventual_affine_exponent l)⁻¹ := by
  rw [exists_eventual_affine_exponent, exists_eventual_affine_exponent, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, generator_inv]

private lemma compatible_valuation_family_reverse {l : List (Fin d)} (h : CompatibleValuationFamily l) : CompatibleValuationFamily l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma extension_compatible_and_restrict_eq (hN : BoundedIntegralPolynomialData) (g : Order.DirectionalValuationData d) : CompatibleValuationFamily (exists_extension_matrix_data g) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data g) = g :=
  Classical.epsilon_spec (p := fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = g) (hN d g).exists

private lemma extension_matrix_data_unique (hN : BoundedIntegralPolynomialData) {l : List (Fin d)} (hl : CompatibleValuationFamily l) {g : Order.DirectionalValuationData d}
    (h : exists_eventual_affine_exponent l = g) : exists_extension_matrix_data g = l :=
  (hN d g).unique (extension_compatible_and_restrict_eq hN g) ⟨hl, h⟩

private lemma word_inverse_eq_reverse (hN : BoundedIntegralPolynomialData) (g : Order.DirectionalValuationData d) : exists_extension_matrix_data g⁻¹ = (exists_extension_matrix_data g).reverse :=
  extension_matrix_data_unique hN (compatible_valuation_family_reverse (extension_compatible_and_restrict_eq hN g).1) (by rw [word_reverse_eq_inv, (extension_compatible_and_restrict_eq hN g).2])

private lemma reduced_walk_length_le (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (translation_bound_of_steps ε v l).2.length ≤ l.length := by
  induction l generalizing v with
  | nil => simp [translation_bound_of_steps]
  | cons i l ih =>
    rw [translation_bound_of_steps]
    split_ifs
    · simpa using ih _
    · exact (ih v).trans (Nat.le_succ _)

private lemma mem_edge_of_walk_unchanged (ε : Fin d → Sym2 V) (v : V) (i : Fin d) (l : List (Fin d))
    (h : (translation_bound_of_steps ε v (i :: l)).2 = i :: l) : v ∈ ε i := by
  by_contra wed_100
  have hl := reduced_walk_length_le ε v l
  rw [translation_bound_of_steps, ite_eq_right wed_100] at h
  have := congrArg List.length h
  simp at this
  omega

private theorem exists_finite_walk_representation (hN : BoundedIntegralPolynomialData) (hW : finite_norm_bound_2) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) (g : Order.DirectionalValuationData (d + 2)) (hg : g ∈ fg_adjoin_and_is_transcendence_basis S) :
    (∀ i, (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g)).head? = some i → v ∈ ε i) ∧
    (∀ i, (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g)).getLast? = some i → paired_branch_step ε v g ∈ ε i) ∧ ∀ i ∈ exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g), i ∈ S := by
  have head : ∀ (w : V) (k : Order.DirectionalValuationData (d + 2)) i, (exists_extension_matrix_data (exists_real_invertible_intertwiner ε w k)).head? = some i → w ∈ ε i := by
    intro w k i hi
    have hk := ((hW d V ε w).2.2.2.2 k).2.2.2.1
    cases h : exists_extension_matrix_data (exists_real_invertible_intertwiner ε w k) with
    | nil => simp [h] at hi
    | cons j l =>
      rw [h] at hi hk
      simp only [List.head?_cons, Option.some.injEq] at hi
      subst hi
      exact mem_edge_of_walk_unchanged ε w j l hk
  refine ⟨head v g, ?_, ?_⟩
  · intro i hi
    have hmul := ((hW d V ε v).2.2.2.2 g).1 g⁻¹
    rw [mul_inv_cancel, (hW d V ε v).2.1, (hW d V ε v).2.2.1] at hmul
    have hinv : exists_real_invertible_intertwiner ε (paired_branch_step ε v g) g⁻¹ = (exists_real_invertible_intertwiner ε v g)⁻¹ := eq_inv_of_mul_eq_one_right hmul.2.symm
    apply head (paired_branch_step ε v g) g⁻¹ i
    rw [hinv, word_inverse_eq_reverse hN, List.head?_reverse]
    exact hi
  · intro i hi
    have h1 := ((hW d V ε v).2.2.2.2 g).2.2.2.2.2 S hg
    exact (((hW d V ε v).2.2.2.2 (exists_real_invertible_intertwiner ε v g)).2.2.2.2.2 S h1.1).2 i hi

theorem finite_set_principle_1 : finite_type_condition_11 := by
  intro hN hB hS hW d V _ _ ε a b φ ε' hφ h1 h2
  refine ⟨fun w => if w ∈ ε b ∧ w ∉ ε a then -1 else 0, fun v g hg => ?_⟩
  obtain ⟨h_loc_13220, h_loc_11417⟩ := DifferentialIntegration.norm_bound_on_finite_sets.FiniteGroup_1.transpose_preserves_edge_morphism hW ε ε' a b φ hφ h1 h2 v g hg
  refine ⟨h_loc_13220, ?_⟩
  rw [h_loc_11417]
  obtain ⟨hhead, hlast, h_loc_24867⟩ := exists_finite_walk_representation hN hW ε {a, b} v g hg
  have h_mem_1925 : ∀ i ∈ exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g), i = a ∨ i = b := fun i hi => by simpa using h_loc_24867 i hi
  obtain ⟨D2, number_field_extension_property, D1⟩ := DifferentialIntegration.norm_bound_on_finite_sets.IntegerAction.generator_action_of_word_head hN hB φ hφ (exists_real_invertible_intertwiner ε v g) h_mem_1925
  by_cases hx : exists_real_invertible_intertwiner ε v g = 1
  · have hw : paired_branch_step ε v g = v := by
      have := ((hW d V ε v).2.2.2.2 g).2.1
      rw [hx, (hW d V ε v).2.1] at this
      exact this.symm
    rw [hx, hw, map_one, mul_one]
    split_ifs <;> simp [generator_inv, gen_mul_self]
  have eva_108 : exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g) ≠ [] := by
    intro h
    apply hx
    rw [← (extension_compatible_and_restrict_eq hN (exists_real_invertible_intertwiner ε v g)).2, h]
    rfl
  have h_loc_15793 : v ∉ ε a → (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g)).head? = some b := by
    intro hva
    rcases hi : (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g)).head? with _ | i
    · exact absurd (List.head?_eq_none_iff.1 hi) eva_108
    · rcases h_mem_1925 i (List.mem_of_mem_head? hi) with rfl | rfl
      · exact absurd (hhead _ hi) hva
      · rfl
  have h_le_4222 : paired_branch_step ε v g ∉ ε a → (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g)).getLast? = some b := by
    intro hwa
    rcases hi : (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g)).getLast? with _ | i
    · exact absurd (List.getLast?_eq_none_iff.1 hi) eva_108
    · rcases h_mem_1925 i (List.mem_of_mem_getLast? hi) with rfl | rfl
      · exact absurd (hlast _ hi) hwa
      · rfl
  by_cases wed_100 : v ∈ ε b ∧ v ∉ ε a <;> by_cases hw : paired_branch_step ε v g ∈ ε b ∧ paired_branch_step ε v g ∉ ε a
  · obtain ⟨hw1, exists_norm_reduction⟩ := D1 (h_loc_15793 wed_100.2) (h_le_4222 hw.2)
    simp only [ite_eq_left wed_100, ite_eq_left hw, generator_inv]
    exact ⟨⟨fun h => absurd h exists_norm_reduction, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, exists_norm_reduction⟩ := D2 (h_loc_15793 wed_100.2)
    simp only [ite_eq_left wed_100, ite_eq_right hw, generator_inv, mul_one]
    exact ⟨⟨fun h => absurd h exists_norm_reduction, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, exists_norm_reduction⟩ := number_field_extension_property (h_le_4222 hw.2)
    simp only [ite_eq_right wed_100, ite_eq_left hw, inv_one, one_mul]
    exact ⟨⟨fun h => absurd h exists_norm_reduction, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · simp only [ite_eq_right wed_100, ite_eq_right hw, inv_one, one_mul, mul_one]
    exact ⟨MulEquiv.map_eq_one_iff φ, by rw [hS _ a b φ hφ]; ring⟩

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
