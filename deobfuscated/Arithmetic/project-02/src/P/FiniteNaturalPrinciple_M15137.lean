import P.CMFieldProperties_M94889

open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions

private lemma gen_mul_self {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.DirectionalValuationData d) :=
  (map_mul (PresentedGroup.mk _) _ _).symm.trans (PresentedGroup.one_of_mem ⟨i, rfl⟩)

private lemma derivative_bound_mem_adjoin {d : ℕ} (S : Finset (Fin d)) : card_le_of_derivative_lower_bound S ∈ fg_adjoin_and_is_transcendence_basis S := by
  unfold card_le_of_derivative_lower_bound exists_eventual_affine_exponent
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

theorem finite_natural_principle : structural_condition_7 := by
  intro h_arg_8532 d V _ _ ε S v hnc
  classical
  have hW := h_arg_8532.compatibility_condition_15
  have hC := h_arg_8532.chain
  by_contra hno
  have szp_100 : ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, ∃ n : ℤ, exists_real_invertible_intertwiner ε v g = exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n) := by
    intro g hg
    by_contra h
    push Not at h
    exact hno ⟨g, hg, h⟩
  have hinj := ((hC d V ε S v).1 hnc).1
  have hmul : ∀ w g h, paired_branch_step ε w (g * h) = paired_branch_step ε (paired_branch_step ε w g) h ∧
      exists_real_invertible_intertwiner ε w (g * h) = exists_real_invertible_intertwiner ε w g * exists_real_invertible_intertwiner ε (paired_branch_step ε w g) h := fun w g h => ((hW d V ε w).2.2.2.2 g).1 h
  have bounded_field_representation_one : ∀ w, paired_branch_step ε w 1 = w := fun w => (hW d V ε w).2.1
  have h_loc_13220 : ∀ w g g', exists_real_invertible_intertwiner ε w g = exists_real_invertible_intertwiner ε w g' → paired_branch_step ε w g = paired_branch_step ε w g' := by
    intro w g g' h
    rw [← ((hW d V ε w).2.2.2.2 g).2.1, h, ((hW d V ε w).2.2.2.2 g').2.1]
  have h_loc_22623 : ∀ w g h (m k : ℤ), exists_real_invertible_intertwiner ε w g = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ m) →
      exists_real_invertible_intertwiner ε (paired_branch_step ε w g) h = exists_real_invertible_intertwiner ε (paired_branch_step ε w g) (card_le_of_derivative_lower_bound S ^ k) →
      exists_real_invertible_intertwiner ε w (g * h) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (m + k)) := by
    intro w g h m k hg hh
    rw [(hmul w g h).2, hg, hh, h_loc_13220 w g _ hg, zpow_add, (hmul w _ _).2]
  let O : Finset V := Finset.univ.filter fun w => ∃ a : ℤ, paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ a) = w
  have hex : ∀ w ∈ O, ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, ∃ m : ℤ, exists_real_invertible_intertwiner ε w g = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ m) := by
    intro w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨b, hb⟩ := szp_100 (card_le_of_derivative_lower_bound S ^ a * g) (mul_mem (zpow_mem (derivative_bound_mem_adjoin S) a) hg)
    refine ⟨b - a, ?_⟩
    have h2 : card_le_of_derivative_lower_bound S ^ b = card_le_of_derivative_lower_bound S ^ a * card_le_of_derivative_lower_bound S ^ (b - a) := by
      rw [← zpow_add, add_sub_cancel]
    rw [(hmul v _ _).2, h2, (hmul v _ _).2] at hb
    exact mul_left_cancel hb
  have huniq : ∀ w ∈ O, ∀ m k : ℤ, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ m) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ k) → m = k := by
    intro w hw m k h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    have h2 : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (a + m)) = exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (a + k)) := by
      rw [zpow_add, zpow_add, (hmul v _ _).2, (hmul v _ _).2, h]
    have h3 : a + m = a + k := hinj h2
    omega
  have hO : ∀ w ∈ O, ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, paired_branch_step ε w g ∈ O := by
    intro w hw g hg
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a + m, ?_⟩
    rw [h_loc_13220 _ g _ hm, zpow_add, (hmul v _ _).1]
  let κ : V → Order.DirectionalValuationData (d + 2) → ℤ := fun w g =>
    Classical.epsilon fun m : ℤ => exists_real_invertible_intertwiner ε w g = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ m)
  have hκ : ∀ w ∈ O, ∀ g (m : ℤ), exists_real_invertible_intertwiner ε w g = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ m) → κ w g = m := by
    intro w hw g m hm
    exact huniq w hw _ _ ((Classical.epsilon_spec (p := fun m : ℤ => exists_real_invertible_intertwiner ε w g = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ m))
      ⟨m, hm⟩).symm.trans hm)
  have log_height_add_le_of_finrank_le : ∀ w ∈ O, ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, ∀ h ∈ fg_adjoin_and_is_transcendence_basis S, κ w (g * h) = κ w g + κ (paired_branch_step ε w g) h := by
    intro w hw g hg h hh
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨k, hk⟩ := hex _ (hO w hw g hg) h hh
    rw [hκ w hw g m hm, hκ _ (hO w hw g hg) h k hk]
    exact hκ w hw _ _ (h_loc_22623 w g h m k hm hk)
  let F : Order.DirectionalValuationData (d + 2) → ℤ := fun g => ∑ w ∈ O, κ w g
  have h_mem_1401 : ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, ∀ h ∈ fg_adjoin_and_is_transcendence_basis S, F (g * h) = F g + F h := by
    intro g hg h hh
    simp only [F]
    rw [Finset.sum_congr rfl fun w hw => log_height_add_le_of_finrank_le w hw g hg h hh, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_nbij' (fun w => paired_branch_step ε w g) (fun u => paired_branch_step ε u g⁻¹) (fun w hw => hO w hw g hg)
      (fun u hu => hO u hu g⁻¹ (inv_mem hg))
      (fun w _ => by rw [← (hmul w g g⁻¹).1, mul_inv_cancel, bounded_field_representation_one])
      (fun u _ => by rw [← (hmul u g⁻¹ g).1, inv_mul_cancel, bounded_field_representation_one]) (fun w _ => rfl)
  have dimension_eq : F 1 = 0 :=
    Finset.sum_eq_zero fun w hw => hκ w hw 1 0 (by rw [zpow_zero])
  have hF : ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, F g = 0 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hgi : gen i ∈ fg_adjoin_and_is_transcendence_basis S := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have h2 := h_mem_1401 _ hgi _ hgi
      rw [gen_mul_self, dimension_eq] at h2
      omega
    | one => exact dimension_eq
    | mul x y hx hy ihx ihy => rw [h_mem_1401 x hx y hy, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have h2 := h_mem_1401 _ (inv_mem hx) _ hx
      rw [inv_mul_cancel, dimension_eq, ihx] at h2
      omega
  have hFc : F (card_le_of_derivative_lower_bound S) = O.card := by
    simp only [F]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [hκ w hw _ 1 (by rw [zpow_one])]; simp
  have wed_100 : v ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by rw [zpow_zero, bounded_field_representation_one]⟩
  have hpos := Finset.card_pos.2 ⟨v, wed_100⟩
  rw [hF _ (derivative_bound_mem_adjoin S)] at hFc
  omega

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
