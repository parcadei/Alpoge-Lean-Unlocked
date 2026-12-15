import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open w_arith.PolynomialLinearAlgebra_1.Order

theorem group_condition_holds : compatibility_condition_9 := by
  intro hW hC h_le_3895 d V _ _ ε φ col hφ hb
  have h_loc_13220 : ∀ v g, paired_branch_step ε v (φ g) = paired_branch_step ε v g := fun v g => (hφ.2 v g).1
  have hmul : ∀ v g h, exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) h :=
    fun v g h => (((hW d V ε v).2.2.2.2 g).1 h).2
  have bounded_field_representation_one : ∀ v, exists_real_invertible_intertwiner ε v 1 = 1 := fun v => (hW d V ε v).2.2.1
  have hgen : ∀ i v, exists_real_invertible_intertwiner ε v (φ (gen i)) = exists_real_invertible_intertwiner ε v (gen i) := by
    intro i v
    have hmem : gen i ∈ fg_adjoin_and_is_transcendence_basis (bal_100 col i) := Subgroup.subset_closure ⟨i, by simp [bal_100], rfl⟩
    have hnot : ¬uniform_polynomial_criterion ε (bal_100 col i) v (gen i) := fun hoff =>
      ((h_le_3895 d V ε (bal_100 col i) v).2 (gen i) hmem hoff).1 ((hb i).2 v)
    simp only [uniform_polynomial_criterion, not_forall, not_not] at hnot
    obtain ⟨n, hn⟩ := hnot
    have key := ((((hC d V ε).2.1 φ ε hφ).2.2 v (gen i)).1 (card_le_of_derivative_lower_bound (bal_100 col i) ^ n)).mpr hn
    rw [key, map_zpow, (hb i).1, hn]
  intro v g
  have hg : g ∈ Subgroup.closure (Set.range (gen (d := d + 2))) := by
    rw [show Set.range (gen (d := d + 2)) = Set.range PresentedGroup.of from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  revert v
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hgen i
  | one => intro v; rw [map_one]
  | mul a b _ _ ha hb' =>
    intro v
    rw [map_mul, hmul, hmul, ha, h_loc_13220, hb']
  | inv a _ ha =>
    intro v
    have e1 : exists_real_invertible_intertwiner ε v (φ a⁻¹) * exists_real_invertible_intertwiner ε (paired_branch_step ε v a⁻¹) a = 1 := by
      rw [← ha, ← h_loc_13220 v a⁻¹, ← hmul, ← map_mul, inv_mul_cancel, map_one, bounded_field_representation_one]
    have e2 : exists_real_invertible_intertwiner ε v a⁻¹ * exists_real_invertible_intertwiner ε (paired_branch_step ε v a⁻¹) a = 1 := by
      rw [← hmul, inv_mul_cancel, bounded_field_representation_one]
    rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2]

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
