import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.OrderedPresentation
open w_arith.PolynomialLinearAlgebra_1.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

lemma gen_mul_self (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

lemma iterated_derivation_fin_cons (x : Fin d) (l : List (Fin d)) : exists_eventual_affine_exponent (x :: l) = gen x * exists_eventual_affine_exponent l := by
  simp [exists_eventual_affine_exponent]

lemma list_product_append (l m : List (Fin d)) : exists_eventual_affine_exponent (l ++ m) = exists_eventual_affine_exponent l * exists_eventual_affine_exponent m := by
  simp [exists_eventual_affine_exponent]

lemma extension_compatible_and_restrict_eq (hN : BoundedIntegralPolynomialData) (g : DirectionalValuationData d) : CompatibleValuationFamily (exists_extension_matrix_data g) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data g) = g :=
  Classical.epsilon_spec (hN d g).exists

lemma extension_matrix_data_unique (hN : BoundedIntegralPolynomialData) {g : DirectionalValuationData d} {l : List (Fin d)} (hl : CompatibleValuationFamily l) (h : exists_eventual_affine_exponent l = g) :
    exists_extension_matrix_data g = l :=
  (hN d g).unique (extension_compatible_and_restrict_eq hN g) ⟨hl, h⟩

lemma word_of_one (hN : BoundedIntegralPolynomialData) : exists_extension_matrix_data (1 : DirectionalValuationData d) = [] :=
  extension_matrix_data_unique hN List.isChain_nil (by simp [exists_eventual_affine_exponent])

lemma compatible_list_nil_of_product_one (hN : BoundedIntegralPolynomialData) {l : List (Fin d)} (hl : CompatibleValuationFamily l) (h : exists_eventual_affine_exponent l = 1) :
    l = [] := by
  rw [← extension_matrix_data_unique hN hl h, word_of_one hN]

lemma directional_product_eq_extension_product (g : DirectionalValuationData d) : set_pow_induction_1 g = mul_eq_map_inv_of_inv_eq (exists_extension_matrix_data g) := rfl

lemma word_power_induction_eq (hN : BoundedIntegralPolynomialData) {l : List (Fin d)} (hl : CompatibleValuationFamily l) : set_pow_induction_1 (exists_eventual_affine_exponent l) = mul_eq_map_inv_of_inv_eq l := by
  rw [directional_product_eq_extension_product, extension_matrix_data_unique hN hl rfl]

lemma transpose_map_perm (e : Sym2 V) (σ : Perm V) : flat_condition_transpose (e.map σ) = σ * flat_condition_transpose e * σ⁻¹ := by
  induction e using Sym2.ind with
  | h p q => simp [flat_condition_transpose, Sym2.map_mk, Sym2.lift_mk, swap_apply_apply]

lemma edge_swap_involutive (e : Sym2 V) (v : V) : flat_condition_transpose e (flat_condition_transpose e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [flat_condition_transpose, Sym2.lift_mk, swap_apply_self]

lemma transpose_apply_of_not_mem_1 {e : Sym2 V} {v : V} (wed_100 : v ∉ e) : flat_condition_transpose e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at wed_100
    simp [flat_condition_transpose, Sym2.lift_mk, swap_apply_of_ne_of_ne wed_100.1 wed_100.2]

section Laws
variable [Fintype V] (hw : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V)
include hw

lemma paired_branch_step_mul_2 (v : V) (g h : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε v (g * h) = paired_branch_step ε (paired_branch_step ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

lemma directional_derivative_mul (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

lemma paired_branch_step_one_1 (v : V) : paired_branch_step ε v 1 = v := (hw d V ε v).2.1

lemma intertwiner_one (v : V) : exists_real_invertible_intertwiner ε v 1 = 1 := (hw d V ε v).2.2.1

lemma paired_branch_step_gen (v : V) (i : Fin (d + 2)) : paired_branch_step ε v (gen i) = flat_condition_transpose (ε i) v :=
  ((hw d V ε v).2.2.2.1 i).1

lemma branch_restriction_gen (v : V) (i : Fin (d + 2)) : exists_real_invertible_intertwiner ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hw d V ε v).2.2.2.1 i).2

lemma paired_branch_step_eq_of_intertwiner_one {v : V} {g : Order.DirectionalValuationData (d + 2)} (h : exists_real_invertible_intertwiner ε v g = 1) : paired_branch_step ε v g = v := by
  rw [← ((hw d V ε v).2.2.2.2 g).2.1, h, paired_branch_step_one_1 hw]

lemma exists_basis_containing_extension_indices {S : Finset (Fin (d + 2))} {v : V} {g : Order.DirectionalValuationData (d + 2)} (hg : g ∈ fg_adjoin_and_is_transcendence_basis S) :
    exists_real_invertible_intertwiner ε v g ∈ fg_adjoin_and_is_transcendence_basis S ∧ ∀ i ∈ exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g), i ∈ S := by
  have h1 := (((hw d V ε v).2.2.2.2 g).2.2.2.2.2 S hg).1
  exact ⟨h1, (((hw d V ε v).2.2.2.2 (exists_real_invertible_intertwiner ε v g)).2.2.2.2.2 S h1).2⟩

end Laws

section Swap
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.DirectionalValuationData (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

lemma paired_branch_step_equivariant (hN : BoundedIntegralPolynomialData) (hw : finite_norm_bound_2) (hφ : is_coordinate_automorphism a b φ) (hb : ε' b = ε a)
    (ha : ε' a = (ε b).map (flat_condition_transpose (ε a))) (ho : ∀ i, i ≠ a → i ≠ b → ε' i = ε i) (v : V)
    (g : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε' v (φ g) = paired_branch_step ε v g := by
  have hgen : ∀ (i : Fin (d + 2)) (v : V), paired_branch_step ε' v (φ (gen i)) = flat_condition_transpose (ε i) v := by
    intro i v
    by_cases hia : i = a
    · subst hia
      rw [hφ.2.1, paired_branch_step_gen hw, hb]
    by_cases hib : i = b
    · subst hib
      rw [hφ.2.2.1, paired_branch_step_mul_2 hw, paired_branch_step_mul_2 hw, paired_branch_step_gen hw, paired_branch_step_gen hw, paired_branch_step_gen hw, hb, ha, transpose_map_perm]
      simp [Perm.mul_apply, edge_swap_involutive]
    rw [(hφ.2.2.2 i hia hib), paired_branch_step_gen hw, ho i hia hib]
  have key : ∀ (l : List (Fin (d + 2))) (v : V), paired_branch_step ε' v (φ (exists_eventual_affine_exponent l)) = paired_branch_step ε v (exists_eventual_affine_exponent l) := by
    intro l
    induction l with
    | nil => intro v; simp [exists_eventual_affine_exponent, paired_branch_step_one_1 hw]
    | cons i l ih =>
      intro v
      rw [iterated_derivation_fin_cons, map_mul, paired_branch_step_mul_2 hw, paired_branch_step_mul_2 hw, hgen, paired_branch_step_gen hw, ih]
  rw [← (extension_compatible_and_restrict_eq hN g).2]
  exact key _ v

end Swap

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.OrderedPresentation
