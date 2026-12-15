import P.ModelLiftingPrinciples_M72197

open Equiv

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteTypeEnumeration
open w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds w_arith.PolynomialLinearAlgebra_1.Order

private theorem mul_mem_add_closure_1 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.DirectionalValuationData d) := by
  show (QuotientGroup.mk (FreeGroup.of i * FreeGroup.of i) : Order.DirectionalValuationData d) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨i, rfl⟩

private theorem list_product_append {d : ℕ} (l l' : List (Fin d)) : exists_eventual_affine_exponent (l ++ l') = exists_eventual_affine_exponent l * exists_eventual_affine_exponent l' := by
  simp [exists_eventual_affine_exponent]

private theorem word_reverse_eq_inv {d : ℕ} (l : List (Fin d)) : exists_eventual_affine_exponent l.reverse = (exists_eventual_affine_exponent l)⁻¹ := by
  induction l with
  | nil => simp [exists_eventual_affine_exponent]
  | cons a l ih =>
    rw [List.reverse_cons, list_product_append, ih]
    have h : exists_eventual_affine_exponent [a] = gen a := by simp [exists_eventual_affine_exponent]
    have h' : exists_eventual_affine_exponent (a :: l) = gen a * exists_eventual_affine_exponent l := by simp [exists_eventual_affine_exponent]
    rw [h, h', mul_inv_rev, inv_eq_of_mul_eq_one_right (mul_mem_add_closure_1 a)]

private theorem exists_palindrome_decomposition {d : ℕ} :
    ∀ (n : ℕ) (l : List (Fin d)), l.length = n → l ≠ [] → CompatibleValuationFamily l → l.reverse = l →
      ∃ u a, l = u ++ a :: u.reverse := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn eva_108 hr hp
    obtain ⟨b, com_108, rfl⟩ := List.exists_cons_of_ne_nil eva_108
    rcases List.eq_nil_or_concat com_108 with rfl | ⟨k, c, rfl⟩
    · exact ⟨[], b, rfl⟩
    simp only [List.concat_eq_append] at *
    have h1 : (b :: (k ++ [c])).reverse = c :: (k.reverse ++ [b]) := by simp
    rw [h1, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hk : k.reverse = k := List.append_cancel_right hp
    rcases k with _ | ⟨e, k⟩
    · exact absurd hr (by simp [CompatibleValuationFamily])
    · have hrk : CompatibleValuationFamily (e :: k) := by
        unfold CompatibleValuationFamily at hr ⊢
        exact hr.infix ⟨[c], [c], by simp⟩
      obtain ⟨u, a, hu⟩ := ih (e :: k).length (by simp at hn ⊢; omega) (e :: k) rfl (by simp) hrk hk
      refine ⟨c :: u, a, ?_⟩
      rw [hu]
      simp

theorem paired_branch_estimate (hN : BoundedIntegralPolynomialData) (hW : finite_norm_bound_2) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag) (v : V) (g : Order.DirectionalValuationData (d + 2))
    (h_loc_11417 : exists_real_invertible_intertwiner ε v g = g) (h_loc_13220 : paired_branch_step ε v g = v) (hg : g ≠ 1) : g * g ≠ 1 := by
  intro hgg
  have hL := fun z => hW d V ε z
  have hmul : ∀ z (g h : Order.DirectionalValuationData (d + 2)),
      paired_branch_step ε z (g * h) = paired_branch_step ε (paired_branch_step ε z g) h ∧ exists_real_invertible_intertwiner ε z (g * h) = exists_real_invertible_intertwiner ε z g * exists_real_invertible_intertwiner ε (paired_branch_step ε z g) h :=
    fun z g h => ((hL z).2.2.2.2 g).1 h
  obtain ⟨l, ⟨hr, hw⟩, huniq⟩ := hN (d + 2) g
  have h_loc_12697 : l.reverse = l := by
    apply huniq
    refine ⟨?_, ?_⟩
    · unfold CompatibleValuationFamily at hr ⊢
      rw [List.isChain_reverse]
      exact hr.imp fun a b h => Ne.symm h
    · rw [word_reverse_eq_inv, hw]
      exact inv_eq_of_mul_eq_one_right hgg
  have eva_108 : l ≠ [] := by
    rintro rfl
    exact hg (by rw [← hw]; simp [exists_eventual_affine_exponent])
  obtain ⟨u, a, hu⟩ := exists_palindrome_decomposition l.length l rfl eva_108 hr h_loc_12697
  have hg' : g = exists_eventual_affine_exponent u * gen a * (exists_eventual_affine_exponent u)⁻¹ := by
    rw [← hw, hu, list_product_append, ← word_reverse_eq_inv]
    simp [exists_eventual_affine_exponent, mul_assoc]
  set h := exists_eventual_affine_exponent u
  set w := paired_branch_step ε v h
  have hinj : ∀ z z', paired_branch_step ε z h⁻¹ = paired_branch_step ε z' h⁻¹ → z = z' := by
    intro z z' hz
    have e1 : paired_branch_step ε (paired_branch_step ε z h⁻¹) h = z := by
      rw [← (hmul z _ _).1, inv_mul_cancel, (hL z).2.1]
    have e2 : paired_branch_step ε (paired_branch_step ε z' h⁻¹) h = z' := by
      rw [← (hmul z' _ _).1, inv_mul_cancel, (hL z').2.1]
    rw [← e1, ← e2, hz]
  have hgen := ((hL w).2.2.2.1 a)
  have exists_normalized_moment_derivative : paired_branch_step ε v g = paired_branch_step ε (flat_condition_transpose (ε a) w) h⁻¹ := by
    rw [hg', (hmul _ _ _).1, (hmul _ _ _).1, hgen.1]
  have has_deriv_at_linear_mul_difference : paired_branch_step ε w h⁻¹ = v := by
    rw [← (hmul v _ _).1, mul_inv_cancel, (hL v).2.1]
  have hfix : flat_condition_transpose (ε a) w = w := hinj _ _ (by rw [← exists_normalized_moment_derivative, h_loc_13220, has_deriv_at_linear_mul_difference])
  by_cases hwa : w ∈ ε a
  · apply hε a
    obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (ε a)
    have hpq' : ε a = s(p, q) := hpq.symm
    rw [hpq'] at hwa hfix ⊢
    simp only [flat_condition_transpose, Sym2.lift_mk] at hfix
    rcases Sym2.mem_iff.1 hwa with rfl | rfl
    · rw [swap_apply_left] at hfix; simp [hfix]
    · rw [swap_apply_right] at hfix; simp [hfix]
  · apply hg
    have h_loc_24226 : exists_real_invertible_intertwiner ε w (gen a) = 1 := by rw [hgen.2]; simp [hwa]
    rw [← h_loc_11417, hg', (hmul _ _ _).2, (hmul _ _ _).2, (hmul _ _ _).1, hgen.1, hfix, h_loc_24226, mul_one, ← (hmul v _ _).2, mul_inv_cancel, (hL v).2.2.1]

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteTypeEnumeration
