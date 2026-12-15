import P.CMFieldProperties_M94889

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open FiniteGroupBounds

section Circular

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma involution_transversal_swap (hW : Order.NormalizedGroupWeight W δ) (a b : Γ) : Order.exists_involution_transversal W b a = -Order.exists_involution_transversal W a b := by
  have h := hW.inv (a⁻¹ * b)
  rw [mul_inv_rev, inv_inv] at h
  unfold Order.exists_involution_transversal
  linarith

private lemma transversal_relation_transitive (hW : Order.NormalizedGroupWeight W δ) {a b c : Γ} (hab : Order.exists_involution_transversal W a b = 1)
    (hbc : Order.exists_involution_transversal W b c = 1) : Order.exists_involution_transversal W a c = 1 := by
  have h1 : W 1 = 0 := by
    have h := hW.inv 1
    rw [inv_one] at h
    omega
  have ha : a ≠ 1 := by
    rintro rfl
    simp [Order.exists_involution_transversal, h1] at hab
  have hb : b ≠ 1 := by
    rintro rfl
    simp [Order.exists_involution_transversal, h1] at hbc
  have hc : c ≠ 1 := by
    rintro rfl
    simp [Order.exists_involution_transversal, h1, hW.inv] at hbc
  have hab' : a ≠ b := by
    rintro rfl
    simp [Order.exists_involution_transversal, h1] at hab
  have hbc' : b ≠ c := by
    rintro rfl
    simp [Order.exists_involution_transversal, h1] at hbc
  have hac : a ≠ c := by
    rintro rfl
    have := involution_transversal_swap hW a b
    omega
  have key : Order.exists_involution_transversal W a c = Order.exists_involution_transversal W a b + Order.exists_involution_transversal W b c - Order.exists_involution_transversal W (a⁻¹ * b) (a⁻¹ * c) := by
    have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
    unfold Order.exists_involution_transversal
    rw [e]
    ring
  have h2 := hW.unit (a⁻¹ * b) (a⁻¹ * c) (fun e => hab' (inv_mul_eq_one.mp e))
    (fun e => hac (inv_mul_eq_one.mp e)) (fun e => hbc' (mul_left_cancel e))
  have h3 := hW.unit a c ha hc hac
  omega

private lemma eq_or_related_of_related (hW : Order.NormalizedGroupWeight W δ) {a b c : Γ} (h1 : a = b ∨ Order.exists_involution_transversal W a b = 1)
    (h2 : b = c ∨ Order.exists_involution_transversal W b c = 1) : a = c ∨ Order.exists_involution_transversal W a c = 1 := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inr (transversal_relation_transitive hW h1 h2)

private lemma eq_or_related_list_prod {G : Type} [Group G] (hW : Order.NormalizedGroupWeight W δ) (f : G → Γ)
    (l : List (MulAut G)) (hl : ∀ ψ ∈ l, ∀ g, f g = f (ψ g) ∨ Order.exists_involution_transversal W (f g) (f (ψ g)) = 1)
    (g : G) : f g = f (l.prod g) ∨ Order.exists_involution_transversal W (f g) (f (l.prod g)) = 1 := by
  induction l generalizing g with
  | nil => exact Or.inl (by simp)
  | cons ψ t ih =>
    rw [List.prod_cons, MulAut.mul_apply]
    exact eq_or_related_of_related hW (ih (fun ψ' hψ' => hl ψ' (List.mem_cons_of_mem _ hψ')) g)
      (hl ψ (by simp) (t.prod g))

end Circular

theorem finite_group_condition_5 : global_hypothesis_2 := by
  intro differential_membership_iff hO d V _ _ ε m col φ l hm hdvd hmono hφ hl hfix i v
  have hC := differential_membership_iff.compatibility_condition_28
  have hW := differential_membership_iff.compatibility_condition_15
  have hN := differential_membership_iff.auxiliary_condition_22
  have hF := differential_membership_iff.reduction_condition_1
  by_contra nonvanishing_on_closed_ball_of_frequently
  obtain ⟨h, h_loc_16671, hoff⟩ := hO d V ε (bal_100 col i) v nonvanishing_on_closed_ball_of_frequently
  have step : ∀ ψ : MulAut (Order.DirectionalValuationData (d + 2)), (∃ col', Monotone col' ∧ preserves_valuation_coloring col' m ψ) → ∀ g,
      exists_real_invertible_intertwiner ε v g = exists_real_invertible_intertwiner ε v (ψ g) ∨ Order.exists_involution_transversal Order.set_pow_induction_1 (exists_real_invertible_intertwiner ε v g) (exists_real_invertible_intertwiner ε v (ψ g)) = 1 := by
    rintro ψ ⟨col', h_loc_11765, hψ⟩ g
    rcases (hF d V ε m col' ψ hdvd h_loc_11765 hψ v g).2 with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  have h_loc_14455 : exists_real_invertible_intertwiner ε v (φ h) = exists_real_invertible_intertwiner ε v h := by
    have e := hfix v h
    rw [MulAut.mul_apply] at e
    rcases step φ ⟨col, hmono, hφ⟩ h with e1 | e1
    · exact e1.symm
    · rcases eq_or_related_list_prod (hC d) (exists_real_invertible_intertwiner ε v) l (fun ψ hψ => step ψ (hl ψ hψ)) (φ h) with e2 | e2
      · rw [e] at e2
        exact e2
      · rw [e] at e2
        have := involution_transversal_swap (hC d) (exists_real_invertible_intertwiner ε v h) (exists_real_invertible_intertwiner ε v (φ h))
        omega
  have hconj : ∀ g ∈ fg_adjoin_and_is_transcendence_basis (bal_100 col i),
      φ g = (Order.card_le_of_derivative_lower_bound (bal_100 col i) ^ m)⁻¹ * g * Order.card_le_of_derivative_lower_bound (bal_100 col i) ^ m := by
    intro g hg
    unfold fg_adjoin_and_is_transcendence_basis at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hb : bal_100 col j = bal_100 col i := by
        simp only [bal_100, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        ext k
        simp [bal_100, hj]
      rw [hφ j, hb]
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]; group
    | inv x _ hx => rw [map_inv, hx]; group
  have ten_101 : ∀ (y : Order.DirectionalValuationData (d + 2)) (n : ℕ), paired_branch_step ε v y = v → paired_branch_step ε v (y ^ n) = v := by
    intro y n hy
    induction n with
    | zero => simpa using (hW d V ε v).2.1
    | succ n ih => rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 y).1, ih, hy]
  have hx : paired_branch_step ε v (Order.card_le_of_derivative_lower_bound (bal_100 col i) ^ m) = v := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul]
    exact ten_101 _ k ((hW d V ε v).2.2.2.2 _).2.2.2.2.1
  have h_loc_19198 : ∀ g, exists_real_invertible_intertwiner ε v (Order.card_le_of_derivative_lower_bound (bal_100 col i) ^ m * g) =
      exists_real_invertible_intertwiner ε v (Order.card_le_of_derivative_lower_bound (bal_100 col i) ^ m) * exists_real_invertible_intertwiner ε v g := by
    intro g
    rw [(((hW d V ε v).2.2.2.2 _).1 g).2, hx]
  refine hN d V ε (bal_100 col i) v h h_loc_16671 hoff m m hm hx ?_
  rw [h_loc_19198, ← h_loc_14455, hconj h h_loc_16671, ← h_loc_19198]
  congr 1
  group

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
