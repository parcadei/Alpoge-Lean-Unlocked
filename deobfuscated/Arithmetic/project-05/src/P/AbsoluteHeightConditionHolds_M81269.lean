module
public import P.Sized_M66245
public import P.CoordinateNeZeroOfJacobian_M27337

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Field
open w_arith.V.ParametricPolynomialPresentation
open Fintype (card)

private theorem card_option_prod_fin_le_1 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem coordinate_eq_base_or_entry (X : FieldWithFinitelyGeneratedSubfield) {B : Type} (ξ : B → Fin X.s → X.K)
    (π : B → Equiv.Perm (Fin X.s)) (o : Option (B × Fin X.s)) (i : Fin X.s) :
    optional_coordinate_family X ξ π o i = X.T i ∨ ∃ b j, optional_coordinate_family X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · change iterate_field_tuple X (ξ b ∘ π b) ((k : ℕ) + 1) i = X.T i ∨
      ∃ b' j, iterate_field_tuple X (ξ b ∘ π b) ((k : ℕ) + 1) i = ξ b' j
    unfold iterate_field_tuple
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem distinguished_coordinate_step (X : FieldWithFinitelyGeneratedSubfield) (hs : 0 < X.s) {B : Type}
    (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) (b : B) (k : Fin X.s) :
    optional_index_degree (optional_predecessor (some (b, k))) < optional_index_degree (some (b, k)) ∧
      ∀ i ≠ option_index_or_zero hs (some (b, k)),
        optional_coordinate_family X ξ π (optional_predecessor (some (b, k))) i = optional_coordinate_family X ξ π (some (b, k)) i := by
  have eva_108 : ∀ i : Fin X.s, i ≠ k → ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) := fun i hi => by
    have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    omega
  by_cases hk : (k : ℕ) = 0
  · rw [optional_predecessor, ite_eq_left hk]
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    change X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    exact (ite_eq_right (by rw [eva_108 i hi]; omega)).symm
  · rw [optional_predecessor, ite_eq_right hk]
    refine ⟨by simp only [optional_index_degree]; omega, fun i hi => ?_⟩
    change (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
      if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), eva_108 i hi]

theorem absolute_height_condition_holds_2 : coordinate_tree_of_column_exchange := by
  intro indexed_block_matrix X hs B _ ξ hξ
  have hT : der_108 X.D X.T ≠ 0 := fun h => by
    simpa [h] using derivation_jacobian_mul_prod_eq_one X
  choose π hπ using fun b => indexed_block_matrix X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, der_108 X.D (optional_coordinate_family X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · change der_108 X.D (iterate_field_tuple X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [mixed_log_derivative_matrix_formula]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, optional_coordinate_family X ξ π, none, optional_predecessor, optional_index_degree,
    option_index_or_zero hs, card_option_prod_fin_le_1 B X.s, coordinate_eq_base_or_entry X ξ π, rfl, derivation_jacobian_mul_prod_eq_one X,
    fun o => ⟨hη o, coo_100 (hη o), ?_⟩, rfl, ?_, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact k.isLt
  · rintro (_ | ⟨b, k⟩) eva_108
    · exact absurd rfl eva_108
    · exact distinguished_coordinate_step X hs ξ π b k
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    change (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    exact ite_eq_left (by omega)

end w_arith.V.EffectiveForm_1.Field
