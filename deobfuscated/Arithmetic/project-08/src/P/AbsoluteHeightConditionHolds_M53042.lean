module
public import P.Sized_M66245
public import P.CoordinateNeZeroOfJacobian_M27337

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open w_arith.V.ParametricPolynomialPresentation
open Fintype (card)

private theorem card_option_prod_fin_le (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem coordinate_eq_base_or_entry (X : FieldWithFinitelyGeneratedSubfield) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (o : Option (B × Fin X.s)) (i : Fin X.s) :
    optional_coordinate_family X ξ π o i = X.T i ∨ ∃ b j, optional_coordinate_family X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · simp only [optional_coordinate_family, iterate_field_tuple, Function.comp_apply]
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem distinguished_coordinate_step (X : FieldWithFinitelyGeneratedSubfield) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (hs : 0 < X.s) (o : Option (B × Fin X.s)) (eva_108 : o ≠ none) :
    optional_index_degree (optional_predecessor o) < optional_index_degree o ∧
      ∀ i ≠ option_index_or_zero hs o, optional_coordinate_family X ξ π (optional_predecessor o) i = optional_coordinate_family X ξ π o i := by
  rcases o with _ | ⟨b, k⟩
  · exact absurd rfl eva_108
  · by_cases hk : (k : ℕ) = 0
    · have hp : optional_predecessor (some (b, k)) = none := ite_eq_left hk
      rw [hp]
      refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
      show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
      rw [ite_eq_right hlt]
    · have hp : optional_predecessor (some (b, k)) =
          some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
      rw [hp]
      refine ⟨?_, fun i hi => ?_⟩
      · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
        omega
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
        show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
          if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        by_cases h : (i : ℕ) < (k : ℕ) + 1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem absolute_height_condition_holds_2 : coordinate_tree_of_column_exchange := by
  intro indexed_block_matrix X hs B _ ξ hξ
  have hT : der_108 X.D X.T ≠ 0 := by
    intro h
    have h1 := derivation_jacobian_mul_prod_eq_one X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => indexed_block_matrix X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, der_108 X.D (optional_coordinate_family X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show der_108 X.D (iterate_field_tuple X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [mixed_log_derivative_matrix_formula]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, optional_coordinate_family X ξ π, none, optional_predecessor, optional_index_degree, option_index_or_zero hs,
    card_option_prod_fin_le B X.s, coordinate_eq_base_or_entry X ξ π, rfl, derivation_jacobian_mul_prod_eq_one X,
    fun o => ⟨hη o, coo_100 (hη o), ?_⟩, rfl, distinguished_coordinate_step X ξ π hs, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end w_arith.V.EffectiveForm_1.Field
