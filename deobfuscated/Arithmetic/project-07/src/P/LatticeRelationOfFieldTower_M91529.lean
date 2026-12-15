module
public import P.NumberFieldTowerCondition_M35896

public section

namespace w_arith.PolynomialMeasure_10.admissible_support_index

namespace point_satisfies_system

private theorem ncard_le_one_of_all_eq {α : Type*} {s : Set α} (c : α) (h : ∀ x ∈ s, x = c) :
    (s.ncard : ℝ) ≤ 1 := by
  have hle := Set.ncard_le_ncard (show s ⊆ {c} from fun x hx => h x hx) (Set.finite_singleton c)
  rw [Set.ncard_singleton] at hle
  exact_mod_cast hle

private theorem lattice_relation_of_field_tower (hS : number_field_tower_condition) (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ)
    (forward backward : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ))
    (h_arg_12940 : ∀ p q r s, R p q r s → (r, s) = forward p q)
    (h_arg_12041 : ∀ p q r s, R p q r s → (p, q) = backward r s) :
    quartic_relation_sum d n R a ≤ lattice_coefficient_functional d n a ^ 2 := by
  have hbound := hS d n R 1 a
    (fun p _ q _ => ncard_le_one_of_all_eq (forward p q) fun derivation_residue_set h => h_arg_12940 p q derivation_residue_set.1 derivation_residue_set.2 h.2.2)
    (fun r _ s _ => ncard_le_one_of_all_eq (backward r s) fun exists_coordinate_slice_degree_lt_three h => h_arg_12041 exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2 r s h.2.2)
  simpa using hbound

end point_satisfies_system

open point_satisfies_system in
theorem point_system_of_tower (hS : number_field_tower_condition) (hQ : quadruple_weight_union_bound_and_swap) : point_satisfies_system := by
  intro d n a
  have h_loc_19963 : quartic_relation_sum d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄) a ≤ lattice_coefficient_functional d n a ^ 2 :=
    lattice_relation_of_field_tower hS d n _ a (fun p q => (p, q)) (fun r s => (r, s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hswap : quartic_relation_sum d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃) a ≤ lattice_coefficient_functional d n a ^ 2 :=
    lattice_relation_of_field_tower hS d n _ a (fun p q => (q, p)) (fun r s => (s, r))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hneg : quartic_relation_sum d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) a ≤ lattice_coefficient_functional d n a ^ 2 :=
    lattice_relation_of_field_tower hS d n _ a (fun p q => (-p, -q)) (fun r s => (-r, -s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have h_loc_11432 : quartic_relation_sum d n (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a ≤ lattice_coefficient_functional d n a ^ 2 :=
    (hQ d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) (fun _ _ _ _ => False) a).2.2.trans_le hneg
  have hcover := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₃ ∧ x₂ = x₄) ∨ (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).1
    (by
      rintro x₁ x₂ x₃ x₄ ⟨hsum, h | h | h⟩
      · exact Or.inr (Or.inr ⟨by linear_combination h, by linear_combination h - hsum⟩)
      · exact Or.inl ⟨h, by linear_combination hsum - h⟩
      · exact Or.inr (Or.inl ⟨h, by linear_combination hsum - h⟩))
  have h_loc_15793 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).2.1
  have h_loc_13279 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃)
    (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a).2.1
  linarith

end w_arith.PolynomialMeasure_10.admissible_support_index
