import P.OrderedRootData_M33554
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialCoordinates_2
open w_arith.EffectiveForm_1 MvPolynomial SearchHeights_1 Encodable
open scoped Classical

variable {V : Type} {G : ℕ → ℕ}

theorem bounded_locus_mono {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (le : b ≤ b') : bounded_locus_condition b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

theorem bounded_locus_congr {b : ℕ} {R S : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (e : ∀ y, S y ↔ R y) : bounded_locus_condition b S := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE, fun y => (e y).trans (h y)⟩

theorem bounded_locus_and (L : FormulaComplexityBounds G) {b : ℕ} {R S : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (h' : bounded_locus_condition b S) :
    bounded_locus_condition (G (b + 2)) fun y => R y ∧ S y := by
  refine bounded_locus_congr (L.all V Bool (fun j => cond j R S) (b + 2) ?_ fun j => ?_) fun y =>
    (⟨fun h j => ?_, fun h => ⟨h true, h false⟩⟩ : (R y ∧ S y) ↔ ∀ j, cond j R S y)
  · rw [Nat.card_eq_fintype_card, Fintype.card_bool]; omega
  · cases j
    · exact bounded_locus_mono h' (Nat.le_add_right _ _)
    · exact bounded_locus_mono h (Nat.le_add_right _ _)
  · cases j
    · exact h.2
    · exact h.1

theorem bounded_locus_coordinate_eq (L : FormulaComplexityBounds G) (u w : V) :
    bounded_locus_condition (G (primrec_homogeneous_vanishing_bound (X true - X false : MvPolynomial Bool ℤ))) fun y : V → ℂ => y u = y w :=
  bounded_locus_congr ((L.zero Bool (X true - X false) _ le_rfl).exists_polynomial_lift_with_support fun j => if j then u else w) fun y => by
    simp [sub_eq_zero]

def mat_100 {W : Type} (n : ℕ) (v : ℕ → Option (V ⊕ W)) (i : ℕ) : Option (V ⊕ Fin n) :=
  if hi : i < n then (v i).map (Sum.map id fun _ => ⟨i, hi⟩) else none

def indexed_coordinate_constraint {W : Type} {n : ℕ} (v : ℕ → Option (V ⊕ W)) (T : W → (V ⊕ Unit → ℂ) → Prop) (i : Fin n)
    (y : V ⊕ Fin n → ℂ) : Prop :=
  (v i).elim True (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))

theorem coordinate_elim_eq {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {y : V → ℂ} {A : W → ℂ} {u : Fin n → ℂ} {i : ℕ}
    (hi : i < n) (h : ∀ j, v i = some (.inr j) → u ⟨i, hi⟩ = A j) :
    (mat_100 n v i).elim 0 (Sum.elim y u) = (v i).elim 0 (Sum.elim y A) := by
  unfold mat_100
  rw [dif_pos hi]
  cases wed_100 : v i with
  | none => rfl
  | some s =>
    cases s with
    | inl k => rfl
    | inr j => exact h j wed_100

theorem bounded_coordinate_locus_1 (L : FormulaComplexityBounds G) {W : Type} {n b : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop}
    (hT : ∀ j, bounded_locus_condition b (T j)) (hb : G 0 ≤ b) (i : Fin n) : bounded_locus_condition b (indexed_coordinate_constraint v T i) := by
  show bounded_locus_condition b fun y => (v i).elim True
    (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))
  cases v i with
  | none => exact bounded_locus_mono (L.pure _ True 0) hb
  | some s =>
    cases s with
    | inl k => exact bounded_locus_mono (L.pure _ True 0) hb
    | inr j => exact (hT j).exists_polynomial_lift_with_support (Sum.elim Sum.inl fun _ => Sum.inr i)

theorem coordinate_test_inr_iff {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} {j : W} (wed_100 : v i = some (.inr j)) :
    indexed_coordinate_constraint v T i (Sum.elim y u) ↔ T j (Sum.elim y fun _ => u i) := by
  have e : (Sum.elim y u ∘ Sum.elim Sum.inl fun _ => Sum.inr i : V ⊕ Unit → ℂ) = Sum.elim y fun _ => u i :=
    funext fun s => by cases s <;> rfl
  unfold indexed_coordinate_constraint
  rw [wed_100]
  exact Iff.of_eq (congrArg (T j) e)

theorem coordinate_condition_of_sum_elim {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} (h : ∀ j, v i = some (.inr j) → T j (Sum.elim y fun _ => u i)) :
    indexed_coordinate_constraint v T i (Sum.elim y u) := by
  cases wed_100 : v i with
  | none => simp [indexed_coordinate_constraint, wed_100]
  | some s =>
    cases s with
    | inl k => simp [indexed_coordinate_constraint, wed_100]
    | inr j => exact (coordinate_test_inr_iff wed_100).2 (h j wed_100)

end w_arith.EffectiveForm_1.PolynomialCoordinates_2
