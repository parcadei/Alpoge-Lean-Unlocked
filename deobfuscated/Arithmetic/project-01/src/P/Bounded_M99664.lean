import P.Closed_M45727

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting_1
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}
def exists_bounded_galois_extension (C : ℕ) (P : Set (Fin (N + 1) → k)) : Set (Fin (N + 1) → k) :=
  {x | x ≠ 0 ∧ ∀ A : MvPolynomial (Fin (N + 1)) k, A.totalDegree ≤ C → (∀ y ∈ P, eval y A = 0) → eval x A = 0}
def CutOutInWeight_1 (D : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := exists_bounded_galois_extension D Y = Y ∧ ∀ y ∈ Y, ∀ c : k, c ≠ 0 → c • y ∈ Y
def projective_point_condition (n : ℕ) (P : Set (Fin (N + 1) → k)) : Prop := ∃ x : Fin n → Fin (N + 1) → k, ∀ y ∈ P, ∃ i, ∃ c : k, y = c • x i
def ProjectiveEndomorphismData.Bounded_1 (f : ProjectiveEndomorphismData k N d) (D C : ℕ) : Prop := ∀ Y, CutOutInWeight_1 D Y →
  point_set_relation (f.card_le_degree_pow ∩ Y) (exists_bounded_galois_extension C (f.card_le_degree_pow ∩ Y)) ∧ ∀ n, projective_point_condition n (f.card_le_degree_pow ∩ Y) → projective_point_condition C (f.card_le_degree_pow ∩ Y)
def polynomial_matrix_condition_6 : Prop := ∀ (N d D : ℕ) (f : ProjectiveEndomorphismData ℂ N d), 2 ≤ d → ∃ C, f.Bounded_1 D C
def polynomial_lifting_condition_2 : Prop := ∀ (N d D : ℕ) (H : ℝ), 2 ≤ d → ∃ C : ℕ, ∃ ε > (0 : ℝ), ∀ f : ProjectiveEndomorphismData base_field N d, (∀ i m, height_1 ![1, (f.F i).coeff m] ≤ H) →
  f.Bounded_1 D C ∧ ∀ Y, CutOutInWeight_1 D Y → ∀ η ∈ Set.Ioc 0 ε, ∃ Z, CutOutInWeight_1 C Z ∧ f.small η ∩ Y ⊆ Z ∧ Z ⊆ Y ∧ point_set_relation (f.small (C * η)) Z
end DynamicalSetting_1
