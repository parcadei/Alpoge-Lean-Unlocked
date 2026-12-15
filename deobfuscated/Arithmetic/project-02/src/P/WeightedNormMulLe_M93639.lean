module
public import P.DifferentialExpression_M29544

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_extension_condition_2
open MvPolynomial NumberField Module

section h_arg_6098
variable {k : Type} [Field k] {r : ℕ}

def exists_rational_shift_diagonal (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : MvPolynomial (Fin (r + 1)) k :=
  aeval (Sum.elim X X) p

def specialized_coordinate_polynomial (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i m : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  exists_rational_shift_diagonal (pderiv (Sum.inl m) (lam i)) * exists_rational_shift_diagonal (lam o) - exists_rational_shift_diagonal (lam i) * exists_rational_shift_diagonal (pderiv (Sum.inl m) (lam o))

def coordinate_derivative (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ m, aeval x (specialized_coordinate_polynomial lam o i m) * D (x m)

def two_block_coordinate_weight : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 1) fun _ => 0

def homogeneous_weight : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 0) fun _ => 1

def is_bihomogeneous (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (d e : ℕ) : Prop :=
  p.IsWeightedHomogeneous two_block_coordinate_weight d ∧ p.IsWeightedHomogeneous homogeneous_weight e

def height_condition_bihomogeneous_component (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k :=
  weightedHomogeneousComponent homogeneous_weight e (weightedHomogeneousComponent two_block_coordinate_weight d p)

variable {ι₁ : Type} {m : ℕ}

def combined_coordinate_polynomials (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (σ : Fin m → MvPolynomial (Fin (r + 1)) k) :
    (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k
  | .inl (j, b) => exists_rational_shift_diagonal (law j o) ^ 2 * X b ^ (2 * g - 2 * (exists_rational_shift_diagonal (law j o)).totalDegree)
  | .inr (i, l) => σ i * X l ^ (2 * g - (σ i).totalDegree)

def weighted_norm_mul_le (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (j : ι₁) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ b, a (.inl (j, b)) * X b ^ (2 * g - 2 * (exists_rational_shift_diagonal (law j o)).totalDegree)

def weighted_coordinate_polynomial_2 [Fintype ι₁] (g : ℕ) (o : Fin (r + 1))
    (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i l : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ j, weighted_norm_mul_le g o law a j * specialized_coordinate_polynomial (law j) o i l


theorem aeval_diagonal {k : Type} [Field k] {r : ℕ} {L : Type} [CommRing L] [Algebra k L] (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : aeval x (exists_rational_shift_diagonal p) = aeval (Sum.elim x x) p := by
  unfold exists_rational_shift_diagonal
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun i => aeval x (Sum.elim (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) X i)) = Sum.elim x x := by
    funext s
    cases s <;> simp
  rw [h]

theorem total_degree_diagonal_le {k : Type} [Field k] {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (exists_rational_shift_diagonal p).totalDegree ≤ p.totalDegree := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  unfold exists_rational_shift_diagonal
  rw [hh]
  exact totalDegree_rename_le _ _

theorem is_bihomogeneous.numerator_denominator_homogeneous {k : Type} [Field k] {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {d e : ℕ} (hp : is_bihomogeneous p d e) : p.IsHomogeneous (d + e) := by
  intro α hα
  rw [← hp.1 hα, ← hp.2 hα]
  simp only [Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  cases i <;> simp [two_block_coordinate_weight, homogeneous_weight]

theorem is_bihomogeneous.is_homogeneous_diagonal {k : Type} [Field k] {r : ℕ}
    {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : is_bihomogeneous p d e) :
    (exists_rational_shift_diagonal p).IsHomogeneous (d + e) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  have : exists_rational_shift_diagonal p = rename (Sum.elim id id) p := by
    unfold exists_rational_shift_diagonal
    rw [hh]
  rw [this]
  exact hp.numerator_denominator_homogeneous.rename_isHomogeneous

end h_arg_6098

def number_field_polynomial_height_condition_4 {F τ : Type} [Field F] [NumberField F] (C : ℕ) (s : ℝ) (p : MvPolynomial τ F) : Prop :=
  p.totalDegree ≤ C ∧ p.support.card ≤ C ∧ coeffHeight_1 p ≤ C * s

section Laws
variable (S : SmoothHomogeneousPresentation) {m n : ℕ}

def projective_coordinate_polynomial_condition (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.FieldValuedPoint S.E, P.BaseChangeCompatibility y

def polynomial_group_law_condition {ι₁ : Type} (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) : Prop :=
  ∀ (P Q : S.G.FieldValuedPoint S.E) x y, P.power_series_evaluation_condition σ → Q.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → Q.BaseChangeCompatibility y →
    (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (law j l)

end Laws
end Corollaries_1.LogCotangent_1.number_field_extension_condition_2
