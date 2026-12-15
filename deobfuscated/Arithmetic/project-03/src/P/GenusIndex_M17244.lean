import P.Core_M96112

namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1 MvPolynomial

def polynomial_dependence_on {D ι : Type} (H : Set D) (x : D → ι → ℂ) (f : D → ℂ) : Prop :=
  ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧ ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0

variable {g : ℕ}

abbrev genus_index_1 (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev theta_coordinate_index (g M : ℕ) : Type := Der_100 g M ⊕ Der_100 g M

abbrev genus_indexed_polynomial_family (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ upper_triangular_indices g

noncomputable def matrix_polynomial_eval (M : ℕ) (P : genus_index_1 g) : theta_coordinate_index g M → ℂ :=
  Sum.elim (theta_value_at_level M P.1) (the_102 M P.1 P.2)

noncomputable def theta_value_derivative_vector (M : ℕ) (P : genus_index_1 g) (r : theta_coordinate_index g M) : genus_indexed_polynomial_family g → ℂ
  | .inl (.inl e) => if e = r.isRight then matrix_polynomial_eval M P r else 0
  | .inl (.inr j) => deriv (fun t : ℂ => matrix_polynomial_eval M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p => deriv (fun t : ℂ => matrix_polynomial_eval M (P.1 + t • upper_triangular_basis_matrix p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def theta_coordinate_value (M : ℕ) (f : genus_indexed_polynomial_family g → theta_coordinate_index g M) (P : genus_index_1 g) : ℂ :=
  (of fun s => theta_value_derivative_vector M P (f s)).det

noncomputable def theta_frame_value (M : ℕ) (f : Option (Fin g) → Der_100 g M) (P : genus_index_1 g) : ℂ :=
  (of fun s t : Option (Fin g) => theta_value_derivative_vector M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

def genus_function_condition (M k m : ℕ) (F : genus_index_1 g → ℂ) : Prop :=
  polynomial_dependence_on {d : genus_index_1 g × ℂˣ × ℂˣ | Siegel_1 d.1.1}
    (fun d r => (if r.isRight then d.2.2 else d.2.1 : ℂˣ) * matrix_polynomial_eval M d.1 r) fun d => d.2.1 ^ k * d.2.2 ^ m * F d.1

def polynomial_rank_condition_7 (g M : ℕ) : Prop :=
  (∀ f : genus_indexed_polynomial_family g → theta_coordinate_index g M, genus_function_condition M
    ((Finset.univ.filter fun i => ¬ (f i).isRight).card + 2 * (g + 2)) (Finset.univ.filter fun i => (f i).isRight).card
      (theta_coordinate_value M f)) ∧
    (∀ f, genus_function_condition M 2 (g + 1) (theta_frame_value (g := g) M f)) ∧
    ∀ f : Frame g M, polynomial_dependence_on {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | Siegel_1 d.1}
      (fun d b => d.2 * theta_value_at_level M d.1 b) fun d => d.2 ^ matrix_size_bound_3 g * derivation_divergence M d.1 f

def polynomial_elimination_hypothesis_2 : Prop := ∀ g : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, 0 < M → N ∣ M → polynomial_rank_condition_7 g M

end NumberFieldEmbeddings_1
