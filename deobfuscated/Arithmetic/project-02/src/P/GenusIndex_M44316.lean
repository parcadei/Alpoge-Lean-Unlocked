import P.DerivationRankConditions_M30620

namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1 MvPolynomial

variable {g : ℕ}

abbrev genus_index_1 (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev theta_coordinate_index (g M : ℕ) : Type := Der_100 g M ⊕ Der_100 g M

abbrev genus_indexed_polynomial_family (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ upper_triangular_indices g

noncomputable def matrix_polynomial_eval (M : ℕ) (P : genus_index_1 g) : theta_coordinate_index g M → ℂ :=
  Sum.elim (theta_value_at_level M P.1) (the_102 M P.1 P.2)

noncomputable def theta_value_derivative_vector (M : ℕ) (P : genus_index_1 g) (r : theta_coordinate_index g M) : genus_indexed_polynomial_family g → ℂ
  | .inl (.inl e) => if e = r.isRight then matrix_polynomial_eval M P r else 0
  | .inl (.inr j) =>
    deriv (fun t : ℂ => matrix_polynomial_eval M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p =>
    deriv (fun t : ℂ => matrix_polynomial_eval M (P.1 + t • upper_triangular_basis_matrix p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def theta_frame_value (M : ℕ) (f : Option (Fin g) →
    Der_100 g M) (P : genus_index_1 g) : ℂ :=
  (of fun s t : Option (Fin g) => theta_value_derivative_vector M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

end NumberFieldEmbeddings_1
