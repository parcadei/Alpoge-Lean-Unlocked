import P.FinsumOverFiberEqBaseAddIte_M06603

noncomputable section

namespace w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation

open NumberField Height MvPolynomial Module

def bounded_multi_indices (q D : ℕ) : Finset (Fin q →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple q D).map Finsupp.equivFunOnFinite.symm.toEmbedding

def fixed_degree_multiindex_card_bound : Prop :=
  ∀ q D : ℕ, (∀ μ : Fin q →₀ ℕ, μ ∈ bounded_multi_indices q D ↔ μ.degree = D) ∧ (0 < q → (bounded_multi_indices q D).card ≤ (D + 1) ^ (q - 1))

def homogeneous_span_of_no_common_zero : Prop :=
  homogeneous_mem_span_of_common_zeros → ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (f : ι → MvPolynomial (Fin q) F),
    0 < q → (∀ a, (f a).IsHomogeneous m) →
    (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous (number_field_degree_bound q m) →
      g ∈ Submodule.span F (Set.range fun p : bounded_multi_indices q (number_field_degree_bound q m - m) × ι => monomial p.1.1 1 * f p.2)

def homogeneous_span_criterion : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F), (∀ b, (e b).IsHomogeneous D) →
    (∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) →
    ∃ complexity_select_option : bounded_multi_indices q D → β, (Matrix.of fun μ ν : bounded_multi_indices q D => (e (complexity_select_option μ)).coeff ν).det ≠ 0

def homogeneous_coordinate_expansion : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F) (complexity_select_option : bounded_multi_indices q D → β),
    (∀ b, (e b).IsHomogeneous D) → ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D →
      C (Matrix.of fun μ ν : bounded_multi_indices q D => (e (complexity_select_option μ)).coeff ν).det * g =
        ∑ μ, C (Matrix.vecMul (fun ν : bounded_multi_indices q D => g.coeff ν)
          (Matrix.of fun μ ν : bounded_multi_indices q D => (e (complexity_select_option μ)).coeff ν).adjugate μ) * e (complexity_select_option μ)

def number_field_polynomial_condition_211 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S κ : Type) [Fintype S] [DecidableEq S] [Fintype κ] (M : Matrix S S F)
    (c : κ → F), (∀ i j, M i j = 0 ∨ ∃ k, M i j = c k) → M.det ≠ 0 →
    logHeight (fun p : S × S => M.adjugate p.1 p.2) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) * logHeight c + 2 * finrank ℚ F * (Fintype.card S : ℝ) ^ 2

def log_height_of_scaled_coordinate_powers : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q D : ℕ) (x : Fin q → F),
    logHeight (fun μ : bounded_multi_indices q D => eval x (monomial μ.1 (1 : F))) ≤ D * logHeight x

def polynomial_condition_of_system_and_homogeneity : Prop :=
  homogeneous_mem_span_of_common_zeros → fixed_degree_multiindex_card_bound → homogeneous_span_of_no_common_zero → homogeneous_span_criterion → homogeneous_coordinate_expansion → number_field_polynomial_condition_211 → log_height_of_scaled_coordinate_powers →
    degree_mul_log_height_le_eval_height_add_error

end w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation
