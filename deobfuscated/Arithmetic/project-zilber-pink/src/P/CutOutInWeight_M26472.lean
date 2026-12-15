import P.DifferentialGeneratingSystem_M99013

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open Matrix finite_scale_index ArithmeticMatrix

variable {n : ℕ}

def HeightAxioms (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def projective_point_field_condition (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ HeightAxioms s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAxioms s x}

def sta_100 (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, ArithmeticMatrix.real_matrix_condition D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, ArithmeticMatrix.real_matrix_condition D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def bounded_degree_functions_1 (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → ArithmeticMatrix.DifferentialGeneratingSystem D μ₀ → ℂ),
    (∀ χ ∈ s, HeightAxioms δ χ ∧ ArithmeticMatrix.IsForm_1 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, ArithmeticMatrix.IntegralDifferentialBasis D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def CutOutInWeight_1 (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop := is_admissible_matrix.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (bounded_degree_functions_1 D μ₀ Γ δ) V

def ideal_rank_relation (V W : Set (Fin n → ℂ)) : Prop := is_admissible_matrix.domain_pair_condition (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) (ArithmeticMatrix.dyadic_derivation_condition D μ₀ Γ) V W

def ValuationExtensionWithFrame (W Z : Set (Fin n → ℂ)) : Prop := Maximal (fun Y => is_admissible_matrix.matrix_domain_condition (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) Y ∧ Y ⊆ Z) W

def uniform_genus_bound (C : ℕ → ℕ) : Prop := ∀ V, is_admissible_matrix.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) V → (∃ δ, CutOutInWeight_1 D μ₀ Γ δ V) ∧
  ∀ δ, CutOutInWeight_1 D μ₀ Γ δ V → {W | ideal_rank_relation D μ₀ Γ V W}.Finite ∧ {W | ideal_rank_relation D μ₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, ideal_rank_relation D μ₀ Γ V W → ∃ Z, CutOutInWeight_1 D μ₀ Γ (C δ) Z ∧ ValuationExtensionWithFrame D μ₀ Γ W Z

def genus_bound_core_condition : Prop := ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D → projective_point_field_condition D s → sta_100 D μ₀ Γ s → uniform_genus_bound D μ₀ Γ fun δ => ack 26 (δ + s + 1)

def zilber_pink_condition : Prop := ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D → projective_point_field_condition D s → sta_100 D μ₀ Γ s →
    (∀ x ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 0, (∀ v ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 1 ∪ transfer_invariant_valuation_predicate D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
      uniform_genus_bound D μ₀ Γ fun δ => ack 14 (δ + s + 1)

def zilber_pink_height_condition_2 : Prop := ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
  μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D → ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ → ∃ C, uniform_genus_bound D μ₀ Γ C

end ArithmeticAlgebra
