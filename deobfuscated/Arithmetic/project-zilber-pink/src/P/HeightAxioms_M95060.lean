import P.NormKroneckerEqMul_M76228
import P.SeparatingFormFamily_M30595

set_option autoImplicit false
namespace PolynomialMethods
open finite_scale_index

def HeightAxioms (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ s ∧ q.den ≤ s

def invariant_family_height_axioms {n g m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ} (c : Sym_100.SeparatingFormFamily L J₀ g m) (s : ℕ) : Prop :=
  g ≤ s ∧ m ≤ s ∧ (∀ i a b, HeightAxioms s (c.ρ i a b)) ∧ ∀ k a b, HeightAxioms s (c.z k a b)

def finite_index_condition_27 : Prop := ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s g m : ℕ)
  (c : Sym_100.SeparatingFormFamily L J₀ g m), J₀ ∈ homogeneous_system_of_integral_extension L → projective_point_field_condition L s → sta_100 L J₀ Γ s → invariant_family_height_axioms c s → (∃ J ∈ prime_quotient_substitution_relations L J₀, ∀ i, |J i| ≤ s) →
    uniform_genus_bound L J₀ Γ fun δ => ack 12 (δ + s + 1)

end PolynomialMethods
