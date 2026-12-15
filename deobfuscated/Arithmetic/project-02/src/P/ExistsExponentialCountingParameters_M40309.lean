module
public import P.Value_M53349

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
open MvPolynomial

variable (S : Type) [Fintype S] [DecidableEq S] (r : ℕ)

abbrev column_condition : Type := Option (S × Fin 4)

def dim : ℕ := Fintype.card (Fin (r + 1) × column_condition S) - 1

def one_le_valuation_of_integral_ratios : Fin (r + 1) × column_condition S ≃ Fin (dim S r + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm

abbrev MonicPlaneModel (ι : Type) : Type :=
  ((Fin (r + 1) × column_condition S) × (Fin (r + 1) × column_condition S)) ⊕ (ι × column_condition S) ⊕ (Fin (r + 1) × S × Fin 3)

variable {S r}

def Y {R : Type} [CommSemiring R] (p : Fin (r + 1) × column_condition S) : MvPolynomial (Fin (dim S r + 1)) R :=
  X (one_le_valuation_of_integral_ratios S r p)

def exists_exponential_counting_parameters (s : S) (j : Fin 2) : column_condition S := some (s, ![0, 2] j)

def den (s : S) (j : Fin 2) : column_condition S := some (s, ![1, 3] j)

variable {k : Type} [Field k] {ι : Type}

def rational_shadow_estimate (l : Fin (r + 1)) (s : S) (t : Fin 3) : MvPolynomial (Fin (dim S r + 1)) k :=
  ![Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2,
    Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none),
    Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2] t

def eqns (ρ : ι → MvPolynomial (Fin (r + 1)) k) : MonicPlaneModel S r ι → MvPolynomial (Fin (dim S r + 1)) k
  | .inl (p, q) => Y p * Y q - Y (p.1, q.2) * Y (q.1, p.2)
  | .inr (.inl (i, κ)) => rename (fun m => one_le_valuation_of_integral_ratios S r (m, κ)) (ρ i)
  | .inr (.inr (l, s, t)) => rational_shadow_estimate l s t

variable (S)

def sum_index_equiv_1 (g : ℕ) : Fin g ⊕ (S × Fin 2) ≃ Fin (g + Fintype.card (S × Fin 2)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

variable {S}

def induced_index_set (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (j : Fin (dim S r + 1)) : Finset (Fin (dim S r + 1)) :=
  Finset.univ.filter fun j' =>
    (((one_le_valuation_of_integral_ratios S r).symm j').1 ∈ Λ ((one_le_valuation_of_integral_ratios S r).symm j).1 ∧ ((one_le_valuation_of_integral_ratios S r).symm j').2 = ((one_le_valuation_of_integral_ratios S r).symm j).2) ∨
      (((one_le_valuation_of_integral_ratios S r).symm j).2 ≠ none ∧ ((one_le_valuation_of_integral_ratios S r).symm j').1 = ((one_le_valuation_of_integral_ratios S r).symm j).1)

def column_relation_polynomial (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (κ : column_condition S)
    (q : Fin (r + 1) × column_condition S) : MvPolynomial (Fin (dim S r + 1)) k :=
  if q.2 = κ then Y (b, κ) * rename (fun m => one_le_valuation_of_integral_ratios S r (m, κ)) (c q.1) else 0

def column_constraint_polynomial (M : ℕ) (s : S) (j : Fin 2) (b : Fin (r + 1)) (κ : column_condition S) (q : Fin (r + 1) × column_condition S) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  if q = (b, none) then -Y (b, κ) ^ (M + 1)
  else if q = (b, exists_exponential_counting_parameters s j) then
    (if κ = none then Y (b, none) ^ M * Y (b, den s j) else Y (b, κ) ^ (M + 1))
  else 0

variable {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def coeff (ω : HomogeneousCoefficientSystem ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2))) (j j' : Fin (dim S r + 1)) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  match (sum_index_equiv_1 S ω.g).symm a with
  | .inl a => column_relation_polynomial (ω.c a ((one_le_valuation_of_integral_ratios S r).symm j).1) ((one_le_valuation_of_integral_ratios S r).symm j).1 ((one_le_valuation_of_integral_ratios S r).symm j).2 ((one_le_valuation_of_integral_ratios S r).symm j')
  | .inr (s, t) => column_constraint_polynomial ω.M s t ((one_le_valuation_of_integral_ratios S r).symm j).1 ((one_le_valuation_of_integral_ratios S r).symm j).2 ((one_le_valuation_of_integral_ratios S r).symm j')

def exi_110 {F : Type} [Field F] (c : S → F) : column_condition S → F
  | none => 1
  | some (s, t) => ![c s, (c s)⁻¹, 1 - c s, (1 - c s)⁻¹] t

def exists_homogeneous_tensor_poly {F : Type} [Field F] (z : Fin (r + 1) → F) (c : S → F) : Fin (dim S r + 1) → F :=
  fun j => z ((one_le_valuation_of_integral_ratios S r).symm j).1 * exi_110 c ((one_le_valuation_of_integral_ratios S r).symm j).2

end Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
