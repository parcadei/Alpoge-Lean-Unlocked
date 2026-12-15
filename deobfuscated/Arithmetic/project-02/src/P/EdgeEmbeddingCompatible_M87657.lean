import P.ModelLiftingPrinciples_M72197

noncomputable section

open Set Filter Equiv

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
open Order FiniteGroupBounds

section
variable {d D : ℕ} {V : Type} [DecidableEq V]

def edge_family_condition_1 (ε : Fin d → Sym2 V) : Prop := ∀ v w, ∃ n : ℕ, paired_branch_step ε v (card_le_of_derivative_lower_bound .univ ^ n) = w

def edge_embedding_compatible (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V) : Prop :=
  (∀ i, ε' (j i) = ε i ∧ ¬(ε i).IsDiag) ∧ ∀ p ∉ range j, (ε' p).IsDiag

end

def edge_embedding_condition (P : ∀ {d D : ℕ} {V : Type} [DecidableEq V],
    (Fin (d + 2) ↪o Fin (D + 2)) → (Fin (d + 2) → Sym2 V) → (Fin (D + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d D : ℕ) (V : Type) [DecidableEq V] [Fintype V] (j : Fin (d + 2) ↪o Fin (D + 2)) (ε : Fin (d + 2) → Sym2 V) ε',
    edge_embedding_compatible j ε ε' → P j ε ε'

def finite_filter_condition : Prop := edge_embedding_condition fun {d D _} _ j ε ε' => ∃ (π : Order.DirectionalValuationData (D + 2) →* Order.DirectionalValuationData (d + 2))
  (σ : Order.DirectionalValuationData (d + 2) →* Order.DirectionalValuationData (D + 2)), (∀ i, π (gen (j i)) = gen i ∧ σ (gen i) = gen (j i)) ∧
  (∀ p ∉ range j, π (gen p) = 1) ∧ (∀ S, π (card_le_of_derivative_lower_bound S) = card_le_of_derivative_lower_bound {i | j i ∈ S}) ∧ ∀ v,
    (∀ g, paired_branch_step ε v (π g) = paired_branch_step ε' v g ∧ exists_real_invertible_intertwiner ε v (π g) = π (exists_real_invertible_intertwiner ε' v g)) ∧
    ∀ g, paired_branch_step ε' v (σ g) = paired_branch_step ε v g ∧ exists_real_invertible_intertwiner ε' v (σ g) = σ (exists_real_invertible_intertwiner ε v g)

def finite_filter_condition_3 : Prop := box_parametrization_principle fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → Closed_1 ε S v → ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, paired_branch_step ε v g = v → exists_real_invertible_intertwiner ε v g = 1

def finite_filter_condition_2 : Prop := edge_embedding_condition fun j ε ε' => ∀ S, (∀ v, Closed_1 ε {i | j i ∈ S} v) →
  (∀ p ∈ S, ∀ q ∈ S, p ∉ range j → q ∉ range j → ∀ v ∈ ε' p, ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, paired_branch_step ε' v g ∈ ε' q → p = q) → ∀ v, Closed_1 ε' S v

def not_closed_of_distinct_loops : Prop := box_parametrization_principle fun ε => ∀ S v, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ε p = s(v, v) → ε q = s(v, v) → ¬Closed_1 ε S v

def finite_filter_hypothesis : Prop := edge_embedding_condition fun j ε ε' => ∀ (col : _ → ℕ) v, edge_family_condition_1 ε → ¬Closed_1 ε .univ v → Monotone col →
  (∀ n t : ℕ, ¬uniform_polynomial_criterion ε' .univ v (card_le_of_derivative_lower_bound .univ ^ n * card_le_of_derivative_lower_bound {p | col p ≤ t})) →
    (∀ n t : ℕ, ¬uniform_polynomial_criterion ε .univ v (card_le_of_derivative_lower_bound .univ ^ n * card_le_of_derivative_lower_bound {i | col (j i) ≤ t})) ∧
      ∀ p ∉ range j, ∃ w, ¬Closed_1 ε {i | col (j i) = col p} w

def finite_family_limit_condition : Prop := box_parametrization_principle fun ε => ∀ S v, ¬Closed_1 ε S v → ∃ g ∈ fg_adjoin_and_is_transcendence_basis S, uniform_polynomial_criterion ε S v g

def finite_filter_property : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.DirectionalValuationData (d + 2))) (l : List (MulAut (Order.DirectionalValuationData (d + 2)))), 0 < m →
  (Fintype.card V).factorial ∣ m → Monotone col → preserves_valuation_coloring col m φ → (∀ ψ ∈ l, ∃ col', Monotone col' ∧ preserves_valuation_coloring col' m ψ) →
    preserves_edge_data (l.prod * φ) ε → ∀ i v, Closed_1 ε (bal_100 col i) v

def finite_family_filter_condition : Prop := box_parametrization_principle fun ε => ∀ π φ ε', CompatibleReductionLift π φ → (∀ v i, paired_branch_step ε' v (φ (gen i)) = flat_condition_transpose (ε i) v) →
  (∀ i, (ε i).IsDiag → ∀ v ∈ ε i, exists_real_invertible_intertwiner ε' v (φ (gen i)) ≠ 1) → PrescribedLocalFactors φ ε ε'

def finite_index_filter_condition_1 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  edge_family_condition_1 ε → ∃ c : {t // exists_real_invertible_intertwiner ε v t = t ∧ uniform_polynomial_criterion ε .univ v t} → {t // exists_real_invertible_intertwiner ε v t = t ∧ uniform_polynomial_criterion ε .univ v t} → ℝ, AlternatingDefectBound c ∧
    (∀ s t t', t'.1 = exists_real_invertible_intertwiner ε v ((card_le_of_derivative_lower_bound .univ ^ Fintype.card V)⁻¹ * t.1 * card_le_of_derivative_lower_bound .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, PrescribedLocalFactors φ ε ε → ∀ s t s' t', s'.1 = exists_real_invertible_intertwiner ε v (φ s.1) → t'.1 = exists_real_invertible_intertwiner ε v (φ t.1) → c s' t' = c s t

def filter_finiteness_condition : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  edge_family_condition_1 ε → ¬Closed_1 ε .univ v → Nonempty (ResidualGroupTower ε v)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
