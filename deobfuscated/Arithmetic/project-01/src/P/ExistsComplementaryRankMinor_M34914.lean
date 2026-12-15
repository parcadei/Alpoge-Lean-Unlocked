import P.GenusIndex_M17244
import P.PrescribedLocalFactors_M03790
import P.ExistsUniformModelThreshold_M15100

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ}

def quadratic_feature_vector (e : Bool) (x : Fin g → ℂ) : genus_indexed_polynomial_family g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def theta_summand_1 (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (b : V (Fin g))
    (t : genus_indexed_polynomial_family g) : ℂ :=
  ∑' l, quadratic_feature_vector e (exists_uniform_model_threshold b l) t * (ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term Ω b l)

def derivation_finset_family_compatibility (c : ℂ) (B : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧ Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure TwoSidedPhaseData (g M : ℕ) where
  left : FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M
  right : FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M
  phase : theta_coordinate_index g M → ℂ
  left_surjective : Function.Surjective left
  right_surjective : Function.Surjective right
  phase_pow_eq_one : ∀ r, phase r ^ (4 * M ^ 2) = 1
  perturbed_intersection_bound : ∀ χ, relation_map_condition χ → relation_map_condition (left ∘ χ)

namespace TwoSidedPhaseData

variable (s : TwoSidedPhaseData g M)

noncomputable def exists_complementary_rank_minor (P : genus_index_1 g) (r : theta_coordinate_index g M) : genus_indexed_polynomial_family g → ℂ :=
  s.phase r • theta_value_derivative_vector M P (r.map s.left s.right)

def genus_pair_relation (c d : ℂ) (P Q : genus_index_1 g) : Prop := ∃ B, derivation_finset_family_compatibility c B ∧
  ∀ r, theta_value_derivative_vector M P r = (if r.isRight then d else c) • s.exists_complementary_rank_minor Q r ᵥ* B

def PrescribedLocalFactors (P Q : genus_index_1 g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.genus_pair_relation c d P Q

def torsion_phase_transformation : Prop :=
  (∀ P, Adj_101 P.1 → ∃ Q, Adj_101 Q.1 ∧ s.PrescribedLocalFactors P Q) ∧ ∀ Q, Adj_101 Q.1 → ∃ P, Adj_101 P.1 ∧ s.PrescribedLocalFactors P Q

end TwoSidedPhaseData

noncomputable def matrix_form_value (P : genus_index_1 g) (x : Fin g → ℝ) : ℝ := period_quadratic_value P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure ReducedThetaPoint (M : ℕ) (P : genus_index_1 g) : Prop where
  reduced : Med_100 P.1
  abs_re_le_half : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ matrix_form_value P fun i => l i / M

structure ThetaQuadraticLowerBound (M R : ℕ) (P : genus_index_1 g) : Prop where
  reciprocal_radius_condition : matrix_tolerance_condition (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ matrix_form_value P fun i => l i / M

noncomputable def symmetric_coordinate_matrix (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : genus_index_1 g :=
  (exists_pos_period_on M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def symmetric_exponent_vector (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end NumberFieldEmbeddings_1
