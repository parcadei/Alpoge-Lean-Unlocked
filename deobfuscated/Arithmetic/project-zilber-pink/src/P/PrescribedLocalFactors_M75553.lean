import P.ExistsNormalizedGenericPoint_M58505
import P.Cone_M21499

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def period_matrix_factor (Ω : Matrix ν ν ℂ) (A : Option ν → V ν) : ℂ := (of fun i j => exists_glued_residue_data Ω (A i) j).det

def congruent_mod_valuation (n : ℕ) (a a' : V ν) : Prop := ∃ l, a - a' = torsion_card_le_degree_pow n l

noncomputable def period_matrix_first_pivot_transform (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive SiegelGeneratorStep : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : SiegelGeneratorStep Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) : SiegelGeneratorStep Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : SiegelGeneratorStep Ω (period_matrix_first_pivot_transform i Ω)

structure PhasedCongruenceEquiv (ν : Type) where
  map : V ν ≃ V ν
  phase : V ν → ℂ
  map_relation_iff : ∀ n a a', congruent_mod_valuation n (map a) (map a') ↔ congruent_mod_valuation n a a'
  map_zero : congruent_mod_valuation 2 (map 0) 0
  norm_phase_eq_one_1 : ∀ a, ‖phase a‖ = 1
  phase_pow_eq_one : ∀ M l, Even M → phase (torsion_card_le_degree_pow M l) ^ (4 * M) = 1

def PhasedCongruenceEquiv.PrescribedLocalFactors (γ : PhasedCongruenceEquiv ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, EvenAutomorphicFunctionConditions Ω a = c * γ.phase a * EvenAutomorphicFunctionConditions Ω' (γ.map a)) ∧ ∀ A, period_matrix_factor Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * period_matrix_factor Ω' fun i => γ.map (A i)) ^ 4

def PhasedCongruenceEquiv.torsion_phase_transformation (γ : PhasedCongruenceEquiv ν) : Prop :=
  (∀ Ω, Adj_101 Ω → ∃ Ω', Adj_101 Ω' ∧ γ.PrescribedLocalFactors Ω Ω') ∧ ∀ Ω', Adj_101 Ω' → ∃ Ω, Adj_101 Ω ∧ γ.PrescribedLocalFactors Ω Ω'

def matrix_tolerance_condition (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def exists_pos_period_on (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure MatrixReductionDomain (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  exi_130 : ∀ Ω ∈ F, Adj_101 Ω
  reduce : ∀ Ω, Adj_101 Ω → ∃ Ω' ∈ F, Relation.ReflTransGen SiegelGeneratorStep Ω Ω'
  reciprocal_radius_condition : ∀ Ω ∈ F, matrix_tolerance_condition (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, Adj_101 Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r → Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : FiniteRelationWitnesses ν N, 1 / 2 ≤ ‖EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → FiniteRelationWitnesses ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖period_matrix_factor Ω fun i => a + field_range_le_of_ratios_generate (I i)‖) ∧
      ∃ q, congruent_mod_valuation 4 q 0 ∧ ∀ a, congruent_mod_valuation 2 a q → ‖EvenAutomorphicFunctionConditions Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  projective_derivative_injective : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : FiniteRelationWitnesses ν N, HasDerivAt (fun t : ℂ => EvenAutomorphicFunctionConditions (Ω + t • Z) (field_range_le_of_ratios_generate b)) (c * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b)) 0) → Z = 0

end

def local_factor_finite_matrix_condition : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), Adj_101 Ω → ∀ a, exists_glued_residue_data Ω a none = EvenAutomorphicFunctionConditions Ω a ∧
  ∀ m j, exists_glued_residue_data Ω (a + exists_kernel_vector_or_bounded_multiplier m) j = ex (sym a (exists_kernel_vector_or_bounded_multiplier m) + (m.1 ⬝ᵥ m.2 : ℤ)) * exists_glued_residue_data Ω a j

def prescribed_local_factors_of_siegel_steps : Prop := ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), Adj_101 Ω → Relation.ReflTransGen SiegelGeneratorStep Ω Ω' →
  ∃ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation ∧ γ.PrescribedLocalFactors Ω Ω'

def exists_congruent_nonzero_automorphic_value : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), Adj_101 Ω → ∀ q, ∃ a, congruent_mod_valuation 2 a q ∧ EvenAutomorphicFunctionConditions Ω a ≠ 0

def ResidueFieldSpecialization : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), MatrixReductionDomain (N g) (R g) F

def derivation_tuple_condition : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → matrix_tolerance_condition (1 / R) Ω →
  ∀ a j, ‖exists_glued_residue_data Ω a j‖ ≤ (10 * R) ^ (g + 1)

def finite_matrix_estimate_6 : Prop := ∀ (g M : ℕ) (b : FiniteRelationWitnesses (Fin g) M) (j : Option (Fin g)),
  ArithmeticAnalysis.has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (2 * g + 2) fun ξ => j.elim 1 (fun _ => (M : ℂ)) * exists_glued_residue_data (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate b) j

end NumberFieldEmbeddings_1
