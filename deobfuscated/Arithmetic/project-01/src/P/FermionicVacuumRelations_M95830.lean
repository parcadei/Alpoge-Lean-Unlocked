import P.ResidueFieldSpecialization_M24454

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
def prime_condition_of_meromorphic (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.modular_index_bound 2000 m ^ 2)
end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition NumberField
open w_arith.E (ThresholdIndexedPath FiniteScaleParameters ContainsSpecialLinear_1 mem_sup_multiples_iff modular_index_bound)

structure DyadicScaleBounds (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  hundred_le_Q : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (number_field_linear_independence_bound_1 F n (U ^ 13) + t ^ 2) ≤ J ∧ number_field_prime_constant F ≤ number_field_linear_independence_bound_1 F n (U ^ 13) ∧
    1 ≤ number_field_linear_independence_bound_1 F n (U ^ 13) ∧ log_discriminant F ≤ J
  level : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ modular_index_bound 2000 n ≤ J ∧ Real.log J ≤ t
def witt_matrix_coordinate_1 (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
def prime_scale_grid (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (ArithmeticScaleData.complex_matrix_reduction_consequences (t ^ 2) p (witt_matrix_coordinate_1 Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : MaskedCoefficientBounds} {n : ℕ}
structure Over (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * log_discriminant A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.residue_polynomial_1 = S₀.residue_polynomial_1 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.ThetaAdditionLaw = S₀.ThetaAdditionLaw ∧ S.auxiliary_matrix_minor = S₀.auxiliary_matrix_minor ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def arithmetic_scale (S : SubobjectIntervalQuotient A n) (U r : ℕ) (J t : ℝ) : ArithmeticScaleData A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, number_field_linear_independence_bound_1 A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
def block_model_of_quotient (S : SubobjectIntervalQuotient A n) (Q U j₀ : ℕ) (J t : ℝ) (G : SmallIntegerFamily A.F n (U ^ 13) (number_field_linear_independence_bound_1 A.F n (U ^ 13))) : BlockMatrixModel A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  prime_parameter_2 := t ^ 2
  relation_scale := witt_matrix_coordinate_1 Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (arithmetic_scale S U G.r J t).ρ
  ρ₁ := (arithmetic_scale S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure FermionicVacuumRelations (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : DyadicScaleBounds A.F n Q U p j₀ J t
  num : FiniteScaleParameters S₀ b J t
  exi_138 : ContainsSpecialLinear_1 n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = prime_scale_grid Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U

def real_bound_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), DyadicScaleBounds F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ prime_scale_grid Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (prime_scale_grid Q p r J t).card ≤ t ^ 3
def quotient_lift_of_exact_fibre_bounds : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S₀ : ThresholdIndexedPath A.d₀ n) (ξ : ∀ P : Nat.Primes, local_measure_index (p := P) (A.A₀.res P) n),
  EquivariantRadialContraction A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, ExactFibreBounds (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : SubobjectIntervalQuotient A n, Over S₀ S
def block_model_weight_bound : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  FermionicVacuumRelations S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.scaled_observable_preserves_invariant_tensors ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.prime_density_constant ∧ S.prime_density_constant ≤ 24 * J ^ 5 ∧ S.trdeg_of_independent_coordinate_polynomials ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.ThetaAdditionLaw ∧ (S.ThetaAdditionLaw : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def scale_separation_of_vacuum_relations : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  FermionicVacuumRelations S₀ S b C Q U p j₀ r J t → (arithmetic_scale S U r J t).ScaleSeparationBounds_1
def number_field_prime_condition_10 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  FermionicVacuumRelations S₀ S b C Q U p j₀ r J t → ∀ z ∈ prime_scale_grid Q p r J t, (arithmetic_scale S U r J t).Base z
def prime_splitting_condition_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : SmallIntegerFamily A.F n (U ^ 13) (number_field_linear_independence_bound_1 A.F n (U ^ 13))), FermionicVacuumRelations S₀ S b C Q U p j₀ G.r J t → (block_model_of_quotient S Q U j₀ J t G).ScaleSeparationBounds_1
def quotient_block_prime_conditions : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : SmallIntegerFamily A.F n (U ^ 13) (number_field_linear_independence_bound_1 A.F n (U ^ 13))), FermionicVacuumRelations S₀ S b C Q U p j₀ G.r J t →
  (block_model_of_quotient S Q U j₀ J t G).prime_local_condition_2 ∧ (block_model_of_quotient S Q U j₀ J t G).prime_global_condition

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
