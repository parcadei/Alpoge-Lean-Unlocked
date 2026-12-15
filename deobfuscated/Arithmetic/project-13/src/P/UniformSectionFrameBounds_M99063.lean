import P.FermionicVacuumRelations_M95830
import P.PrescribedLocalFactors_M55115
import P.ResidueFieldSpecialization_M07516
import P.AdmissibleScale_M54950

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
def polynomial_height_bound_2 (n : ℕ) : ℕ := 12000 * n * (E.PrimeResidueEstimates.residue_index n * 530) ^ 2
def scaled_cube_pow_height_bound (n m : ℕ) : ℕ := (200 * m ^ 3) ^ polynomial_height_bound_2 n
end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition NumberField Module
open w_arith.E (ThresholdIndexedPath FiniteScaleParameters ContainsSpecialLinear_1 mem_sup_multiples_iff)

def number_field_size_bound (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * (log_discriminant F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev bounded_field_data (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  BoundedIntegerFamily F n (U ^ 13) (number_field_scale F n (U ^ 13)) (number_field_constant_1 F n)
structure DyadicScaleBounds (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  hundred_le_Q : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * inp_100 F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : inp_100 F ≤ U ∧ prime_field_constant F ≤ t
  size : 4 * number_field_scale F n (U ^ 13) ≤ V * J ∧ 0 ≤ matrix_height_constant F ∧ log_discriminant F ≤ number_field_prime_constant F ∧
    (Q : ℝ) ^ 100 * (matrix_height_constant F + number_field_prime_constant F + number_field_constant_1 F n) ≤ J
  level : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.PrimeResidueEstimates.residue_index n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def prime_scale_grid (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ =>
        ArithmeticScaleData.complex_matrix_reduction_consequences (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : MaskedCoefficientBounds} {n : ℕ}
def arithmetic_scale (S : SubobjectIntervalQuotient A n) (V U : ℕ) (J t : ℝ) : ArithmeticScaleData A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def block_model_of_quotient (S : SubobjectIntervalQuotient A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : IntegralSubsetMonomials A.F) : BlockMatrixModel A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  mon_empty := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  prime_parameter_2 := t ^ 2
  relation_scale := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (arithmetic_scale S V U J t).ρ
  ρ₁ := (arithmetic_scale S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure FermionicVacuumRelations (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) (b C Q V U p j₀ : ℕ) (J t : ℝ)
    (G : bounded_field_data A.F n U) (Ω : IntegralSubsetMonomials A.F) :
    Prop where
  par : DyadicScaleBounds A.F n Q V U p j₀ J t
  num : FiniteScaleParameters S₀ b J t
  exi_138 : ContainsSpecialLinear_1 n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = prime_scale_grid p G.r (V * J) G.ℓ t
  height_bound_of_log_estimate : MaskedPairFiniteness A 2000

def degree_lower_bound_and_dyadic_scales : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  number_field_size_bound (polynomial_height_bound_2 n) (scaled_cube_pow_height_bound n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ scaled_cube_pow_height_bound n m ∧ ∃ V U p j₀ t, DyadicScaleBounds F n (100 * m ^ 3) V U p j₀ J t
def real_bound_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ)
    (G : bounded_field_data F n U),
  DyadicScaleBounds F n Q V U p j₀ J t → (∀ z ∈ prime_scale_grid p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤
      V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (prime_scale_grid p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def block_model_weight_bound : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {S₀ : ThresholdIndexedPath A.d₀ n} {S : SubobjectIntervalQuotient A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : bounded_field_data A.F n U} {Ω : IntegralSubsetMonomials A.F}, FermionicVacuumRelations S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.scaled_observable_preserves_invariant_tensors ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.prime_density_constant ∧ S.prime_density_constant ≤
        24 * J ^ 5 ∧ S.trdeg_of_independent_coordinate_polynomials ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.ThetaAdditionLaw ∧ (S.ThetaAdditionLaw : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def finite_number_field_condition_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {S₀ : ThresholdIndexedPath A.d₀ n} {S : SubobjectIntervalQuotient A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : bounded_field_data A.F n U} {Ω : IntegralSubsetMonomials A.F}, FermionicVacuumRelations S₀ S b C Q V U p j₀ J t G Ω →
      (arithmetic_scale S V U J t).ScaleSeparationBounds
def number_field_prime_condition_10 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {S₀ : ThresholdIndexedPath A.d₀ n} {S : SubobjectIntervalQuotient A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : bounded_field_data A.F n U} {Ω : IntegralSubsetMonomials A.F}, FermionicVacuumRelations S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ prime_scale_grid p G.r (V * J) G.ℓ t, (arithmetic_scale S V U J t).Base z
def finite_place_family_condition : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {S₀ : ThresholdIndexedPath A.d₀ n} {S : SubobjectIntervalQuotient A n}
    {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : bounded_field_data A.F n U} {Ω : IntegralSubsetMonomials A.F}, FermionicVacuumRelations S₀ S b C Q V U p j₀ J t G Ω →
  AuxiliarySizeBounds (arithmetic_scale S V U J t) G (6 * n * (p + 1) ^ n)
def prime_splitting_condition_2 : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {S₀ : ThresholdIndexedPath A.d₀ n} {S : SubobjectIntervalQuotient A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : bounded_field_data A.F n U} {Ω : IntegralSubsetMonomials A.F}, FermionicVacuumRelations S₀ S b C Q V U p j₀ J t G Ω →
      (block_model_of_quotient S Q V U j₀ J t Ω).ScaleSeparationBounds_1
def quotient_block_prime_conditions : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} {S₀ : ThresholdIndexedPath A.d₀ n} {S : SubobjectIntervalQuotient A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : bounded_field_data A.F n U} {Ω : IntegralSubsetMonomials A.F}, FermionicVacuumRelations S₀ S b C Q V U p j₀ J t G Ω →
  (block_model_of_quotient S Q V U j₀ J t Ω).prime_local_condition_2 ∧ (block_model_of_quotient S Q V U j₀ J t Ω).prime_global_condition
def AlmostSuperadditiveObservable : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FiniteVariableData) (s : Pri_101.RationalUltrascale)
    (m : ℕ) (J : ℝ),
  E.PrimeListAlgorithms.CubicSplittingHeightData T s m → finite_variable_condition T → number_field_size_bound (polynomial_height_bound_2 T.n) (scaled_cube_pow_height_bound T.n m) F ≤ J →
    rational_scale_height_condition F T s m (scaled_cube_pow_height_bound T.n m) J

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
