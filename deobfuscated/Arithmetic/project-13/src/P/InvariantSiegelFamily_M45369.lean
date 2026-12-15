import P.ExistsFiniteFiberOffExceptionalSet_M60383

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

structure SubobjectIntervalQuotient (A : MaskedCoefficientBounds) (n : ℕ) where
  c₀ : ℝ
  exists_bihomogeneous_coordinates : EquivariantRadialContraction A c₀
  W : Finset A.IntegralFieldRealization
  pmin : ℕ
  residue_polynomial_1 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ residue_polynomial_1
  lam : ℝ≥0
  κ : ℝ
  parameter_nonneg_4 : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, local_measure_index (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, ExactFibreBounds (ζ P.1) (ξ P.1) κ lam
  ThetaAdditionLaw : ℕ
  auxiliary_matrix_minor : ℝ
  η : ℝ
  one_le : 1 ≤ ThetaAdditionLaw
  inv_sq_pos : 0 < η

def gram_form_eq_quadratic_of_sum {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
def matrix_row_condition {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def weight_map_compatible {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := matrix_row_condition φ ∧ ∀ α v, gram_form_eq_quadratic_of_sum w' α v = gram_form_eq_quadratic_of_sum w α (φ v)
def weighted_incidence_operator {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev prime_power_residue_family_condition (A : MaskedCoefficientBounds) (n : ℕ) (P : A.IntegralFieldRealization) (𝒜 : Type) : Type := 𝒜 → characteristic_locus → ZMod ((P.1 : ℕ) ^ n)
def projective_direction_relation {A : MaskedCoefficientBounds} {𝒜 σ : Type} (P : A.IntegralFieldRealization) (w : σ → 𝒜 → A.Pol_101) : Prop :=
  IntegralDifferentialBasis (Matrix.of fun α l => P.2 (w α l))

namespace SubobjectIntervalQuotient
variable {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n)
def card : ℝ := S.W.card / A.dim
def wit_100 (y : A.M.F) : Prop := A.ProbabilityAction S.ThetaAdditionLaw S.auxiliary_matrix_minor y
def scaled_observable_preserves_invariant_tensors : ℝ := 2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2
def prime_density_constant : ℝ := 12 * (S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors) / S.η
def trdeg_of_independent_coordinate_polynomials : ℝ := √(8 * S.ThetaAdditionLaw * S.η)
def exists_uniform_approximation_exponent (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.residue_polynomial_1))
def hol_101 (m : ℝ) (q : A.IntegralFieldRealization → Prop) : Prop :=
  ∃ B : Finset A.IntegralFieldRealization, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def field_range_le_of_ratios_generate (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (P : A.IntegralFieldRealization) (E : prime_power_residue_family_condition A n P 𝒜) : (A.exists_residue_specialization P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def Inv_100 (Z : 𝒜 → augmented_index_sum) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : prime_power_residue_family_condition A n P 𝒜, modular_observable_condition ((P.1 : ℕ) ^ n) Z E p
def weighted_realization_estimate (P : A.IntegralFieldRealization) (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  projective_direction_relation P w ∧ ∀ E : prime_power_residue_family_condition A n P 𝒜, modular_observable_condition ((P.1 : ℕ) ^ n) Z E p →
      dist (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E) ≤ e
def PeriodicSubmodule (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.hol_101 m fun P => S.weighted_realization_estimate P Z w a y e p
def mem_valuation_relation_of_basis_power (I : Finset prime_measure_index) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.hol_101 m fun P => ∃ (Γ : Type) (E : characteristic_locus → Γ) (x : (A.exists_residue_specialization P).M.F), Indep E (PrimeLocalAnalysis.fin_110 I) ∧
    (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • x = x) ∧ (∀ g : configuration_permutation_subgroup, Indep (prime_power_lift_condition_reindex g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.map_105 P y) x ≤ e
def algebraic_coordinate_polynomial_condition (F : 𝒜 → augmented_index_sum) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.hol_101 m fun P => ∀ E : prime_power_residue_family_condition A n P 𝒜, modular_observable_condition ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.exists_residue_specialization P).M.F, (∀ h : configuration_permutation_subgroup, (∀ α, prime_power_lift_condition_reindex h (E α) = E α) → h • x = x) ∧ dist (A.map_105 P y) x ≤ e
def IndependentTriple (I : Finset prime_measure_index) (F : 𝒜 → augmented_index_sum) (g : configuration_permutation_subgroup) (p m : ℝ) : Prop :=
  S.hol_101 m fun P => ∃ E : prime_power_residue_family_condition A n P 𝒜, modular_observable_condition ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => prime_power_lift_condition_reindex g (E α) ω) (PrimeLocalAnalysis.fin_110 I)
structure ApproximateInvariantBounds (I : Finset prime_measure_index) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → configuration_permutation_subgroup) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.wit_100 y → S.wit_100 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : configuration_permutation_subgroup) (y : A.M.F), E.IntegralZeroSetBounds.permutation_support_condition I g → S.wit_100 y → Φ y - a' * isi_100 y.exists_maximal_ideal_of_valuation ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.wit_100 y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * isi_100 y.exists_maximal_ideal_of_valuation + a₁ * ε
end SubobjectIntervalQuotient

variable {A : MaskedCoefficientBounds} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def map_111 (S : SubobjectIntervalQuotient A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * sum_100 σ n S.κ x y * b y
def g_of_lefschetz_and_symmetric_operators (S : SubobjectIntervalQuotient A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(map_111 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
