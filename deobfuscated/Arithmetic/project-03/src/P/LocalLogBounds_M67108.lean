import P.ExistsAdjoinCoeffsOfValuationCover_M09223
import P.ConstantSizeC_M35199
import P.WittCoordinateLift_M64596

namespace w_arith.PrimeSumEstimates
def local_log_prime_level_bound (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def prime_power_bound_1 (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * local_log_prime_level_bound (c * n) ^ 2) *
  (128 * n ^ 3 * local_log_prime_level_bound (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def prime_power_level_bound (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * prime_power_bound_1 c n E ^ 2)
def residue_level_bound (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def prime_level_bound_of_quaternary_bound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (residue_level_bound s k) (weighted_order_bound.log_card_bound a s n k) + 1) * weighted_order_bound.log_card_bound a s n k
def prime_residue_bound_of_binary_bound (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := weighted_order_bound.recursive_index_bound (prime_level_bound_of_quaternary_bound (prime_power_level_bound L))
end w_arith.PrimeSumEstimates

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.number_field_zeta_condition E
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)
open Ari_102.Pri_101.PolynomialElimination_2 (Pol_101 uniform_projective_property weight_filtration weight_filtration_submodule coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero integer_witt_lift ev)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section CMFieldProperties_1
variable {ι V : Type}
def seven_index_lattice_pairs (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : BoundedLatticePairs (SevenIndexConstraint ι V) :=
  .fold_lattice_pairs (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def perturb_constraint (e : ℝ) : SevenIndexConstraint ι V → SevenIndexConstraint ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def threshold_constraint (x : ℝ) : SevenIndexConstraint ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def exists_common_source_indices (field_tower_polynomial_criterion : V → ℝ) (r : WeightedFiniteSupport ι V) : BoundedLatticePairs (SevenIndexConstraint ι V) := .atom (.t r.z r.T (field_tower_polynomial_criterion r.z))

structure LocalLogBounds [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : BoundedLatticePairs (SevenIndexConstraint ι V) → BoundedLatticePairs (SevenIndexConstraint ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ weight_filtration p dep (padic_matrix_set_transform p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ weight_filtration_submodule dep (padic_matrix_set_transform p) (integer_witt_lift p (padic_matrix_set_transform p) (y v)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) ((c - a - 2 * e) * N)) →
      ev (padic_matrix_set_transform p) dep (integer_witt_lift p (padic_matrix_set_transform p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (seven_index_lattice_pairs w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : BoundedLatticePairs (SevenIndexConstraint ι V)) (F : Pol_101 (padic_matrix_set_transform p) dep), T.Nonempty → 3 * e ≤ a →
    K.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → matrix_list_prod_bound K ≤ k → ev (padic_matrix_set_transform p) dep (integer_witt_lift p (padic_matrix_set_transform p) (y z)) F ≠ 0 →
    (∀ G ∈ weight_filtration p dep (padic_matrix_set_transform p) 1 (3 * e * N), ∃ h : F * G ∈ uniform_projective_property p dep (padic_matrix_set_transform p) N,
      (⟨F * G, h⟩ : uniform_projective_property p dep (padic_matrix_set_transform p) N) ∈ ConstantTuple_1.dual_lattice_submodule p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end CMFieldProperties_1

def prime_power_bound_condition (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : RationalUltrascale, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W n) (σ : ℝ)
      (X : G.NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      Pri_101.BlockNormalForm ζ (σ ^ 2) → PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      LocalLogBounds p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        Con_101.rel (G.residue_weighted_subobject s ζ X σ y (x.map (perturb_constraint (1 / E)))) (G.residue_weighted_subobject s ζ X σ y (x'.map (perturb_constraint (1 / E))))

section FiniteGenerationPrinciple
variable (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ)
def lattice_pair_length_condition (len : BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (exists_common_source_indices field_tower_polynomial_criterion r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (exists_common_source_indices field_tower_polynomial_criterion r) f.P + len (exists_common_source_indices field_tower_polynomial_criterion r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def ultrascale_parameter_bound (s : RationalUltrascale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → derivation_finset_prod M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleExponentData T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : IndependentSum W T.n)
      (σ : ℝ) (X : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ Pri_101.BlockNormalForm ζ (σ ^ 2) ∧
      PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        lattice_pair_length_condition T field_tower_polynomial_criterion (fun x x' => Con_101.rel (G.residue_weighted_subobject s ζ X σ y' x) (G.residue_weighted_subobject s ζ X σ y' x'))
          (fun v l => derivation_finset_prod (y v l) / J) 0 (1 / m)
def prime_scale_condition (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → derivation_finset_prod M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, AdmissibleExponentData T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        LocalLogBounds p T.dep N e T.k y' len ∧ lattice_pair_length_condition T field_tower_polynomial_criterion len (fun v l => derivation_finset_prod (y v l) / J) (2 * e) (1 / T.k)
def residue_error_condition (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).box_parametrization_principle (threshold_constraint (2 * e))
end FiniteGenerationPrinciple

def uniform_residue_bound (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ) (s : RationalUltrascale) (m : ℕ) (J : ℝ),
  PrimeListAlgorithms.CubicSplittingHeightData T s m → (∀ r ∈ T.rules, 0 ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k) → L T.n m ≤ J → ultrascale_parameter_bound T field_tower_polynomial_criterion s m (L T.n m) J
def iteration_bound_condition (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ) (c E : ℕ), T.AdmissibleHeightParameters →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → residue_error_condition T field_tower_polynomial_criterion (1 / E) →
  prime_scale_condition T field_tower_polynomial_criterion (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def prime_residue_condition_107 : Prop := triple_place_condition.logarithmic_sum_condition → uniform_residue_bound triple_place_condition.logarithmic_partition_size
def finite_log_bound_2 : Prop := prime_power_bound_condition prime_power_bound_1 → ∀ L, uniform_residue_bound L → iteration_bound_condition (prime_power_level_bound L)
def logarithmic_sum_bound : Prop :=
  MultivariatePolynomialCoefficients.bounded_period_expansion MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound → ∀ F, iteration_bound_condition F → weighted_order_bound.uniform_cardinality_bound finite_atlas_condition (prime_level_bound_of_quaternary_bound F)
def weighted_order_height_error_bound : Prop := weighted_order_bound.finite_log_bound → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (weighted_order_bound.depth j + 1) ^ 2 ≤ m → L (weighted_order_bound.depth j + 1) m ≤ m ^ K) →
  weighted_order_bound.height_error_term (prime_residue_bound_of_binary_bound L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (weighted_order_bound.depth j + 1) ^ 2 * K)

end w_arith.PrimeSumEstimates
