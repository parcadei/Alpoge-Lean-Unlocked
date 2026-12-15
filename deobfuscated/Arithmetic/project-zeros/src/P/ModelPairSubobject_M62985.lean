module

public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M47837

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

section projective_valuation_matrix_condition

variable {K : Type} [Field K] {M : Fin_101.{0} K}

def pair_prime_index_set (local_pair_relation b : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * local_pair_relation / b)).image (· * b)

def paired_model_subobject (g : Matrix (Fin 2) (Fin 2) K) (local_pair_relation b : ℕ) (B : ℕ → SaturatedSiegelFamilyData M) : M.Sub (Fin (2 * local_pair_relation)) :=
  ⨆ i ∈ pair_prime_index_set local_pair_relation b, ((B i).exists_glued_residue_data g i).map (rectangular_polynomial_matrix ((Polynomial.X : K[X]) ^ (2 * local_pair_relation - i)) i (2 * local_pair_relation))

def model_sequence_weight_1 (g : Matrix (Fin 2) (Fin 2) K) (local_pair_relation b : ℕ) (B : ℕ → SaturatedSiegelFamilyData M) (z : M.F) : ℝ :=
  Fin_101.eta_100 (paired_model_subobject g local_pair_relation b B) - Fin_101.eta_100 (paired_model_subobject g local_pair_relation b B ⊓ exists_common_integral_basis z local_pair_relation)

def model_sequence_weight (local_pair_relation b : ℕ) (B : ℕ → SaturatedSiegelFamilyData M) : ℝ :=
  ∑ i ∈ pair_prime_index_set local_pair_relation b, (B i).exi_111 * (2 * (i : ℝ) * b - (b : ℝ) ^ 2)

end projective_valuation_matrix_condition

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def model_pair_subobject (b : ℕ) (B : ℕ → SaturatedSiegelFamilyData A.M) (v : Fin k) : A.M.Sub (Fin (2 * F.local_pair_relation)) := paired_model_subobject (F.E.g v) F.local_pair_relation b B

def model_pair_submodule (b : ℕ) (B : ℕ → SaturatedSiegelFamilyData A.M) : A.M.Sub (Fin (2 * F.local_pair_relation) × Fin k) := int_102.Sub.wei_100 (F.model_pair_subobject b B)

def delta (b : ℕ) (B : ℕ → SaturatedSiegelFamilyData A.M) (v : Fin k) : ℝ := model_sequence_weight_1 (F.E.g v) F.local_pair_relation b B (F.E.z v)

def prime_coordinate_weight_2 (ℓ : Nat.Primes) (v : Fin k) : ℝ := 2 * (2 * F.local_pair_relation : ℕ) * padicValInt ℓ (F.scaled_ball_mean_le_integral v)

def block_integer_matrix (b e : ℕ) : Matrix (Fin b × Fin k) (Fin e) ℤ :=
  Matrix.of fun transform_germ_unique n => ((n : ℕ).choose (transform_germ_unique.1 : ℕ) : ℤ) * F.node transform_germ_unique.2 ^ ((n : ℕ) - transform_germ_unique.1)

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
