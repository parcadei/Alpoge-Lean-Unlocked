module

public import P.ModelPairSubobject_M62985

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

def integer_coefficient_matrix_1 (c : ℤ) (b e : ℕ) : Matrix (Fin b) (Fin e) ℤ :=
  Matrix.of fun j n => ((n : ℕ).choose (j : ℕ) : ℤ) * c ^ ((n : ℕ) - j)

def low (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if p.2 < m then 1 else 0

def block_projection_matrix (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix ι (ι × Fin k) ℤ :=
  complexity_select_option ℤ fun j : ι => (j, m)

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def indexed_integer_polynomial (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ b

def local_integer_polynomial (b i : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ (if w < m then i - b else i)

def indexed_auxiliary_polynomial_1 (i : ℕ) (v : Fin k) : ℤ[X] := ((F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i

def local_polynomial_subspace (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b : ℕ) (v : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b)

def local_model_submodule_2 (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  int_102.Sub.wei_100 fun v => (local_polynomial_subspace F ℓ 𝔟 b v).map (rectangular_polynomial_matrix (indexed_auxiliary_polynomial_1 F i v) b b)

def local_model_submodule (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b e : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  (A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e)).map (F.block_integer_matrix b e)

def local_model_submodule_1 (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b e : ℕ) (m : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  (A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e)).map (integer_coefficient_matrix_1 (F.node m) b e)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors
