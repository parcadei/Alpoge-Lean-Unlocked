module

public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.CastIntMatrixMul_M97225

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def analytic_independence_of_injective_derivative (c : Fin k) (n : ℕ) : Fin k :=
  ⟨(n + c) % k, Nat.mod_lt _ (by have := F.two_le; omega)⟩

def residue_basis_lifts_of_injective_matrix (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.local_pair_relation))) (Fin (2 * F.local_pair_relation) × Fin k) ℚ :=
  Matrix.of fun n transform_germ_unique => (-1 : ℚ) ^ ((n : ℕ) / k) * ((2 * F.local_pair_relation - transform_germ_unique.1 + ((n : ℕ) / k) - 1).choose (((n : ℕ) / k)) : ℚ) *
    (F.u a (F.analytic_independence_of_injective_derivative c n) transform_germ_unique.2 : ℚ) ^ (-((2 * F.local_pair_relation - transform_germ_unique.1 + ((n : ℕ) / k) : ℕ) : ℤ))

def pair_reindex_matrix (a : ℕ) (c : Fin k) (n : ℕ) : Matrix (Fin (k * (2 * F.local_pair_relation))) (Fin (2 * F.local_pair_relation) × Fin k) ℚ :=
  Matrix.of fun m transform_germ_unique => if (m : ℕ) < n then F.residue_basis_lifts_of_injective_matrix a c m transform_germ_unique else 0

def local_pair_row (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation))) : Matrix Unit (Fin (2 * F.local_pair_relation) × Fin k) ℚ :=
  Matrix.of fun _ transform_germ_unique => F.residue_basis_lifts_of_injective_matrix a c n transform_germ_unique

def coordinate_pair_subspace (a : ℕ) (c : Fin k) (n : ℕ) : A.M.Sub (Fin (2 * F.local_pair_relation) × Fin k) :=
  F.S ⊓ int_102.Sub.exi_108 (F.pair_reindex_matrix a c n) ⊥

def ParameterIdentities (a : ℕ) (c : Fin k) (m : ℕ) : ℚ[X] :=
  Polynomial.C (a : ℚ) * Polynomial.X - Polynomial.C ((a : ℚ) * F.node (F.analytic_independence_of_injective_derivative c m) + 1)

def ideal_tuple_condition (a : ℕ) : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (2 * F.local_pair_relation) × Fin k) ℚ :=
  diagonal fun transform_germ_unique => (a : ℚ) ^ (-((2 * F.local_pair_relation - transform_germ_unique.1 : ℕ) : ℤ))

def polynomial_node_pair (a : ℕ) (w : Fin k) : ℚ × ℚ := (((F.field_range_le_of_ratios_generate a w).1 : ℚ), ((F.field_range_le_of_ratios_generate a w).2 : ℚ))

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
