module
public import P.Value_M32450
public import P.FramePoleHypotheses_M60797
public import P.ValuativeRankOneBounds_M87544

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

abbrev ValuationUnitChart (g : ℕ) : Type := {k : ℕ // k ∈ Finset.Icc 4 (8 * (8 * g - 8) + 2)}

abbrev two_mul_sub_one_mul_pred (g k : ℕ) : ℕ := (2 * k - 1) * (g - 1)

abbrev chart_finite_index (g : ℕ) : Type := Σ k : ValuationUnitChart g, Fin (two_mul_sub_one_mul_pred g k.1)

abbrev dimension_indexed_polynomial_indices (g : ℕ) : Type := chart_finite_index g ⊕ Bool

structure WeightedBasisData : Type 1 where
  σ : ValuativeRankOneBounds
  β : PolynomialDegreeParameters σ
  basis : chart_finite_index σ.g → σ.FilteredRationalSection
  weight_basis : ∀ i, σ.wt (basis i) = i.1.1

namespace WeightedBasisData

variable (s : WeightedBasisData)

abbrev polynomial_family_index_1 : Type := s.σ.Γ ⊕ polynomial_index_space (Fin s.β.r)

abbrev scaled_genus_degree_succ : ℕ := s.σ.eight_times_genus_sub_one * s.β.d + 1

def standard_chart : s.polynomial_family_index_1 → s.σ.Γ := Sum.elim id fun _ => s.σ.subfield_degree_condition_holds_1

def polynomial_index_degree : s.polynomial_family_index_1 → ℕ := Sum.elim (fun _ => 1) fun _ => s.β.d

def polynomial_index_weight_1 : dimension_indexed_polynomial_indices s.σ.g → ℕ := Sum.elim (fun i => i.1.1) fun _ => 0

end WeightedBasisData

structure BranchCoordinateData (s : WeightedBasisData) (R : Type) [CommRing R] where
  core : s.σ.ChartCoefficientIndex → R
  branch : s.β.RootVariable → R
  left : ∀ k : ValuationUnitChart s.σ.g, Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → degree_polynomial_data (k.1 * s.σ.eight_times_genus_sub_one ^ 2) → R
  U : R
  size_le_2 : R
  q : R
  computable_inv : R
  polynomial_list_entry : s.polynomial_family_index_1 → R[X][Y]
  denom : s.polynomial_family_index_1 → R[X]
  family_size_le : s.polynomial_family_index_1 → R[X]
  index_le : s.polynomial_family_index_1 → ℕ

namespace BranchCoordinateData

variable {s : WeightedBasisData} {R S : Type} [CommRing R] [CommRing S] (b : BranchCoordinateData s R)

def map_abelian_variety_points (f : R →+* S) : BranchCoordinateData s S where
  core l := f (b.core l)
  branch l := f (b.branch l)
  left k a c := f (b.left k a c)
  U := f b.U
  size_le_2 := f b.size_le_2
  q := f b.q
  computable_inv := f b.computable_inv
  polynomial_list_entry η := (b.polynomial_list_entry η).map (mapRingHom f)
  denom η := (b.denom η).map f
  family_size_le η := (b.family_size_le η).map f
  index_le := b.index_le

abbrev exists_local_hypersurface_presentation (c : s.σ.Γ) : R[X][Y] := ValuativeRankOneBounds.exists_local_hypersurface_presentation b.core c

abbrev auxiliary_variable_polynomial_transform (c : s.σ.Γ) (t : s.σ.FilteredRationalSection) : R[X][Y] := ValuativeRankOneBounds.auxiliary_variable_polynomial_transform b.core c t

abbrev value_1 (i : Fin s.β.r) : R := PolynomialDegreeParameters.fin_indexed_coefficient b.branch i

def tangent_minor_cross_identity (q : admissible_support_index (Fin s.β.r)) : R := (b.value_1 q.1 - b.value_1 q.2.1) * b.branch (.inverse q.2.2.1 q.2.2.2)

def restrict_to_line : s.polynomial_family_index_1 → R[X] := Sum.elim (fun _ => X) fun _ => PolynomialDegreeParameters.finite_family_polynomial b.branch

def exists_balanced_affine_rescaling : s.polynomial_family_index_1 → R := Sum.elim (fun _ => 0) fun v => b.value_1 v.1.2.1

def exists_nonneg_error_bound : s.polynomial_family_index_1 → R := Sum.elim (fun _ => 1) fun v => b.value_1 v.1.2.2 - b.value_1 v.1.2.1

def polynomial_index_coefficient : s.polynomial_family_index_1 → R := Sum.elim (fun _ => 1) fun v => b.branch (.inverse v.1.2.2 v.1.2.1)

def one_or_variable_of_coordinate (η : s.polynomial_family_index_1) : R[X] := C (b.polynomial_index_coefficient η) * (b.restrict_to_line η - C (b.exists_balanced_affine_rescaling η))

def auxiliary_bivariate_family : s.polynomial_family_index_1 → R[X][Y]
  | .inl c => derivative (b.exists_local_hypersurface_presentation c) ^ s.σ.eight_times_genus_sub_one
  | .inr v => C ((polynomial_of_indexed_coefficients b.tangent_minor_cross_identity v).comp (b.one_or_variable_of_coordinate (.inr v)))

def valuation_comparison_of_linear_forms (sc : dimension_indexed_polynomial_indices s.σ.g → R) (η : s.polynomial_family_index_1) : FiberLineRelation (dimension_indexed_polynomial_indices s.σ.g) R where
  G := b.exists_local_hypersurface_presentation (s.standard_chart η)
  π := b.restrict_to_line η
  b := b.exists_balanced_affine_rescaling η
  ρ := b.exists_nonneg_error_bound η
  element_1 := b.polynomial_index_coefficient η
  D := b.denom η
  num c := C (C (sc c)) * match c with
    | .inl i => b.auxiliary_variable_polynomial_transform (s.standard_chart η) (s.basis i) * b.polynomial_list_entry η ^ i.1.1
    | .inr true => b.auxiliary_bivariate_family η
    | .inr false => Y
  wt := s.polynomial_index_weight_1

structure IsNormalizedClassScaling : Prop where
  core : ValuativeRankOneBounds.Core b.core
  branch : PolynomialDegreeParameters.PolynomialIdentityWitness b.branch b.core
  independent : ∀ k, ValuativeRankOneBounds.independent_embedding_ranges b.core (fun a => s.basis ⟨k, a⟩) (b.left k)
  mul_inverse_eq_one : b.U * b.size_le_2 = 1
  mul_inverse : b.q * b.computable_inv = 1
  nonzero : ∀ η, polynomial_degree_relation (b.index_le η) (b.family_size_le η) (b.denom η)
  polynomial_list_entry : ∀ η, b.exists_local_hypersurface_presentation (s.standard_chart η) ∣
    b.polynomial_list_entry η * (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one * C (derivative (b.restrict_to_line η))) -
      C (C (b.exists_nonneg_error_bound η)) * b.auxiliary_bivariate_family η * C ((b.denom η).comp (b.one_or_variable_of_coordinate η))

end BranchCoordinateData

structure WeightedLineSystem (s : WeightedBasisData) (φ : Type) where
  lines : φ → Set s.polynomial_family_index_1
  ε : φ → ℕ
  epsilon_le_one_div_hundred : ∀ f, ε f ≤ 1
  A : ℕ

structure WeightedCoefficientTable (s : WeightedBasisData) (φ : Type) (R : Type) [CommRing R] where
  scale : φ → dimension_indexed_polynomial_indices s.σ.g → R
  table : φ → s.polynomial_family_index_1 → AdjoinedPolynomialFamily (dimension_indexed_polynomial_indices s.σ.g) s.scaled_genus_degree_succ R

namespace WeightedCoefficientTable

variable {s : WeightedBasisData} {φ R S : Type} [CommRing R] [CommRing S] (t : WeightedCoefficientTable s φ R)

def map_abelian_variety_points (f : R →+* S) : WeightedCoefficientTable s φ S where
  scale c i := f (t.scale c i)
  table c η := (t.table c η).map_abelian_variety_points f

def IsNormalizedClassScaling (c : WeightedLineSystem s φ) (b : BranchCoordinateData s R) : Prop :=
  ∀ f, ∀ η ∈ c.lines f, (t.table f η).MonicRelationCertificate (b.valuation_comparison_of_linear_forms (t.scale f) η) s.σ.eight_times_genus_sub_one (s.polynomial_index_degree η)

def relation_generator_set (c : WeightedLineSystem s φ) (b : BranchCoordinateData s R) (f : φ) : Set R :=
  insert (b.computable_inv ^ c.ε f) (⋃ η ∈ c.lines f, (t.table f η).exists_sum_mul_of_mem_gen)

end WeightedCoefficientTable

end w_arith.scalar_extension_condition_1
