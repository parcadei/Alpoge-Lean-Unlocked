module
public import P.Value_M67789

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

def ValuationUnitChart.exists_admissible_scale_index (g : ℕ) (hg : 2 ≤ g) : ValuationUnitChart g := ⟨4, by simp only [Finset.mem_Icc]; omega⟩

abbrev WeightedBasisData.weighted_basis_entry (s : WeightedBasisData) (c : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) : dimension_indexed_polynomial_indices s.σ.g :=
  .inl ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, c⟩

structure PivotLineSystem (s : WeightedBasisData) (φ : Type) extends WeightedLineSystem s φ where
  pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)
  line : φ → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → s.polynomial_family_index_1
  shifted_point_mem_ball : ∀ f l, line f l ∈ lines f
  exists_polynomial_gl_curve_of_nilpotent : φ → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ
  exists_smooth_cutoff_ball : φ → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ
  map_compatibility_1 : ∀ f l c i, (exists_smooth_cutoff_ball f l c i : ℕ) = exists_polynomial_gl_curve_of_nilpotent f l i + if i = s.weighted_basis_entry c then 1 else 0
  index : φ → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → ℕ

structure WeightedThetaTable (s : WeightedBasisData) (φ : Type) (R : Type) [CommRing R] where
  base : BranchCoordinateData s R
  classes : WeightedCoefficientTable s φ R
  θ : φ → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → R
  M : φ → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → R

namespace WeightedThetaTable

variable {s : WeightedBasisData} {φ R S : Type} [CommRing R] [CommRing S] (t : WeightedThetaTable s φ R)

def map_abelian_variety_points (f : R →+* S) : WeightedThetaTable s φ S where
  base := t.base.map_abelian_variety_points f
  classes := t.classes.map_abelian_variety_points f
  θ c i := f (t.θ c i)
  M c i := f (t.M c i)

structure IsNormalizedClassScaling (c : PivotLineSystem s φ) : Prop where
  base : t.base.IsNormalizedClassScaling
  classes : t.classes.IsNormalizedClassScaling c.toWeightedLineSystem t.base
  scale_inr_true : ∀ f, t.classes.scale f (.inr true) = 1
  theta_mul_scale : ∀ f a, t.θ f a * t.classes.scale f (s.weighted_basis_entry a) = t.base.computable_inv ^ (8 * c.ε f)
  middle_index_condition : ∀ f (i : chart_finite_index s.σ.g), 6 ≤ i.1.1 → i.1.1 ≤ 9 →
    t.classes.scale f (.inl i) = t.base.computable_inv ^ (c.A * c.ε f)
  dual : ∀ f a, ∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.exists_smooth_cutoff_ball f l a)).coeff (c.index f l) =
    if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.weighted_basis_entry a) else 0

def relation_generator_set (c : PivotLineSystem s φ) (f : φ) : Set R :=
  t.classes.relation_generator_set c.toWeightedLineSystem t.base f ∪ Set.range (t.θ f) ∪ Set.range (t.M f)

def encard_ge_of_short_vector (c : PivotLineSystem s φ) (f : φ) : R := t.base.size_le_2 * t.base.computable_inv ^ c.ε f

end WeightedThetaTable

end w_arith.scalar_extension_condition_1
