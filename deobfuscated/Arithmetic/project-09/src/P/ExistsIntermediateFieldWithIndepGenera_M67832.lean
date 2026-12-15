module

public import P.Core_M98024

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
section weighted_atlas_transform
variable {K : Type} [Field K] (M : Fin_101.{0} K)
abbrev PeriodPairCorrespondence := M.Sub Unit
abbrev BoundedLieFiltration := Mri_100 (PeriodPairCorrespondence M)
variable {M}
theorem projective_minor_eq (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    projective_point_matrix (N.equivFin.symm v).1 0 0 * projective_point_matrix (N.equivFin.symm w).1 0 1 ≠
      projective_point_matrix (N.equivFin.symm v).1 0 1 * projective_point_matrix (N.equivFin.symm w).1 0 0 := by
  have key : ∀ a b : OnePoint K, a ≠ b → projective_point_matrix a 0 0 * projective_point_matrix b 0 1 ≠ projective_point_matrix a 0 1 * projective_point_matrix b 0 0 := by
    intro a b h
    cases a <;> cases b <;> simp_all [projective_point_matrix, eq_comm]
  exact fun v w hvw => key _ _ fun h => hvw (N.equivFin.symm.injective (Subtype.ext h))
def projective_filtration_data (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (R : ℕ) : Data_1 M N.card where
  g v := projective_point_matrix (N.equivFin.symm v).1
  det v := by rw [det_projective_point_matrix]; exact one_ne_zero
  exists_uniform_weight_relation := projective_minor_eq N
  z v := filtration_eq_self_of_bounded R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := bounded_integral_filtration_of_element R _
variable [Infinite K]
def filtered_interpolant (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (R : ℕ) (s : OnePoint K) : BoundedLieFiltration M :=
  (projective_filtration_data N z R).exi_107.exi_113 (field_range_le_of_ratios_generate s)
open Classical in
def backward_orbit_data (Λ : ThresholdIndexedPath K) (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (f : ℕ) : Data_1 M (N.image (Λ.coordinate_derivative_of_simple_root f)).card :=
  projective_filtration_data (N.image (Λ.coordinate_derivative_of_simple_root f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def backward_orbit_weight (Λ : ThresholdIndexedPath K) (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (s : OnePoint K) (f : ℕ) : BoundedLieFiltration M :=
  (Λ.Q f)⁻¹ • (backward_orbit_data Λ N z f).exi_107.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev coordinate_derivative_of_simple_root (e : ℕ) : OnePoint K → OnePoint K := (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).coordinate_derivative_of_simple_root e
def finite_point_modification (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (s : OnePoint K) : BoundedLieFiltration M :=
  haveI : Nonempty (BoundedLieFiltration M) := ⟨0⟩
  limUnder atTop (backward_orbit_weight (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem one_point_algebra_map_injective [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) :=
  Option.map_injective (algebraMap (ZMod p) K).injective
def exists_intermediate_field_with_indep_generators [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), one_point_algebra_map_injective p⟩

end weighted_atlas_transform
end Ari_102.PrimeLocalAnalysis
