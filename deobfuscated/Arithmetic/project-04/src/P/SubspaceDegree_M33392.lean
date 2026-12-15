module

public import P.DenseRationalPlaceSystem_M32461

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

def valued_linear_size {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def left_projection_matrix (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def inr_matrix (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def reindexing_matrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def integer_matrix_height {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace DenseRationalPlaceSystem
variable (A : DenseRationalPlaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ]
def local_matrix_error (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix ℚ t))) ((A.disjoint_average_norm_dist_bounds ℓ S).map t)
def matrix_subspace_measure (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.local_matrix_error ℓ t S
def prime_local_discrepancy (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (S ⊔ S')) (A.disjoint_average_norm_dist_bounds ℓ S ⊔ A.disjoint_average_norm_dist_bounds ℓ S')).toReal
variable {A}
abbrev prime_degree_bounds_map_cast_int_matrix (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := int_102.Sub.map (cast_int_matrix ℚ t) S
abbrev local_bound_matrix_image (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := int_102.Sub.exi_108 (cast_int_matrix ℚ (inr_matrix ι κ)) S
abbrev height_bound_of_log_estimate (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := int_102.Sub.map (cast_int_matrix ℚ (left_projection_matrix ι κ)) S
abbrev exists_perm_iff_constant_on_classes (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := int_102.Sub.map (reindexing_matrix ℚ e) S
abbrev is_big_o_finset_sum (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := int_102.Sub.sum_index_submodule S S'
abbrev weighted_product_bound_2 (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := int_102.Sub.wei_100 fun _ : Fin n => S
end DenseRationalPlaceSystem

open DenseRationalPlaceSystem in
structure SubspaceDegree (A : DenseRationalPlaceSystem) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.GeneratedSublattice S → A.matrix_subspace_measure t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.GeneratedSublattice S → deg S ≤ 0
  sum_index_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.GeneratedSublattice S → A.GeneratedSublattice S' →
    deg (is_big_o_finset_sum S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.GeneratedSublattice S → deg (exists_perm_iff_constant_on_classes e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.GeneratedSublattice S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.arithmetic_bounds_of_common_scale, -Real.binEntropy (Fin_101.eta_100 U) ≤ deg U
  prime_degree_bounds_map_cast_int_matrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.GeneratedSublattice S →
    Function.Injective g.mulVec →
    deg S + A.local_component_lifting g S - Fin_101.eta_100 S * Real.log (valued_linear_size g) - integer_matrix_height g ≤ deg (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.GeneratedSublattice S →
    deg S + A.local_component_lifting (left_projection_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (height_bound_of_log_estimate S)

end Ari_102
