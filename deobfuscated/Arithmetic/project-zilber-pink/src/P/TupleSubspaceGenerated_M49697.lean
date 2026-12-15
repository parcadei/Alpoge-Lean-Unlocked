module

public import P.FiberInvariantAtInfinity_M33027
public import P.DropUnimodularTupleSubspace_M86766

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem} {k : ℕ}

theorem binary_monomial_row_at_infinity (e : ℕ) : cast_int_matrix ℚ (weighted_atlas_transform.exists_geometric_bound_of_generators ℤ e 0) = weighted_atlas_transform.binary_monomial_row ((0 : ℚ), (1 : ℚ)) e := by
  ext u j
  by_cases h : (j : ℕ) = 0
  · simp [weighted_atlas_transform.exists_geometric_bound_of_generators, weighted_atlas_transform.binary_monomial_row, h]
  · simp [weighted_atlas_transform.exists_geometric_bound_of_generators, weighted_atlas_transform.binary_monomial_row, h, zero_pow h]

theorem tuple_subspace_generated (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.GeneratedSublattice (unimodular_tuple_subspace E s n e) :=
  DenseRationalPlaceSystem.generated_sublattice_finset_inf fun v => DenseRationalPlaceSystem.generated_sublattice_map_2 _ (DenseRationalPlaceSystem.generated_sublattice_product fun _ => (E.fin v).2 _)

theorem degree_tuple_subspace_bound (d : SubspaceDegree A) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : WeightedLatticeFiltration E s W) {N : ℕ} (hN : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (N * s v)) (t : ℕ) :
    d.deg (unimodular_tuple_subspace E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2 ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          d.deg ((E.exi_113 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        d.deg (unimodular_tuple_subspace E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := degree_le_sum_coordinate_degrees d (q := sg) (r := 3 * sg + 1) (by omega)
    (tuple_subspace_generated E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := drop_unimodular_tuple_subspace E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have exists_weighted_homogeneous_monic_relation : d.deg (drop_coordinates sg (unimodular_tuple_subspace E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg (unimodular_tuple_subspace E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, d.deg (submodule_value_eq_limit i (unimodular_tuple_subspace E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg ((E.exi_113 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := drop_unimodular_tuple_subspace E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have exi_115 := unimodular_tuple_degree_bound E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [submodule_value_eq_limit, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, hte, binary_monomial_row_at_infinity, exi_115]
    congr 2
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [exists_weighted_homogeneous_monic_relation, Finset.sum_congr rfl hgr] at key
  push_cast at key ⊢
  linarith

end com_125
