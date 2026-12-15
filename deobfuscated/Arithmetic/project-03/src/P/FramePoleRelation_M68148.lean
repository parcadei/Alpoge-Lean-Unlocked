module
public import P.SumEqSingleOfEqNeutral_M25259
public import P.ExistsAuxiliaryOfOrbitApproximation_M51258

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.scalar_extension_condition_1.prime_poly_ring
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

theorem WeightedBranchData.IsNormalizedClassScaling.frame_pole_relation {s : WeightedBasisData} {ψ φ A : Type} [Finite ψ] [Finite φ] [CommRing A]
    {t : WeightedBranchData s ψ φ A} {c : PivotPairData s ψ φ} (h : t.IsNormalizedClassScaling c) (hT : FramePoleHypotheses) :
    prime_coordinate_condition (t.relation_generator_set c) (t.encard_ge_of_short_vector c) := by
  classical
  have hP : ∀ f, ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : chart_finite_index s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ witt_evaluation_submodule p ((t.pair f).relation_generator_set t.base (c.first f) c.power) (k * p), ∀ (x : WittCoordinatePoint p A)
        (C : BranchCoordinateAlgebra t.base x), C.padic_matrix_coefficient i j m = r x := fun f => (h.pair f).exists_auxiliary_of_orbit_approximation c.power_pos
  choose polynomial_degree_bound_1 ultrafilter_prime_weight using hP
  obtain ⟨trace_ad_mul_ad_eq_dot_product, h_mem_1543⟩ := h.eventually_witt_coordinate_bound hT
  let _ : Fintype ψ := Fintype.ofFinite ψ
  have hg := s.σ.two_le
  refine ⟨max s.σ.eight_times_genus_sub_one (max (4 * (8 * s.σ.g - 8) + 2) (max trace_ad_mul_ad_eq_dot_product (Finset.univ.sup polynomial_degree_bound_1 + 1))), ?_⟩
  intro p _ hp x₀
  have hpd : s.σ.eight_times_genus_sub_one < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp
  have hpT : trace_ad_mul_ad_eq_dot_product < p := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  have hpP : Finset.univ.sup polynomial_degree_bound_1 + 1 < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  set K := max s.σ.eight_times_genus_sub_one (max (4 * (8 * s.σ.g - 8) + 2) (max trace_ad_mul_ad_eq_dot_product (Finset.univ.sup polynomial_degree_bound_1 + 1))) with hK
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    exists_decomposition_with_bounded_remainder (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : ValuationUnitChart s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : WittCoordinatePoint p A, BranchCoordinateAlgebra t.base x := fun x => Classical.choice (h.base.nonempty_branch_coordinate_algebra hpd x)
  obtain ⟨a, ha⟩ := (C x₀).exists_nonzero_branch_coefficient h.base c.pivot_index w (m := m) h1 h2
  refine ⟨fun x => (C x).padic_matrix_coefficient c.pivot_index ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := ultrafilter_prime_weight f p c.pivot_index ⟨w, a⟩ m h2
    refine ⟨constant_degree_atlas p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.relation_generator_set c (.inl f) := Set.mem_insert _ _
      have hmem := mul_mem_witt_evaluation_submodule (pow_mem_witt_evaluation_submodule_1 (constant_mem_witt_submodule (p := p) hU) p) hr
      refine witt_evaluation_submodule_mono subset_rfl ?_ hmem
      have hf : polynomial_degree_bound_1 f ≤ Finset.univ.sup polynomial_degree_bound_1 := Finset.le_sup (Finset.mem_univ f)
      have hk : polynomial_degree_bound_1 f + 1 ≤ K := by
        rw [hK]
        exact (Nat.add_le_add_right hf 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      calc p * 1 + polynomial_degree_bound_1 f * p = (polynomial_degree_bound_1 f + 1) * p := by ring
        _ ≤ K * p := Nat.mul_le_mul_right p hk
    · rw [show t.encard_ge_of_short_vector c (.inl f) = t.base.size_le_2 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.size_le_2 t.base.U, h.base.mul_inverse_eq_one, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := h_mem_1543 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    have hk : trace_ad_mul_ad_eq_dot_product ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨r, witt_evaluation_submodule_mono subset_rfl (Nat.mul_le_mul_right p hk) hr, hrx⟩

end w_arith.scalar_extension_condition_1
