import P.AdmissiblePairOfWeightNonpos_M74285
import P.FiniteCoordinateStabilizerFinite_M94947

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

namespace orbit_distance_bound_transfer

variable {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n : ℕ} {lam η : ℝ}

theorem closed_convex_relation_ball (S : EquivariantResidueModel OrbitChartFamily n lam η) (r : OrbitChartFamily.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.exi_102 y) ≤ e) : NonemptyClosedConvexSet {v : S.W.M.F | dist r (S.exi_102 v) ≤ e} := by
  have iso : Isometry S.exi_102 := Fin_101.isometry_cone_map S.φ S.eta_100
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [map_geodesic iso a b ht]
  have cn := dist_sq_geodesic_le (S.exi_102 a) (S.exi_102 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (exists_iterate_stable_prime_subset (S.exi_102 a) (S.exi_102 b) t) ^ 2 ≤ e ^ 2 := by
    have uniform_bound_self_adjoint_integral_matrix := pow_le_pow_left₀ dist_nonneg ha 2
    have exists_subst_hom_preserving_constant := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.exi_102 a) (S.exi_102 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end orbit_distance_bound_transfer

theorem modular_reduction : orbit_distance_bound_transfer := by
  intro p _ _ OrbitChartFamily n lam η e Γ Δ S Z T y r int_109 hT hy h
  obtain ⟨I, hI⟩ := int_109
  obtain ⟨J, blo_104⟩ := hT
  have one : dist r (S.exi_102 y) ≤ e := by simpa using h 1 rfl
  exact FiniteWeights_9.residue_invariance_of_reindex (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.supported_on_of_depends_on blo_104).mono Finset.subset_union_right)
    (orbit_distance_bound_transfer.closed_convex_relation_ball S r one) fun g _ hg _ _ => h g hg

end w_arith.E.PrimePowerResidues
