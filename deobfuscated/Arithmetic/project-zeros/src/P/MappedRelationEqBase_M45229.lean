module
public import P.CompactChartDensityGluing_M69642
public import P.ImageTopEqPower_M50779
public import P.ExistsNonnegativeRankDecomposition_M39231

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.CoprimeLifting

open Ari_102 Ari_102.weighted_atlas_transform

theorem mapped_relation_eq_base {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {X Y Z : A.M.Sub ι} (hXY : X ≤ Y) (h_loc_1991 : Y ≤ Z) :
    (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ Z).map t) ((A.disjoint_average_norm_dist_bounds ℓ X).map t) =
      (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ Z).map t) ((A.disjoint_average_norm_dist_bounds ℓ Y).map t) +
        (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ Y).map t) ((A.disjoint_average_norm_dist_bounds ℓ X).map t) := by
  have hb01 := (A.disjoint_average_norm_dist_bounds ℓ).monotone h_loc_1991
  have h_loc_8978 := (A.disjoint_average_norm_dist_bounds ℓ).monotone hXY
  have hsplit := RelativeSubmoduleMeasure.rel_eq_sup_add_inf (A.pl ℓ).T.toRelativeSubmoduleMeasure
    (int_102.Sub.map_monomial_1 t (h_loc_8978.trans hb01)) ((A.disjoint_average_norm_dist_bounds ℓ Y).map t)
  rw [sup_eq_left.2 (int_102.Sub.map_monomial_1 _ hb01), sup_eq_right.2 (int_102.Sub.map_monomial_1 _ h_loc_8978),
    inf_eq_right.2 (int_102.Sub.map_monomial_1 _ hb01), inf_eq_left.2 (int_102.Sub.map_monomial_1 _ h_loc_8978)] at hsplit
  exact hsplit

theorem multiset_subspace_succ {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) (r : ℕ) :
    com_125.multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1) ≤
        com_125.multiset_indexed_subspace E.toData_1 (d + 1) (m + Multiset.replicate r v) (d + 1) ∧
      ENNReal.ofReal (padicValInt ℓ (E.u v p) *
          (Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1)))) ≤
        (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ (com_125.multiset_indexed_subspace E.toData_1 (d + 1) (m + Multiset.replicate r v) (d + 1))).map
            (binary_monomial_row p (d + 1)))
          ((A.disjoint_average_norm_dist_bounds ℓ (com_125.multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))).map (binary_monomial_row p (d + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hle, hrel⟩ := ih
    have hcons : m + Multiset.replicate (r + 1) v = v ::ₘ (m + Multiset.replicate r v) := by
      rw [Multiset.replicate_succ, Multiset.add_cons]
    rw [hcons]
    have hei_103 : com_125.multiset_indexed_subspace E.toData_1 (d + 1) (m + Multiset.replicate r v) (d + 1) ≤
        com_125.multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1) :=
      com_125.multiset_indexed_subspace_le_cons E.toData_1 (by omega) v
    refine ⟨hle.trans hei_103, ?_⟩
    have exists_square_parameter_configuration := com_125.padic_multiset_weight E hp hoff ℓ d v (m + Multiset.replicate r v)
    rw [mapped_relation_eq_base ℓ (binary_monomial_row p (d + 1)) hle hei_103]
    have e1 : (padicValInt ℓ (E.u v p) : ℝ) *
        (Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
          Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))) =
        padicValInt ℓ (E.u v p) *
          (Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
            Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 (d + 1) (m + Multiset.replicate r v) (d + 1))) +
        padicValInt ℓ (E.u v p) *
          (Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))) := by ring
    rw [e1]
    exact ENNReal.ofReal_add_le.trans (add_le_add exists_square_parameter_configuration hrel)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.CoprimeLifting
