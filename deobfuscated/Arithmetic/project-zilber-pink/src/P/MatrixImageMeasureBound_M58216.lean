module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.PadicMultisetWeight_M72080

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102
namespace PrimeMatrices_1

theorem matrix_image_measure_bound_1 {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.PrincipalPartBasis X) (hY : T.PrincipalPartBasis Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ int_102.Sub.exi_108 t ⊥ ≤ Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q X) :
    ENNReal.ofReal (q * (T.exi_111 X - T.exi_111 Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [RelativeSubmoduleMeasure.relative_measure_map T.toRelativeSubmoduleMeasure t hYX]
  refine le_trans ?_ (RelativeSubmoduleMeasure.rel_antitone_right_1 T.toRelativeSubmoduleMeasure X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.exi_111 X) ≤ T.rel X (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q X) + ENNReal.ofReal (q * T.exi_111 Y) := by
    rw [← PolynomialMatrixMethods.principal_basis_power_measure hX hYX hq, ← T.toRelativeSubmoduleMeasure.rel_inf_right Y (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)), hY.2.2 q hq, hY.rel_transform_eq hq]
  have hrk : 0 ≤ q * T.exi_111 Y := mul_nonneg hq (by unfold Closed_1.exi_111; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel


theorem matrix_relation_transfer {A : DenseRationalPlaceSystem} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] (ℓ : Nat.Primes) (ev : Matrix κ ι ℤ) (l l' : Matrix ι ι' ℤ) (u : ℤ) (hu : u ≠ 0)
    (s : Matrix ι' ι ℤ) (hs : s * (l - u • l') = 1) {S S' : A.M.Sub ι}
    (K : A.M.Sub ι') (analytic_condition_12 : S ≤ S') (h_loc_2541 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix ev S = DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix ev S')
    (exists_det_difference_representation : DenseRationalPlaceSystem.local_bound_matrix_image ev S' = DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (l - u • l') K) (hl : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix l K ≤ S) (hl' : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix l' K ≤ S') :
    A.local_matrix_error ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (Fin_101.eta_100 S' - Fin_101.eta_100 S) ≤ A.local_matrix_error ℓ ev S := by
  have hX := A.prime_congruence_1 ℓ S'
  have hY := A.prime_congruence_1 ℓ S
  have hK0 := (A.prime_congruence_1 ℓ K).1
  have hYX : A.disjoint_average_norm_dist_bounds ℓ S ≤ A.disjoint_average_norm_dist_bounds ℓ S' := (A.disjoint_average_norm_dist_bounds ℓ).monotone analytic_condition_12
  have h_loc_1268 : A.disjoint_average_norm_dist_bounds ℓ S' ⊓ int_102.Sub.exi_108 ev ⊥ = (A.disjoint_average_norm_dist_bounds ℓ K).map (l - u • l') := by
    rw [← DenseRationalPlaceSystem.map_inf_int_matrix_ker, exists_det_difference_representation, DenseRationalPlaceSystem.map_split_matrix_image ℓ hs]
  have h1 : (A.disjoint_average_norm_dist_bounds ℓ K).map l ≤ A.disjoint_average_norm_dist_bounds ℓ S := (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone hl)
  have h2 : (A.disjoint_average_norm_dist_bounds ℓ K).map l' ≤ A.disjoint_average_norm_dist_bounds ℓ S' := (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone hl')
  have finite_group_eq : (A.disjoint_average_norm_dist_bounds ℓ K).map l' ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.matrix_mem_1 _ _ hK0.1
  have hu0 : -u ≠ 0 := neg_ne_zero.2 hu
  have com_102 : padicValInt ℓ (-u) = padicValInt ℓ u := by simp [padicValInt]
  have h2' : (A.disjoint_average_norm_dist_bounds ℓ K).map ((-u) • l') ≤ (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ S') := by
    have eval2_smul_of_is_homogeneous : (-u) • l' = ((-u) • (1 : Matrix ι ι ℤ)) * l' := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [eval2_smul_of_is_homogeneous, ← int_102.Sub.ring_map_comp_compatible, A.exists_monic_annihilator_of_commute ℓ _ finite_group_eq _ hu0, com_102]
    exact (Closed_1.transform_le_transform_iff _ finite_group_eq hX.1.1).2 h2
  have hsplit : l - u • l' = l + (-u) • l' := by rw [neg_smul, sub_eq_add_neg]
  have hK : A.disjoint_average_norm_dist_bounds ℓ S' ⊓ int_102.Sub.exi_108 ev ⊥ ≤ A.disjoint_average_norm_dist_bounds ℓ S ⊔ (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ S') := by
    rw [h_loc_1268, hsplit]
    exact (PolynomialMatrixMethods.map_add_le_sup _ _ _).trans (sup_le_sup h1 h2')
  have h_loc_3471 := matrix_image_measure_bound_1 hX.1 hY.1 hYX ev (Nat.cast_nonneg _) hK
  rw [hX.2, hY.2] at h_loc_3471
  have hB : (A.disjoint_average_norm_dist_bounds ℓ S').map ev ≤ A.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix ℚ ev)) := by
    have := A.local_subspace_map ℓ ev S'
    have e : S.map (cast_int_matrix ℚ ev) = S'.map (cast_int_matrix ℚ ev) := h_loc_2541
    rw [e]; exact this
  have hm : (A.disjoint_average_norm_dist_bounds ℓ S).map ev ≤ (A.disjoint_average_norm_dist_bounds ℓ S').map ev := int_102.Sub.map_monomial_1 ev hYX
  unfold DenseRationalPlaceSystem.local_matrix_error
  have hS : S'.map (cast_int_matrix ℚ ev) = S.map (cast_int_matrix ℚ ev) := h_loc_2541.symm
  rw [hS]
  have hch := RelativeSubmoduleMeasure.rel_eq_sup_add_inf (A.pl ℓ).T.toRelativeSubmoduleMeasure (hm.trans hB) ((A.disjoint_average_norm_dist_bounds ℓ S').map ev)
  rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
  rw [hch]
  have hq : ENNReal.ofReal ((padicValInt ℓ u : ℝ) * (Fin_101.eta_100 S' - Fin_101.eta_100 S)) =
      (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (Fin_101.eta_100 S' - Fin_101.eta_100 S) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← hq]
  exact add_le_add_right h_loc_3471 _

end PrimeMatrices_1
end com_125.Field
