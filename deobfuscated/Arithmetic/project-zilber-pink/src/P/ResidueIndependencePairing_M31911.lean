module
public import P.ExistsBoundedEliminantOfInvariantFamil_M27550
public import P.FiltrationPairingDifferenceBound_M08934
public import P.ExtensionSumIndexSubmodule_M90890
public import P.SublatticeWeightTop_M83406
public import P.ImageTopEqPower_M85652
public import P.Bounded_M58991
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.PlaceMeasure_8
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

namespace SubgroupFiniteness

theorem local_divisor_discrepancy_bound (ν : h.LocalDivisorSpaces) (p : PadicComplexValuation L) {S S' : h.W.M.Sub Unit} (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') :
    (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds S) (ν.n p).pt.1 + (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds S') (ν.n p).pt.1 -
        ((h.eval_sum_elim_eq_algebra_map_mul p).prime_local_discrepancy S S').toReal ≤
      (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds (S ⊔ S')) (ν.n p).pt.1 +
        (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds (S ⊓ S')) (ν.n p).pt.1 := by
  have hfin := GaloisDescent_2.prime_local_discrepancy_ne_top h S S' hS hS' p
  have h_loc_14297 : (h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds (S ⊓ S') = (h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds S ⊓ (h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds S' := (h.eval_sum_elim_eq_algebra_map_mul p).prime_map_inf S S'
  rw [h_loc_14297]
  exact Closed_1.relative_weight_sup_bound ((h.eval_sum_elim_eq_algebra_map_mul p).prime_congruence_1 S).1 ((h.eval_sum_elim_eq_algebra_map_mul p).prime_congruence_1 S').1 ((h.eval_sum_elim_eq_algebra_map_mul p).prime_congruence_1 (S ⊔ S')).1
    (sup_le ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds.mono le_sup_left) ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds.mono le_sup_right)) hfin (ν.n p).pt.2

theorem local_distance_le_discrepancy (p : PadicComplexValuation L) {S S' : h.W.M.Sub Unit} (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') :
    val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
      ((h.eval_sum_elim_eq_algebra_map_mul p).prime_local_discrepancy S S').toReal := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hc := (h.res p).integral_matrix_action (toPol_101 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1)) (S.sum_index_submodule S')
  rw [GaloisDescent_2.to_field_matrix_eq, GaloisDescent_2.map_sum_eq_sup, (h.res p).scalar_extension_subspace_comparison,
    GaloisDescent_2.map_coordinate_identity, GaloisDescent_2.map_sum_eq_sup, ← GaloisDescent_2.prime_local_discrepancy_comparison] at hc
  have ht := ENNReal.toReal_mono (GaloisDescent_2.prime_local_discrepancy_ne_top h S S' hS hS' p) hc
  rw [Fin_101.rel_to_real_eq_sub] at ht
  unfold Con_101.rel at ht
  rw [inf_eq_right.2 hA1] at ht
  exact ht

theorem residue_independence_pairing (p : PadicComplexValuation L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red S)) u + matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red S')) u - ((h.eval_sum_elim_eq_algebra_map_mul p).prime_local_discrepancy S S').toReal ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red (S ⊔ S'))) u + matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red (S ⊓ S'))) u := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hA2 : (h.res p).red (S ⊓ S') ≤ (h.res p).red S ⊓ (h.res p).red S' :=
    le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right)
  obtain ⟨def_101, -⟩ := filtration_pairing_difference_bound u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA1
  obtain ⟨-, ist_100⟩ := filtration_pairing_difference_bound u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA2
  have cont_diff_at_smul_fderiv_apply := Mri_100.pairing_sup_inf_relation u ((h.res p).red S) ((h.res p).red S')
  have m1 := Con_101.sym_101 ((h.res p).red S) ((h.res p).red S')
  have dot_product_singleton_words : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp only [Fin_101.val_eq_ratio_multiplier, (h.res p).eventually_exists_bounded_ratio_multiplier_1]
    exact Fin_101.weight_sup_add_weight_inf S S'
  have hγ := local_distance_le_discrepancy h p hS hS'
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at ist_100
  have e : (lo + 1) * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) =
      lo * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) +
        (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) := by ring
  linarith

end SubgroupFiniteness

theorem step_bounds_of_unit_interval (ν : h.LocalDivisorSpaces) (s : Finset (PadicComplexValuation L)) (u : ∀ p : PadicComplexValuation L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : PadicComplexValuation L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    (h_loc_21451 : ∀ p, (u p).mul_volume_ball_le_lintegral_of_circle_average = 0) {S S' : h.W.M.Sub Unit} (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') :
    exists_bounded_eliminant_of_invariant_family h ν s u S + exists_bounded_eliminant_of_invariant_family h ν s u S' - 4 ≤ exists_bounded_eliminant_of_invariant_family h ν s u (S ⊔ S') + exists_bounded_eliminant_of_invariant_family h ν s u (S ⊓ S') := by
  classical
  have hw : ∀ p : PadicComplexValuation L, 0 ≤ h.log_place_weight p := fun p => by
    show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hdisj : Disjoint ν.supp s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    exact hs p hps p hp rfl
  have exists_weighted_homogeneous_monic_relation := MaskedCoefficientBounds.discrepancy_sub_card_le_statistic h S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union hdisj] at exists_weighted_homogeneous_monic_relation
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at exists_weighted_homogeneous_monic_relation
  have h1 : ∑ p ∈ ν.supp, (h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds S) (ν.n p).pt.1 +
        h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds S') (ν.n p).pt.1) ≤
      ∑ p ∈ ν.supp, (h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds (S ⊔ S')) (ν.n p).pt.1 +
        h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds (S ⊓ S')) (ν.n p).pt.1 +
        h.log_place_weight p * ((h.eval_sum_elim_eq_algebra_map_mul p).prime_local_discrepancy S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (SubgroupFiniteness.local_divisor_discrepancy_bound h ν p hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  have h2 : ∑ p ∈ s, (h.log_place_weight p * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red S)) (u p) +
        h.log_place_weight p * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red S')) (u p)) ≤
      ∑ p ∈ s, (h.log_place_weight p * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red (S ⊔ S'))) (u p) +
        h.log_place_weight p * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red (S ⊓ S'))) (u p) +
        h.log_place_weight p * ((h.eval_sum_elim_eq_algebra_map_mul p).prime_local_discrepancy S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (SubgroupFiniteness.residue_independence_pairing h p (u p) (lo p) (hlo p) (hhi p) hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  simp only [Finset.sum_add_distrib] at h1 h2
  unfold exists_bounded_eliminant_of_invariant_family
  linarith

end com_125.Field.PlaceMeasure_8
