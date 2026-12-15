module
public import P.EventualResidueModelMove_M10682
public import P.AdjointResidualLtPrimePow_M14505
public import P.MapFinsetSum_M10057
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

section coprime_plane_polynomial_conditions
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem point_modification_image {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    finite_point_modification p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = int_109 p c z 0 := by
  obtain rfl : nd = fun j => ((c j : K) : OnePoint K) := funext hnd
  unfold int_109
  rw [Int.cast_zero]

end coprime_plane_polynomial_conditions

variable {Y N' H' k : ℕ} {G : Subgroup residue_coordinate_space} [Fintype G]

theorem prime_power_scale_estimate_2 (w : FlatUltrafilterModel) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (Ê : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n)) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_le_7456 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (x : Fin k → (Bool × Fin H') × G)
    (hlo_168 : (separated_family_of_samples (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_le_7456 hk ht hθ hθ₁ x).Num_100 P) :
    (separated_family_of_samples (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_le_7456 hk ht hθ hθ₁ x).modulus_error_estimate P (w.A.res P)
        (w.homogeneous_mem_span_of_degree_gt P n ![om, om] Ê) =
      (w.core P).exi_102 (((k : ℝ) * t).toNNReal⁻¹ •
        (tuple_scalar_extension (P : ℕ) (residue_projective_point (P : ℕ) Y H' G)
          (theta_level_weight (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (prime_index_window Y N') G) (reindex_signed_tuple Y H' hk x)).exi_113
          ((0 : padic_matrix_set_transform (P : ℕ)) : OnePoint (padic_matrix_set_transform (P : ℕ)))) := by
  set D := separated_family_of_samples (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_le_7456 hk ht hθ hθ₁ x with hD
  set x' := reindex_signed_tuple Y H' hk x with hx'
  set c : Fin k → ℤ := fun j => coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x' j).1 with hc
  have h_ne_zero_105 : ∀ j, D.exists_factorial_unit_threshold_of_std j = !![1, -(c j); 0, 1] := fun j => rfl
  have ind_103 : ∀ j, D.prime_ideal_extension_step P j = (((c j : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
    intro j
    simp [SeparatedUnimodularFamily.prime_ideal_extension_step, h_ne_zero_105]
  have h_mem_1036 : ∀ j, residue_projective_point (P : ℕ) Y H' G (x' j) = (((c j : ℤ) : padic_matrix_set_transform (P : ℕ)) : OnePoint (padic_matrix_set_transform (P : ℕ))) := by
    intro j
    simp [residue_projective_point, exists_intermediate_field_with_indep_generators, hc]
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply hlo_168.1
    exact (ind_103 a).trans ((congrArg _ hab).trans (ind_103 b).symm)
  have hu : w.homogeneous_mem_span_of_degree_gt P n ![om, om] Ê = (w.core P).exi_102 (sum_filtration_increments (w.sys P h7) n om (Ê 0)) ⊞₂
      (w.core P).exi_102 (sum_filtration_increments (w.sys P h7) n om (Ê 1)) := by
    simp only [FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, PrimeIndexedMeasures.sum_eq_pair_add_sum_erase, FlatUltrafilterModel.con_100, dif_pos h7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have h_le_2273 : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have h_loc_2958 : ∀ j, (w.A.res P).F (D.configurations j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : residue_coordinate_space) • finite_coordinate_element (w.A.res P) (prime_index_window Y N')) := by
    intro j
    show (w.A.res P).F (((configuration_space.finite_family_element ⊤ (prime_index_window Y N')).eval_weighted_homogeneous_scale ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : residue_coordinate_space).1) = _
    obtain ⟨I, hI⟩ := eventual_residue_model_top (prime_index_window Y N')
    have hps : ((configuration_space.finite_family_element ⊤ (prime_index_window Y N')).eval_weighted_homogeneous_scale ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).EventualResidueModel := ⟨I, hI.eval_weighted_homogeneous_scale h_le_2273⟩
    rw [← NormalizedMeasureAction.configuration_map_equivariant _ _ hps, NormalizedMeasureAction.scale _ _ _ hθ.ne' ⟨I, hI⟩, NormalizedMeasureAction.permutation_smul,
      NormalizedMeasureAction.smul_eq_left_mul_matrix]
    rfl
  have outside_exceptional_primes : (fun j => t.toNNReal • ((w.homogeneous_mem_span_of_degree_gt P n ![om, om] Ê ⊞₂ (w.A.res P).F (D.differential_height_data_of_coordinates_2 j)) ⊞₂
      (w.A.res P).F (D.configurations j))) = fun j => (w.core P).exi_102
        (theta_level_weight (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (prime_index_window Y N') G (x' j)) := by
    funext j
    rw [h_loc_2958 j, hu]
    simp only [theta_level_weight, theta_pair_observable, Core.map_nnreal_smul, Core.map_pair_add, Core.map_smul_residue, map_finite_coordinate_element,
      Core.map_valuation_matrix_of_loc (w.core P) (loc_integer_residue_observable _ _ _)]
    rfl
  unfold SeparatedUnimodularFamily.modulus_error_estimate tuple_scalar_extension
  rw [finite_fiber_map_eq_modification, Core.map_nnreal_smul]
  congr 1
  refine (point_modification_image (P : ℕ) (D.prime_ideal_extension_step P) c ind_103 (fun j => t.toNNReal • ((w.homogeneous_mem_span_of_degree_gt P n ![om, om] Ê ⊞₂
    (w.A.res P).F (D.differential_height_data_of_coordinates_2 j)) ⊞₂ (w.A.res P).F (D.configurations j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).exi_102 (point_modification_image (P : ℕ) (fun j => residue_projective_point (P : ℕ) Y H' G (x' j)) c h_mem_1036
    fun j => theta_level_weight (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (prime_index_window Y N') G (x' j))).symm
  rw [map_interpolate_filtration_at_int (w.core P) c hinj]
  exact congrArg (fun z => int_109 (P : ℕ) c z 0) outside_exceptional_primes

end com_125
