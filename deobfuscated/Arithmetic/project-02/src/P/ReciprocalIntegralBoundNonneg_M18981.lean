import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum modular_observable_condition)

namespace weighted_subobject_bound

variable {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n)

theorem reciprocal_integral_bound_nonneg : 0 ≤ S.scaled_observable_preserves_invariant_tensors := by
  have := S.exists_bihomogeneous_coordinates.nonneg
  unfold SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors
  positivity

theorem weighted_estimate_zero_1 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.IntegralFieldRealization}
    (hP : P ∈ S.W) (Z : 𝒜 → augmented_index_sum) {w : σ → 𝒜 → A.Pol_101} (hw : projective_direction_relation P w) (p : ℝ) :
    S.weighted_realization_estimate P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : S.field_range_le_of_ratios_generate w 0 P E = 0 := by
    have h := (S.cont P hP).exists_nonsingular_derivative_matrix.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have h_loc_10644 : A.map_105 P 0 = 0 := by
    have h := A.map_to_residue_field_smul_2 P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_10644, dist_self]

end weighted_subobject_bound

open weighted_subobject_bound in
theorem local_condition_holds : weighted_subobject_bound_of_height_transfer := by
  intro h_loc_21951 h_loc_8922 _ h_le_3460 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hlo_168
  classical
  have hK := h_loc_21951 S
  have h_loc_5629 : ∀ i, 0 ≤ D i + S.scaled_observable_preserves_invariant_tensors := fun i =>
    add_nonneg ((A.degree_nonneg_of_rank_zero (hy i).1).trans (hy i).2.2) (reciprocal_integral_bound_nonneg S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.scaled_observable_preserves_invariant_tensors) ≤ S.auxiliary_matrix_minor := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => h_loc_5629 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.ProbabilityAction (s.card * R) (∑ i ∈ s, (D i + S.scaled_observable_preserves_invariant_tensors)) x ∧
      S.hol_101 (m + s.card * S.prime_density_constant) fun P => (projective_direction_relation P w ∧ ∀ i, S.weighted_realization_estimate P Z w (a i) (y i) (e i) p) ∧
        S.weighted_realization_estimate P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.trdeg_of_independent_coordinate_polynomials)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨MaskedCoefficientBounds.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, by simpa using weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion, by simp [A.degree_zero_1]⟩, ?_⟩
      refine hK.mono hlo_168 (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using weighted_estimate_zero_1 S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, has_deriv_at_linear_exp_action⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.ThetaAdditionLaw :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have h_loc_11201 : S.wit_100 x := ⟨fx, lx.mono hcard, has_deriv_at_linear_exp_action.trans (hsub s)⟩
      have bounded_field_representation_one : R ≤ S.ThetaAdditionLaw :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have h_loc_1183 : S.wit_100 (y j) := ⟨(hy j).1, (hy j).2.1.mono bounded_field_representation_one,
        (hy j).2.2.trans ((le_add_of_nonneg_right (reciprocal_integral_bound_nonneg S)).trans
          ((Finset.single_le_sum (fun i _ => h_loc_5629 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨h_arg_4972, -, trace_bound_of_entry_bounds⟩ := h_loc_8922 S x (y j) h_loc_11201 h_loc_1183
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx trace_bound_of_entry_bounds) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (h_le_3460 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.trdeg_of_independent_coordinate_polynomials (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
