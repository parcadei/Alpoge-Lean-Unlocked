module

public import P.SumLogBlockBoundsLe_M10802
public import P.CompareLocalMeasureProfiles_M60476

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}
variable {w w' Θ : S.X}

theorem IsTerm.subspace_weight_nonpos (h : S.IsTerm T) (hz : S.valuation_estimate_of_local_coordinates.Top (P₀ R) z) : S.subspace_weight z T ≤ 0 := by
  unfold subspace_weight point_pair_value; linarith [hz (S.is_algebraic_of_mem_adjoin_1 T), h.lift_weight_le_neg_coefficient_bound]

theorem ultrafilter_bounded.period_derivation_sup (hz : S.valuation_estimate_of_local_coordinates.Top (P₀ R) z) (h : S.ultrafilter_bounded z T) (h' : S.ultrafilter_bounded z T') :
    S.ultrafilter_bounded z (T ⊔ T') ∧ S.ultrafilter_bounded z (T ⊓ T') ∧ S.exists_padic_embedding T T' = 0 := by
  have hs := h.1.subspace_weight_supermodular h'.1 z
  have h₁ := (h.1.ana_100 h'.1).subspace_weight_nonpos hz
  have h₂ := (h.1.log_quadratic_bound h'.1).subspace_weight_nonpos hz
  have h₃ := h.1.term_pairing_nonneg h'.1
  rw [h.2, h'.2] at hs
  exact ⟨⟨h.1.ana_100 h'.1, by linarith⟩, ⟨h.1.log_quadratic_bound h'.1, by linarith⟩, by linarith⟩

theorem ultrafilter_bounded_congr (e : S.valuation_estimate_of_local_coordinates.ν (P₀ R) w = S.valuation_estimate_of_local_coordinates.ν (P₀ R) w') :
    S.ultrafilter_bounded w T ↔ S.ultrafilter_bounded w' T := by
  unfold ultrafilter_bounded subspace_weight point_pair_value; rw [e]

theorem comparison_of_equal_translates (hw : S.valuation_estimate_of_local_coordinates.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricConeWithPairing.matrix_family_bilinear_form w Θ)
    (r : S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) w Θ) (r' : S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.ultrafilter_bounded w' T) (h' : S.ultrafilter_bounded w T') {c₀ c₁ : ℝ} (lo : S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff Θ).step c₀)
    (hi' : (S.exists_multiple_of_eigenvalue_mem T ⊔ S.exists_multiple_of_eigenvalue_mem T') ⊓ (S.exists_map_of_aeval_eq_zero_iff Θ).step c₁ ≤ S.exists_multiple_of_eigenvalue_mem T') :
    S.exists_padic_embedding T T' ≤ (c₁ - c₀) * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') := by
  obtain ⟨h_loc_2816, h_linIndep_45⟩ := inf_affine_relations_depth_one (R := R)
  have up : ∀ {V : S.IteratedIdealBounds}, S.IsTerm V → S.subspace_weight (w ⊞ Θ) V ≤ MetricConeWithPairing.matrix_family_bilinear_form (S.is_algebraic_of_mem_adjoin_1 V) Θ := fun {V} hV => by
    unfold subspace_weight point_pair_value; linarith [EquivariantCone.Top.compare_local_measure_profiles h_loc_2816 h_linIndep_45 hw hD hi (S.is_algebraic_of_mem_adjoin_1 V), hV.lift_weight_le_neg_coefficient_bound]
  have exi_145 : ∀ {z V}, S.ultrafilter_bounded z V → S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) z Θ →
      MetricConeWithPairing.matrix_family_bilinear_form (S.is_algebraic_of_mem_adjoin_1 V) Θ ≤ S.subspace_weight (z ⊞ Θ) V := fun {z V} hV sum_mul_vec_smul => by
    have := hV.2; unfold subspace_weight point_pair_value at this ⊢; linarith [sum_mul_vec_smul (S.is_algebraic_of_mem_adjoin_1 V)]
  have h_le_7708 := exi_145 h r'
  rw [e, h.1.initial_term_residual_independence] at h_le_7708
  have h_loc_20830 := exi_145 h' r
  rw [h'.1.initial_term_residual_independence] at h_loc_20830
  have us := up (h.1.ana_100 h'.1)
  rw [(h.1.ana_100 h'.1).initial_term_residual_independence, S.submodule_transfer_sup] at us
  have small_range_measure_transfer := up (h.1.log_quadratic_bound h'.1)
  rw [(h.1.log_quadratic_bound h'.1).initial_term_residual_independence, S.class_inf] at small_range_measure_transfer
  have a₁ := Mri_100.bilinear_difference_le_value_gap (le_sup_right : S.exists_multiple_of_eigenvalue_mem T' ≤ S.exists_multiple_of_eigenvalue_mem T ⊔ S.exists_multiple_of_eigenvalue_mem T') hi'
  have a₀ : c₀ * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') ≤ _ - _ := Mri_100.bilinear_difference_lower_bound inf_le_left lo
  have := Con_101.sym_101 (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T')
  rw [show val (S.exists_multiple_of_eigenvalue_mem T ⊔ S.exists_multiple_of_eigenvalue_mem T') - val (S.exists_multiple_of_eigenvalue_mem T') = rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') by
    unfold rel; linarith] at a₁
  linarith [h.1.subspace_weight_supermodular h'.1 (w ⊞ Θ), sub_mul c₁ c₀ (rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T'))]

theorem pairwise_independent_family_bound (hw : S.valuation_estimate_of_local_coordinates.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricConeWithPairing.matrix_family_bilinear_form w Θ)
    (r : S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) w Θ) (r' : S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.ultrafilter_bounded w' T) (h' : S.ultrafilter_bounded w T') {c₀ c₁ : ℝ} (lo : S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff Θ).step c₀)
    (hi' : (S.exists_multiple_of_eigenvalue_mem T ⊔ S.exists_multiple_of_eigenvalue_mem T') ⊓ (S.exists_map_of_aeval_eq_zero_iff Θ).step c₁ ≤ S.exists_multiple_of_eigenvalue_mem T') {ι : Type} [Fintype ι]
    {u : ι → ℕ → ℕ} {g : ι → ℝ} (hu : ∀ f, (PadicComplexValuation.fin (u f)).AffineRelationSystem R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f'))) :
    (∑ f, (PadicComplexValuation.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') ≤
      ∑ f, S.sum_nat_abs_coeff_le (u f) (g f) T T' := by
  have h₂ := h.1.coprime_places_sum_bound h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith [comparison_of_equal_translates hw hD hi r r' e h h' lo hi']

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
