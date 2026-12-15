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
  have h₁ : S.point_pair_value (S.is_algebraic_of_mem_adjoin_1 T) z ≤ S.D (S.is_algebraic_of_mem_adjoin_1 T) := hz _
  have h₂ := h.lift_weight_le_neg_coefficient_bound
  rw [subspace_weight]
  linarith

theorem ultrafilter_bounded.period_derivation_sup (hz : S.valuation_estimate_of_local_coordinates.Top (P₀ R) z) (h : S.ultrafilter_bounded z T) (h' : S.ultrafilter_bounded z T') :
    S.ultrafilter_bounded z (T ⊔ T') ∧ S.ultrafilter_bounded z (T ⊓ T') ∧ S.exists_padic_embedding T T' = 0 := by
  have h₁ := h.1.subspace_weight_supermodular h'.1 z
  have h₂ := (h.1.ana_100 h'.1).subspace_weight_nonpos hz
  have h₃ := (h.1.log_quadratic_bound h'.1).subspace_weight_nonpos hz
  have h₄ := h.1.term_pairing_nonneg h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.ana_100 h'.1, by linarith⟩, ⟨h.1.log_quadratic_bound h'.1, by linarith⟩, by linarith⟩

theorem ultrafilter_bounded_congr (e : S.valuation_estimate_of_local_coordinates.ν (P₀ R) w = S.valuation_estimate_of_local_coordinates.ν (P₀ R) w') : S.ultrafilter_bounded w T ↔ S.ultrafilter_bounded w' T := by
  unfold ultrafilter_bounded subspace_weight point_pair_value
  rw [e]

theorem comparison_of_equal_translates (hw : S.valuation_estimate_of_local_coordinates.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricConeWithPairing.matrix_family_bilinear_form w Θ)
    (r : S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) w Θ) (r' : S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.ultrafilter_bounded w' T)
    (h' : S.ultrafilter_bounded w T') {c₀ c₁ : ℝ} (lo : S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff Θ).step c₀)
    (hi' : (S.exists_multiple_of_eigenvalue_mem T ⊔ S.exists_multiple_of_eigenvalue_mem T') ⊓ (S.exists_map_of_aeval_eq_zero_iff Θ).step c₁ ≤ S.exists_multiple_of_eigenvalue_mem T') :
    S.exists_padic_embedding T T' ≤ (c₁ - c₀) * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') := by
  have up : ∀ {V : S.IteratedIdealBounds}, S.IsTerm V → S.subspace_weight (w ⊞ Θ) V ≤ MetricCone.matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.exists_multiple_of_eigenvalue_mem V)) (S.exists_map_of_aeval_eq_zero_iff Θ) := fun {V} hV => by
    have h₁ : S.point_pair_value (S.is_algebraic_of_mem_adjoin_1 V) (w ⊞ Θ) ≤ S.D (S.is_algebraic_of_mem_adjoin_1 V) + MetricConeWithPairing.matrix_family_bilinear_form (S.is_algebraic_of_mem_adjoin_1 V) Θ :=
      hw.compare_local_measure_profiles inf_affine_relations_depth_one.1 inf_affine_relations_depth_one.2 hD hi (S.is_algebraic_of_mem_adjoin_1 V)
    have h₂ := hV.lift_weight_le_neg_coefficient_bound
    rw [subspace_weight, ← hV.initial_term_residual_independence]
    linarith
  have low : ∀ {v : S.X} {V : S.IteratedIdealBounds}, S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) v Θ → S.ultrafilter_bounded v V →
      MetricCone.matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.exists_multiple_of_eigenvalue_mem V)) (S.exists_map_of_aeval_eq_zero_iff Θ) ≤ S.subspace_weight (v ⊞ Θ) V := fun {v V} hr hV => by
    have h₁ : S.point_pair_value (S.is_algebraic_of_mem_adjoin_1 V) v + MetricConeWithPairing.matrix_family_bilinear_form (S.is_algebraic_of_mem_adjoin_1 V) Θ ≤ S.point_pair_value (S.is_algebraic_of_mem_adjoin_1 V) (v ⊞ Θ) := hr _
    have h₂ := hV.2
    rw [subspace_weight] at h₂ ⊢
    rw [← hV.1.initial_term_residual_independence]
    linarith
  have h₁ := h.1.subspace_weight_supermodular h'.1 (w ⊞ Θ)
  have h₂ := up (h.1.ana_100 h'.1)
  have h₃ := up (h.1.log_quadratic_bound h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := Mri_100.bilinear_difference_le_value_gap le_sup_right hi'
  have h₇ := Mri_100.bilinear_difference_lower_bound (inf_le_left (b := S.exists_multiple_of_eigenvalue_mem T')) lo
  rw [e] at h₄
  rw [submodule_transfer_sup] at h₂
  rw [class_inf] at h₃
  rw [← rel_eq_val_sup_sub] at h₆
  rw [← rel] at h₇
  linarith

theorem pairwise_independent_family_bound (hw : S.valuation_estimate_of_local_coordinates.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricConeWithPairing.matrix_family_bilinear_form w Θ)
    (r : S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) w Θ) (r' : S.valuation_estimate_of_local_coordinates.InvariantOrthogonalityConditions (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.ultrafilter_bounded w' T)
    (h' : S.ultrafilter_bounded w T') {c₀ c₁ : ℝ} (lo : S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff Θ).step c₀)
    (hi' : (S.exists_multiple_of_eigenvalue_mem T ⊔ S.exists_multiple_of_eigenvalue_mem T') ⊓ (S.exists_map_of_aeval_eq_zero_iff Θ).step c₁ ≤ S.exists_multiple_of_eigenvalue_mem T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (PadicComplexValuation.fin (u f)).AffineRelationSystem R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f'))) :
    (∑ f, (PadicComplexValuation.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') ≤ ∑ f, S.sum_nat_abs_coeff_le (u f) (g f) T T' := by
  have h₁ := comparison_of_equal_translates hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.coprime_places_sum_bound h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
