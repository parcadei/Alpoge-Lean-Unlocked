module

public import P.FlatConditionTranspose_M42797
public import P.TendstoCenteredValueLog_M53265
import P.WeightedScaleMul_M15542
import P.ExistsAdditiveLpIsometry_M03889
import P.PrimeDegreeBoundsMapCastIntMatrix_M76101

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamily

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ)
  (j : ℕ) (L : ℝ)

def finite_variable_system : FiniteVariableFamily where
  V := real_matrix_index E
  X _ := matrix_family_index ρ κ I j
  T := tendsto_centered_value_log s I E j
  y := planar_configuration E j L
  wt := theta_error_entry s I E j
  wei_121 := -(L * CompatibleLieEmbedding I j)

def finite_variable_family_of_finsets (E : κ → Finset ℝ) : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests L (fun _ : ρ => Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I j)) (fun i => (configuration_transfer I j (s.x i) (E i)).up (s.β i))
    (s.v.map (↑))

private theorem theta_pair_index_weights : derivation_family_bound (finite_variable_system s I E j L) (fun p : ρ × κ × CMFieldProperties_1 I j =>
    theta_pair_index_map s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := by
  intro z
  simp only [finite_variable_system, tendsto_centered_value_log, Fintype.sum_prod_type, ite_eq_indicator_mul]

private theorem theta_pair_statistic_eq (r i ω) : (finite_variable_system s I E j L).norm_sum_le_homogeneous_card (theta_pair_index_map s I E j r i ω) =
    s.β i - configuration_statistic (s.x i) I j - L * CompatibleLieEmbedding I j := by
  refine congrArg (· + -(L * CompatibleLieEmbedding I j)) (Fintype.sum_eq_single (Sum.inl false : real_matrix_index E) ?_)
  rintro ((_ | _) | _) wed_100 <;> first | exact absurd rfl wed_100 | rfl

private def variable_family_section (p : ρ × κ × CMFieldProperties_1 I j) : ∀ v, (finite_variable_family_of_finsets s I j L fun _ => E).X v :=
  Sum.rec (Moc_101.exists_map_of_aeval_eq_zero_iff (fun _ : ρ => Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I j)) p.1 fun _ => p.2.2)
    (Moc_101.exists_map_of_aeval_eq_zero_iff (fun i => (configuration_transfer I j (s.x i) E).up (s.β i)) p.2.1
      (Option.rec p.2.2 fun e => p.2.2.scaled_pair_sum (s.x p.2.1 e)))

variable {s I E j L} in
private theorem pair_assignment_left (r i ω) :
    variable_family_section s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω := by
  exact Moc_101.initial_term_some (a := fun _ : ρ => Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem pair_assignment_right (r i ω) :
    variable_family_section s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω := by
  exact Moc_101.initial_term_some (a := fun i => (configuration_transfer I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem scaled_pair_coordinate_apply (r i ω) (e : E) :
    variable_family_section s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.scaled_pair_sum (s.x i e)) := by
  exact Moc_101.initial_term_some (a := fun i => (configuration_transfer I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem pair_assignment_right_ne (r ω) {i c} (h : c ≠ i) (l) :
    variable_family_section s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none := by
  exact Moc_101.tagged_coordinates_ne_zero (a := fun i => (configuration_transfer I j (s.x i) E).up (s.β i)) _ h l

private theorem point_mass_apply {A : Type} {e : Moc_101 A} {ψ} (h : PeriodMatrix.WeightlessPointMass e ψ) (ω x) :
    e.T ω x = exists_bounded_eliminant_of_invariant_family (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · subst hx
    rw [h.one, indicator_of_true rfl]
  · rw [h.zero ω x hx, indicator_of_not hx]

private theorem pair_assignment_weights :
    derivation_family_bound (finite_variable_family_of_finsets s I j L fun _ => E) (variable_family_section s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) := by
  exact matrix_transfer_of_point_masses (A := CMFieldProperties_1 I j) L (fun _ => point_mass_apply (PeriodMatrix.WeightlessPointMass.finite_family_of_curried_bounds _))
    (fun i => point_mass_apply ((PeriodMatrix.configuration_weightless_point_mass I j (s.x i) E).up (s.β i))) _

private theorem pair_assignment_statistic_eq (p) : (finite_variable_family_of_finsets s I j L fun _ => E).norm_sum_le_homogeneous_card (variable_family_section s I E j L p) =
    s.β p.2.1 - configuration_statistic (s.x p.2.1) I j - L * CompatibleLieEmbedding I j := by
  refine (combined_weight_eq_sub_log ..).trans ?_
  change _ - L * CompatibleLieEmbedding I j = _
  congr 1
  refine (congrArg₂ (· + ·) (Moc_101.norm_initial_eq _) (Moc_101.norm_initial_eq _)).trans ?_
  simp [Moc_101.norm_sum_le_homogeneous_card, Moc_101.finite_family_of_curried_bounds, Moc_101.up, configuration_transfer, sub_eq_neg_add]

private theorem finite_configuration_relation : (finite_variable_family_of_finsets s I j L fun _ => E).labelled_configuration_relation (finite_variable_system s I E j L) := by
  refine (pair_assignment_weights s I E j L).prime_degree_bounds_map_cast_int_matrix (theta_pair_index_weights s I E j L) ?_ fun p =>
    ((pair_assignment_statistic_eq ..).trans (theta_pair_statistic_eq ..).symm).le
  rintro (l | l) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inl true) (by cases l <;> exact (zero_add _).symm))
    cases Sum.inr.inj h1
    cases CMFieldProperties_1.scaled_pair_sum_bot h2
    rfl
  have hsrc (hl : (finite_variable_family_of_finsets s I j L fun _ => E).y (.inr l) = 0) :
      variable_family_section s I E j L (r, i, ω) (.inr l) = variable_family_section s I E j L (r', i', ω') (.inr l) := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inl false) hl.symm)
    cases Sum.inl.inj h1
    cases CMFieldProperties_1.scaled_pair_sum_bot h2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact hsrc rfl
  · exact hsrc rfl
  obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inr e) rfl)
  cases Sum.inl.inj h1
  by_cases hc : c = i
  · subst hc
    rw [scaled_pair_coordinate_apply, scaled_pair_coordinate_apply, h2]
  · exact (pair_assignment_right_ne r ω hc _).trans (pair_assignment_right_ne r' ω' hc _).symm

private theorem extended_configuration_relation : (finite_variable_system s I E j L).labelled_configuration_relation ((finite_variable_family_of_finsets s I j L fun _ => E).variable_condition_extend (M := κ)
    (.inr none) id fun e : E => !₂[e * det_scaled_evaluations_eq_smul j, 0]) := by
  refine (theta_pair_index_weights s I E j L).prime_degree_bounds_map_cast_int_matrix ((pair_assignment_weights s I E j L).variable_condition_extend _ _ _) ?_ fun p =>
    ((theta_pair_statistic_eq ..).trans ((FiniteVariableFamily.extended_family_value ..).trans (pair_assignment_statistic_eq ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · cases (h (.inl (.inr none)) rfl : i = i')
    cases Option.some.inj <| (pair_assignment_right r i ω).symm.trans <|
      (h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (pair_assignment_right r' i ω')
    rfl
  · cases (h (.inl (.inl none)) (zero_add _) : r = r')
    cases Option.some.inj <| (pair_assignment_left r i ω).symm.trans <|
      (h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (pair_assignment_left r i' ω')
    rfl
  · cases (h (.inr e) rfl : i = i')
    exact Prod.ext rfl <| Option.some.inj <| (scaled_pair_coordinate_apply r i ω e).symm.trans <|
      (h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (scaled_pair_coordinate_apply r' i ω' e)

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem expansion_le_finite_expansion (hE : ∀ i, configuration_level_condition (s.x i) E) :
    (finite_variable_family_of_finsets s I j L fun i => exists_uniform_witnesses (s.x i)).ex F L ≤ (finite_variable_system s I E j L).ex F L := by
  have hp : (finite_variable_family_of_finsets s I j L fun i => exists_uniform_witnesses (s.x i)).labelled_configuration_relation (finite_variable_family_of_finsets s I j L fun _ => E) :=
    matrix_configuration_congr (fun _ => Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _) (fun i => (configuration_transfer_labelled (witnesses_subset_level (hE i))).up le_rfl) _
  exact (hp.trans (finite_configuration_relation s I E j L)).ex_le_exp_mul F hL

theorem expansion_exponential_bound (hx : ∀ i, (s.x i).EventualResidueModel) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R)
    (hR : ∀ e ∈ E, e * det_scaled_evaluations_eq_smul j ≤ R) :
    (finite_variable_system s I E j L).ex F L ≤ (finite_variable_family_of_finsets s I j L fun i => exists_uniform_witnesses (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e h_loc_21394 h_arg_8606 using fun i => exists_compatible_configuration_transfer (I := I) (hx i) (configuration_level_of_eventual (hx i)) hE hR
  have h₁ := FiniteVariableFamily.extension_exponential_bound F (M := κ) (finite_variable_family_of_finsets s I j L fun _ => E) (.inr none) id
    (fun e : E => !₂[e * det_scaled_evaluations_eq_smul j, 0]) h0 (fun e => (dist_zero_right _).trans_le <| by
      rw [PeriodMatrix.norm_pair_zero, abs_of_pos (mul_pos (hE e e.2) (PeriodMatrix.coordinate_weight_pos_1 j))]
      exact hR e e.2) hL
  have h₂ := homogeneous_test_ex_mono F (s := L) hL h0
    (fun _ : ρ => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix (Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I j))).local_transfer_comparison_1 R)
    (fun i => (h_loc_21394 i).up (s.β i)) (s.v.map (↑))
  have h₃ := exponent_le_of_linear_tests F (s := L) hL
    (fun _ : ρ => (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix (Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I j))).valuation_compatible_of_labelled)
    (fun i => (h_arg_8606 i).up (s.β i)) (s.v.map (↑))
  calc _ ≤ _ := (extended_configuration_relation s I E j L).ex_le_exp_mul F hL
    _ ≤ _ := h₁
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem configuration_transfer_estimate (hF : F.finsupp_integer_weight_compatibility) (hx : ∀ i, (s.x i).EventualResidueModel) :
    (finite_variable_family_of_finsets s I j L fun i => exists_uniform_witnesses (s.x i)).ex F L =
      (homogeneous_zero_of_linear_tests 1 (fun _ : ρ => (configuration_valuation_transfer I j configuration_space.exists_bounded_local_ideal_expansion).up (-0))
        (fun i => (configuration_valuation_transfer I j (configuration_condition_transform (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  have hu (e : Moc_101 (CMFieldProperties_1 I j)) : e.up (-0) = e := by simp [Moc_101.up]
  rw [hu, finite_variable_family_of_finsets, ← ex_homogeneous_scale F hF ht, one_div_mul_cancel hL.ne']
  simp only [MatrixRepresentation.weighted_scale_up]
  refine FiniteVariableFamily.expectation_eq_of_mutual_relation F 1 (matrix_configuration_congr (fun _ => ?_) (fun i => ?_) _)
    (matrix_configuration_congr (fun _ => ?_) (fun i => ?_) _)
  · exact (Moc_101.integral_polynomial_data_scale _).1.trans configuration_integral_poly_data.2
  · exact (valuation_transfer_scale_equiv (hx i) ht.le).2.up le_rfl
  · exact configuration_integral_poly_data.1.trans (Moc_101.integral_polynomial_data_scale _).2
  · exact (valuation_transfer_scale_equiv (hx i) ht.le).1.up le_rfl

end Ari_102.FiniteConfigurations.FiniteMatrixFamily
