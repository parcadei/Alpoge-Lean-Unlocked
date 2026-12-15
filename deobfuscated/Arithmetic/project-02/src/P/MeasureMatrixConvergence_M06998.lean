module

public import P.ExistsBoundedCounterexampleCondition_M14304
public import P.UniformTestBounds_M09174

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

theorem rational_approximation_neg_le_one (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : rational_approximation u (-φ) ≤ 1 := by
  unfold rational_approximation
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem DivergentUltrafilterScale.tendsto_div_scale_zero (σ : DivergentUltrafilterScale) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tendsto_div_zero_of_mul_lt_denominator.const_div_atTop c

theorem DivergentUltrafilterScale.tendsto_div_of_bounded_sub (σ : DivergentUltrafilterScale) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendsto_div_scale_zero c))
  filter_upwards [h, σ.eventually_scale_pos] with J blo_104 pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem DivergentUltrafilterScale.tendsto_log_approx_div_scale (σ : DivergentUltrafilterScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (rational_approximation (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendsto_div_of_bounded_sub (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.eventually_scale_pos.mono fun J blo_104 => log_rational_approximation_error blo_104.le ϑ)
  filter_upwards [σ.eventually_scale_pos] with J blo_104 using (mul_div_cancel_right₀ _ blo_104.ne').symm

namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale}

theorem rank_logarithmic_error_bound (d : SubspaceDegree A) {S : A.M.Sub Unit} (hS : A.GeneratedSublattice S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.rational_matrix_weight_1 (is_big_o_finset_sum S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - Fin_101.eta_100 S) * Real.log n| ≤ 3 * scaled_observable_preserves_invariant_tensors 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have compact_chart_density_gluing : ∀ {U : A.M.Sub Unit}, A.GeneratedSublattice U → d.rational_matrix_weight_1 U (n • (1 : Matrix Unit Unit ℚ)) = Fin_101.eta_100 U * Real.log n :=
    fun hU => by rw [d.rational_weight_bound hU _ h₀.ne', d.matrix_log_one hU, int_102.Sub.map_one_1, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.rational_matrix_weight_1 (is_big_o_finset_sum S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.rational_matrix_weight_1 (is_big_o_finset_sum (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    rational_matrix_weight_reindex d (Equiv.sumComm _ _) (generated_sublattice_combine generated_sublattice_top_1 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.abs_log_norm_sub_le (t := n • (1 : Matrix Unit Unit ℚ)) generated_sublattice_top_1
    (by rw [int_102.Sub.map_unit_smul unit, int_102.Sub.map_one_1]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [SubspaceDegree.finite_support_mul_log_norm, top_inf_eq, int_102.Sub.matrix_map_unit_smul unit, int_102.Sub.comap_valuation_eq_one_iff_3, compact_chart_density_gluing hS, compact_chart_density_gluing generated_sublattice_top_1,
    ← swap] at key
  have mass : Fin_101.eta_100 (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem subspace_sequence_mono {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) (h' : ∀ J, A.GeneratedSublattice (S' J))
    (le : ∀ J, S J ≤ S' J) : (fg_adjoin_and_is_transcendence_basis S h : SubspaceSequence A σ) ≤ fg_adjoin_and_is_transcendence_basis S' h' :=
  reindex_le_iff_filtered_lift.2 ⟨fun _ => complexity_select_option ℚ id, projective_condition_select_option _, .of_forall fun J x hx => by
    rw [action_select_eq_comp]
    exact ⟨le J hx, rfl⟩⟩

theorem generated_sequence_le_origin {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) : (fg_adjoin_and_is_transcendence_basis S h : SubspaceSequence A σ) ≤ o :=
  subspace_sequence_mono h _ fun _ => le_top

theorem measure_matrix_convergence (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => Fin_101.eta_100 (S J)) σ.𝒰 (𝓝 (exists_pointwise_ultrafilter_limit σ.𝒰 fun J => Fin_101.eta_100 (S J))) :=
  tendsto_ultrafilter_of_bounded_1 σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (Fin_101.subspace_measure_nonneg_1 _), ← A.mass]
    exact Fin_101.ratio_multiplier_mono le_top)

variable {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)

theorem generated_lattice_le_power {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) : R.U (fg_adjoin_and_is_transcendence_basis S h) ≤ R.C.o.pow Unit := by
  rw [Closed_1.pow_unit_1, ← R.shift_origin]
  exact R.mono (generated_sequence_le_origin h)

theorem subspace_sequence_bound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.exists_monic_annihilator_of_commute (R.U (fg_adjoin_and_is_transcendence_basis S h)) φ = φ * exists_pointwise_ultrafilter_limit σ.𝒰 fun J => Fin_101.eta_100 (S J) := by
  have lim := σ.tendsto_div_of_bounded_sub (a := (1 - exists_pointwise_ultrafilter_limit σ.𝒰 fun J => Fin_101.eta_100 (S J)) * -φ) ?_
    (.of_forall fun J => rank_logarithmic_error_bound d (h J) (rational_approximation_pos_1 (σ.u J) (-φ)) (rational_approximation_neg_le_one _ hφ))
  · have compact_chart_density_gluing := tendsto_nhds_unique (from_cols_rational_approximation_bound R φ (w := h) (r := matrix_norm_one_eq_card σ) (n := eventually_identity_height_bound σ)) lim
    have h_loc_18633 := R.C.mem_valuation_subring_of_is_integral_2 Unit
    rw [Closed_1.exists_monic_annihilator_of_commute, ← RelativeSubmoduleMeasure.rel_sup_right_1, Closed_1.chart_density_sub_bound (R.C.matrix_mem φ _ (R.mem _))
      (Closed_1.transform_mem_of_mem φ h_loc_18633) le_sup_right, Closed_1.chart_density_shift φ h_loc_18633, CommensurableSublatticeFamily.map_origin_eq_zero]
    refine (congrArg (· - _) compact_chart_density_gluing).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (measure_matrix_convergence S)).mul (σ.tendsto_log_approx_div_scale (-φ))

theorem ultrafilter_measure_formula {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) :
    R.C.exi_111 (R.U (fg_adjoin_and_is_transcendence_basis S h)) = exists_pointwise_ultrafilter_limit σ.𝒰 fun J => Fin_101.eta_100 (S J) :=
  (subspace_sequence_bound R h zero_le_one).trans (one_mul _)

theorem principal_part_basis_of_generated_sublattice {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) : R.C.PrincipalPartBasis (R.U (fg_adjoin_and_is_transcendence_basis S h)) :=
  (Closed_1.nonneg_separator_eq_mul (R.mem _) (generated_lattice_le_power R h)).2 fun φ hφ => by rw [subspace_sequence_bound R h hφ, ultrafilter_measure_formula]

theorem generated_lattice_inf_eq {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) (h' : ∀ J, A.GeneratedSublattice (S' J))
    (e : Tendsto (fun J => Con_101.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (fg_adjoin_and_is_transcendence_basis (fun J => S J ⊓ S' J) fun J => generated_sublattice_inf (h J) (h' J)) = R.U (fg_adjoin_and_is_transcendence_basis S h) := by
  refine (principal_part_basis_of_generated_sublattice R _).eq_of_le_of_coatom (principal_part_basis_of_generated_sublattice R h) (R.mono (subspace_sequence_mono _ _ fun _ => inf_le_left)) ?_
  rw [ultrafilter_measure_formula, ultrafilter_measure_formula]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((measure_matrix_convergence S).sub (measure_matrix_convergence fun J => S J ⊓ S' J)) e)).le

end SubspaceSequence
end Ari_102
