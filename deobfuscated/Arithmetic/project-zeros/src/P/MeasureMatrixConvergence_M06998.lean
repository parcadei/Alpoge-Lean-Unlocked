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
  tendsto_const_nhds.div_atTop σ.tendsto_div_zero_of_mul_lt_denominator
theorem DivergentUltrafilterScale.tendsto_div_of_bounded_sub (σ : DivergentUltrafilterScale) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a))
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine MatrixMeasures.tendsto_div_of_comparison (fun ε hε => ?_) (fun ε hε => ?_) hg <;>
  filter_upwards [h, MatrixMeasures.eventually_le_scaled_sequence σ c hε] with J h h' <;> linarith [abs_le.1 h]
theorem DivergentUltrafilterScale.tendsto_log_approx_div_scale (σ : DivergentUltrafilterScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (rational_approximation (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) :=
  MatrixMeasures.tendsto_log_approximation_ratio σ ϑ
namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale}

theorem rank_logarithmic_error_bound (d : SubspaceDegree A) {S : A.M.Sub Unit} (hS : A.GeneratedSublattice S)
    {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.rational_matrix_weight_1 (is_big_o_finset_sum S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - Fin_101.eta_100 S) * Real.log n| ≤ 3 * scaled_observable_preserves_invariant_tensors 3 := by
  have hn := h₀.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast h₀
  have key := d.abs_log_norm_sub_le (S₀ := (⊤ : A.M.Sub Unit)) (t := 1) generated_sublattice_top_1 (int_102.Sub.map_one_1 _) hS
    (inv_pos.2 h₀) fun _ _ => by simpa using (one_le_inv₀ hnR).2 (by exact_mod_cast h₁)
  rw [SubspaceDegree.finite_support_mul_log_norm, int_102.Sub.comap_valuation_eq_one_iff_3, top_inf_eq, d.matrix_log_one hS, d.matrix_log_one generated_sublattice_top_1] at key
  have ope_100 : d.rational_matrix_weight_1 (is_big_o_finset_sum S ⊤) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.rational_matrix_weight_1 (is_big_o_finset_sum ⊤ S) (n • Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) :=
    rational_matrix_weight_reindex d (Equiv.sumComm Unit Unit) (generated_sublattice_combine generated_sublattice_top_1 hS) (fun _ => and_comm)
      (by rintro _ (_ | _) <;> simp [hn])
  have prime_degree_bounds_map_cast_int_matrix :
      (is_big_o_finset_sum (⊤ : A.M.Sub Unit) S).map (Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) = ⊤ :=
    top_le_iff.1 fun y _ => ⟨Sum.elim y 0, int_102.Sub.mem_sum_index_submodule_iff.2 ⟨trivial, S.1.zero_mem⟩, by
      funext k; cases k; simp [binary_map_apply_eq_sum, Fintype.sum_sum_type]⟩
  rw [ope_100, d.rational_weight_bound (generated_sublattice_combine generated_sublattice_top_1 hS) _ hn, prime_degree_bounds_map_cast_int_matrix, Fin_101.rank_top_eq_card, A.mass, abs_of_pos hnR]
  simp only [Fintype.card_unit, Nat.cast_one, mul_one, Nat.reduceAdd, Real.log_inv,
    Rat.cast_inv] at key ⊢
  convert key using 2
  ring
theorem subspace_sequence_mono {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) (h' : ∀ J, A.GeneratedSublattice (S' J))
    (le : ∀ J, S J ≤ S' J) : (fg_adjoin_and_is_transcendence_basis S h : SubspaceSequence A σ) ≤ fg_adjoin_and_is_transcendence_basis S' h' :=
  reindex_le_iff_filtered_lift.2 ⟨fun _ => 1, projective_condition_of_entry_bound fun J k i => by cases k; cases i; simp,
    .of_forall fun J x hx => ⟨by rw [one_matrix_action]; exact int_102.Sub.le_iff_pointwise.1 (le J) hx, by simp [one_matrix_action]⟩⟩
theorem generated_sequence_le_origin {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) : (fg_adjoin_and_is_transcendence_basis S h : SubspaceSequence A σ) ≤ o :=
  subspace_sequence_mono h (fun _ => generated_sublattice_top_1) fun _ => le_top
theorem measure_matrix_convergence (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => Fin_101.eta_100 (S J)) σ.𝒰 (𝓝 (exists_pointwise_ultrafilter_limit σ.𝒰 fun J => Fin_101.eta_100 (S J))) := by
  refine tendsto_ultrafilter_of_bounded_1 σ.𝒰 (C := 1) (.of_forall fun J => abs_le.2 ⟨?_, ?_⟩)
  · exact neg_one_lt_zero.le.trans ENNReal.toReal_nonneg
  · exact (Fin_101.subspace_measure_strict_mono.monotone le_top).trans (by rw [Fin_101.rank_top_eq_card, A.mass, mul_one]; simp)
variable {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)

theorem generated_lattice_le_power {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) :
    R.U (fg_adjoin_and_is_transcendence_basis S h) ≤ R.C.o.pow Unit := by
  rw [Closed_1.pow_unit_1]
  exact (R.mono (generated_sequence_le_origin h)).trans R.shift_origin.le
theorem subspace_sequence_bound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.exists_monic_annihilator_of_commute (R.U (fg_adjoin_and_is_transcendence_basis S h)) φ = φ * exists_pointwise_ultrafilter_limit σ.𝒰 fun J => Fin_101.eta_100 (S J) := by
  have v := tendsto_nhds_unique (from_cols_rational_approximation_bound R φ (S := S) (t := fun _ => 1) (w := h)
    (r := matrix_norm_one_eq_card σ) (n := eventually_identity_height_bound σ)) (σ.tendsto_div_of_bounded_sub
      (((tendsto_const_nhds.sub (measure_matrix_convergence S)).mul (σ.tendsto_log_approx_div_scale (-φ))).congr fun J =>
        (mul_div_assoc _ _ _).symm)
      (.of_forall fun J => rank_logarithmic_error_bound d (h J) (rational_approximation_pos_1 _ _) (rational_approximation_neg_le_one _ hφ)))
  rw [Closed_1.exists_monic_annihilator_of_commute, ← R.C.rel_sup_right_1, Closed_1.chart_density_sub_bound (R.C.matrix_mem φ _ (R.mem _))
    (Closed_1.transform_mem_of_mem φ (R.C.mem_valuation_subring_of_is_integral_2 Unit)) le_sup_right, Closed_1.chart_density_shift φ (R.C.mem_valuation_subring_of_is_integral_2 Unit),
    R.C.toCommensurableSublatticeFamily.map_origin_eq_zero Unit]
  erw [v]
  simp only [Fintype.card_unit, Nat.cast_one]
  ring
theorem ultrafilter_measure_formula {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) :
    R.C.exi_111 (R.U (fg_adjoin_and_is_transcendence_basis S h)) = exists_pointwise_ultrafilter_limit σ.𝒰 fun J => Fin_101.eta_100 (S J) :=
  (subspace_sequence_bound R h zero_le_one).trans (one_mul _)
theorem principal_part_basis_of_generated_sublattice {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) : R.C.PrincipalPartBasis (R.U (fg_adjoin_and_is_transcendence_basis S h)) :=
  (Closed_1.nonneg_separator_eq_mul (R.mem _) (generated_lattice_le_power R h)).2 fun φ hφ => by rw [subspace_sequence_bound R h hφ, ultrafilter_measure_formula R h]
theorem generated_lattice_inf_eq {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) (h' : ∀ J, A.GeneratedSublattice (S' J))
    (e : Tendsto (fun J => Con_101.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (fg_adjoin_and_is_transcendence_basis (fun J => S J ⊓ S' J) fun J => generated_sublattice_inf (h J) (h' J)) = R.U (fg_adjoin_and_is_transcendence_basis S h) := by
  refine (principal_part_basis_of_generated_sublattice R _).eq_of_le_of_coatom (principal_part_basis_of_generated_sublattice R h) (R.mono (subspace_sequence_mono _ h fun J => inf_le_left))
    (le_of_eq ?_)
  rw [ultrafilter_measure_formula R h, ultrafilter_measure_formula R]
  exact sub_eq_zero.1 (tendsto_nhds_unique ((measure_matrix_convergence S).sub (measure_matrix_convergence fun J => S J ⊓ S' J)) e)
end SubspaceSequence
end Ari_102
