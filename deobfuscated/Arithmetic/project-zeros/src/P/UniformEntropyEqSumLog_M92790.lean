module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.BilinearFormLowerBound_M15707
public import P.PrimeUltrascaleBounds_M93821

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueBoxes

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem uniform_entropy_eq_sum_log {σ : Type} [Fintype σ] [DecidableEq σ] {M : σ → ℕ} [∀ α, NeZero (M α)] {X : characteristic_locus → ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box M}
    (hX : siegel_uniformization_1 X) : H X = ∑ α, Real.log (M α) := by
  rw [hX.H]
  simp only [ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  exact Real.log_prod fun α _ => by exact_mod_cast NeZero.ne (M α)

theorem prime_ultrascale_card_bound {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Pl h_arg_11590 σ : Type} [Fintype σ] {e : endpoint_order_condition Pl h_arg_11590 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H₀ : ℝ} (hC : PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H₀) :
    (Fintype.card σ : ℝ) ≤ sc.T := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  refine hC.card_le.trans ?_
  calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem finite_ball_modulus_estimate {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] {H₀ : ℝ} (hC : PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H₀) {Z : characteristic_locus → ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box N} (int_109 : siegel_uniformization_1 Z)
    {X : characteristic_locus → ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box Q} (hX : siegel_uniformization_1 X) : H Z + H X ≤ sc.T ^ 2 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hme_102 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_loc_1709 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := fun α => by
    have lie_103 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h1 := hC.hundred_le_Q α
    have h2 : (N α : ℝ) * 1 ≤ N α * sc.T ^ c := mul_le_mul_of_nonneg_left hme_102 lie_103.le
    exact Real.log_le_log lie_103 (by linarith)
  have hQ : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.pointwise_pos α
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : ∑ α, Real.log (N α) ≤ ∑ α, Real.log (Q α) := Finset.sum_le_sum fun α _ => h_loc_1709 α
  have hc := prime_ultrascale_card_bound hC
  have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : sc.T * (sc.T / 100) * 2 ≤ sc.T ^ 2 := by nlinarith
  rw [uniform_entropy_eq_sum_log int_109, uniform_entropy_eq_sum_log hX]
  linarith

theorem invariant_pair_endpoint_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) (st : σ → ℕ → ℝ → ℝ≥0) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ) (Z : characteristic_locus → ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box N) (int_109 : siegel_uniformization_1 Z) (B : FilteredNilpotentGenerators) (h_mem_481 : B.Is Z) {o : ℝ}
    (h_arg_11365 : ∀ B' : characteristic_locus → ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box Q, siegel_uniformization_1 (exi_114 B' Z) →
      dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
        ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ o)
    (htop : ∀ B' : characteristic_locus → ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box Q, siegel_uniformization_1 B' → H Z + H B' ≤ sc.T ^ 2) :
    -(∑ α, weight_family_integral sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) - sc.T * o ≤
      matrix_family_bilinear_form ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) (B.exi_106 w.A.toNormalizedMeasureAction) := by
  have h_loc_23800 : Setoid.ker Z = B.exists_complex_lattice_realization := h_mem_481
  obtain ⟨E, I', hd, hE, h_loc_16511⟩ := finsupp_dual_coordinate_relation (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box Q) B.I
  have h_loc_5448 : siegel_uniformization_1 (prime_power_lift_condition_reindex B.g E) := hE.prime_power_lift_condition_reindex B.g
  have submodule_independence : (⟨B.g, I'⟩ : FilteredNilpotentGenerators).Is (prime_power_lift_condition_reindex B.g E) := by
    have := moved_realization h_loc_16511 B.g
    simpa [FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices] using this
  have h_loc_22625 : Setoid.ker (prime_power_lift_condition_reindex B.g E) = (⟨B.g, I'⟩ : FilteredNilpotentGenerators).exists_complex_lattice_realization := submodule_independence
  have h_loc_2587 : (FilteredNilpotentGenerators.extract_weighted_indices B.I).Is (prime_power_lift_condition_reindex B.g⁻¹ Z) := by
    have := moved_realization h_mem_481 B.g⁻¹
    rwa [move_inverse_eq_indices] at this
  have hind : Indep (prime_power_lift_condition_reindex B.g E) Z := by
    have h1 := (indep_of_disjoint_supports (depends_on_of_finite_support h_loc_16511) (depends_on_of_finite_support h_loc_2587) hd.symm).prime_power_lift_condition_reindex B.g
    rwa [reindex_inv_cancel] at h1
  have hP : siegel_uniformization_1 (exi_114 (prime_power_lift_condition_reindex B.g E) Z) := uniform_pair_iff.2 ⟨h_loc_5448, int_109, hind⟩
  have hsplit : (FilteredNilpotentGenerators.mk B.g (B.I ∪ I')).MatrixSplittingConditions B ⟨B.g, I'⟩ := PrimeIndexedMeasures.adjoint_spectral_condition_of_disjoint B.g hd
  set B' := prime_power_lift_condition_reindex B.g E with hB'
  set W := w.A.toNormalizedMeasureAction with hW
  set B₀ : FilteredNilpotentGenerators := FilteredNilpotentGenerators.mk B.g (B.I ∪ I') with hB₀
  set B₂ : FilteredNilpotentGenerators := ⟨B.g, I'⟩ with hB₂
  set F := witt_lift_matrix_condition W B' with hF
  set x := (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z with hx
  set y := (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) with hy
  have h_loc_5964 := hsplit.level_seven_fiber_relations (W := W)
  have h_loc_8551 : B.top W = witt_lift_matrix_condition W Z := by
    show W.F (configuration_space.F B.exists_complex_lattice_realization) = W.F (configuration_space.F (Setoid.ker Z))
    rw [h_loc_23800]
  have h_loc_21247 : B₂.top W = F := by
    show W.F (configuration_space.F B₂.exists_complex_lattice_realization) = W.F (configuration_space.F (Setoid.ker B'))
    rw [h_loc_22625]
  have h_loc_7944 : B.exi_106 W = F ⊞₂ B₀.exi_106 W := by rw [h_loc_5964.2.2, h_loc_21247]
  have h_loc_7251 : B₀.top W = witt_lift_matrix_condition W (exi_114 B' Z) := by rw [h_loc_5964.1, h_loc_8551, h_loc_21247, binary_sum_comm, (independent_sum_and_orthogonality hind).1]
  have h_le_6591 : isi_100 (B₀.top W) ^ 2 ≤ sc.T ^ 2 := by
    rw [h_loc_7251, local_value_sq_eq hP.1]
    have h1 := joint_entropy_le_add h_loc_5448.1 int_109.1
    have h2 := htop B' h_loc_5448
    linarith
  have h_loc_23767 : bou_100 Z x := (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).fix Z int_109
  have hxB : B.power_series_evaluation_condition x := bou_100.on h_loc_23767 (Eq.symm h_loc_23800).le
  have hx0 : B₀.power_series_evaluation_condition x := hsplit.on hxB
  have dimension_eq_1 : B₂.power_series_evaluation_condition F := by
    have := (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) B₂).1
    rwa [h_loc_21247] at this
  have hF0 : B₀.power_series_evaluation_condition F := hsplit.symm.on dimension_eq_1
  have h_loc_8599 : B₀.exi_106 W ⊞₂ B₀.top W = 0 := PrimeIndexedMeasures.boundary_add_top_eq_zero B₀
  have log_height_add_le_of_finrank_le : matrix_family_bilinear_form (B₀.exi_106 W) (x ⊞₂ F) = matrix_family_bilinear_form (B₀.exi_106 W) x + matrix_family_bilinear_form (B₀.exi_106 W) F :=
    HomogeneousEliminationData.pairing_add_of_complementary h_loc_8599 (PrimeIndexedMeasures.elimination_of_disjoint hx0).symm (PrimeIndexedMeasures.elimination_of_disjoint hF0).symm
  have h_loc_6445 : isi_100 (B₀.exi_106 W) ≤ sc.T := by
    have h1 := (norm_pairing_dist_of_sum_eq_zero h_loc_8599).1
    have h2 := matrix_norm_nonneg (B₀.exi_106 W)
    have hT : (0 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
    rw [h1] at h_le_6591
    nlinarith
  have hxF : matrix_family_bilinear_form x F = 0 := by
    rw [matrix_family_pairing_comm]
    have := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep hind (mem_polar_cone_of_local h_loc_5448.1) (bounded_parameter_set_of_loc h_loc_5448.1) (box_cone_and_is_closed_of_bounded_parameters Z).1.zero h_loc_23767
    simpa using this
  have h1 : matrix_family_bilinear_form x F + matrix_family_bilinear_form x (B₀.exi_106 W) ≤ matrix_family_bilinear_form x (B.exi_106 W) := by
    rw [h_loc_7944]
    exact pairing_box_add_of_opposite x F _
  have hd' := h_arg_11365 B' hP
  have hlip := pairing_sub_profile_bound (B₀.exi_106 W) (y ⊞₂ F) (x ⊞₂ F)
  have hnd : isi_100 (B₀.exi_106 W) * dist (y ⊞₂ F) (x ⊞₂ F) ≤ sc.T * o :=
    mul_le_mul h_loc_6445 hd' dist_nonneg (by linarith [sc.hundred_le_thirtieth_power])
  have h2 : matrix_family_bilinear_form (B₀.exi_106 W) y + matrix_family_bilinear_form (B₀.exi_106 W) F ≤ matrix_family_bilinear_form (B₀.exi_106 W) (y ⊞₂ F) := pairing_box_add_of_opposite _ _ _
  have hV : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := FiniteIndexData.uniformization_comp_1 combine_residue_coordinates_spec _ hP
  have hS : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) :=
    FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) _ hV
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ α, siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) α :=
    ((joint_iff_marginals_and_independence (E := fun α o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) α)).1 hS).1
  set f : σ → w.A.M.F := fun α => (J α).toEquivariantApproximation.toInv_100.Y fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) α with hf
  have hyf : y = prime_power_fiber_scaling_finset_sum Finset.univ f := rfl
  have h4 : ∑ α, matrix_family_bilinear_form (B₀.exi_106 W) (f α) ≤ matrix_family_bilinear_form (B₀.exi_106 W) y := by
    rw [hyf]
    exact sum_bilinear_form_le _ Finset.univ f
  have h5 : ∀ α, -weight_family_integral sc.n (st α) - 100 * sc.e * sc.T ^ 2 ≤ matrix_family_bilinear_form (B₀.exi_106 W) (f α) := fun α => by
    rw [matrix_family_pairing_comm]
    exact FlatUltrafilterModel.InvariantPairApproximation.integral_bilinear_lower_bound w (J α) (co_mul_vec_eq_map_of_real_mul_vec α) B₀ h_le_6591
  have abv_100 : ∑ α, (-weight_family_integral sc.n (st α) - 100 * sc.e * sc.T ^ 2) ≤ ∑ α, matrix_family_bilinear_form (B₀.exi_106 W) (f α) :=
    Finset.sum_le_sum fun α _ => h5 α
  have h7 : ∑ α, (-weight_family_integral sc.n (st α) - 100 * sc.e * sc.T ^ 2) =
      -(∑ α, weight_family_integral sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_9582 : matrix_family_bilinear_form x (B₀.exi_106 W) = matrix_family_bilinear_form (B₀.exi_106 W) x := matrix_family_pairing_comm _ _
  have h_loc_102 := (abs_le.1 hlip).2
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueBoxes
