module

public import P.ModularPairWeightEstimate_M74475
public import P.ExistsUnimodularTuplePreservingColumn_M93944
public import P.UnimodularLiftExtension_M34624
public import P.TranscendentalSecondCoordinate_M31256
public import P.FieldTowerDerivationPropertyOfUniformi_M38292
public import P.MatrixActionMemOfMapsLe_M07785
public import P.DistNormalizeLeOfZero_M88122
public import P.ResidueWeightEqSucc_M71103
public import P.EventFunctionalMono_M01722
public import P.FinsetSumCharacterCongr_M50030
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

private def extend_weighted_transform_data {A : DenseRationalPlaceSystem} {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) (g : Matrix (Fin 2) (Fin 2) ℚ) (dif_105 : g.det ≠ 0)
    (hap : ∀ v, D.g v 0 0 * g 0 1 ≠ D.g v 0 1 * g 0 0) (z : A.M.F) (R : ℕ) (hz : is_bounded_integral_filtration z R) :
    weighted_atlas_transform.Data_1 A.M (k + 1) where
  g := Fin.lastCases g D.g
  det v := by
    induction v using Fin.lastCases with
    | last => simpa using dif_105
    | cast v => simpa using D.det v
  exists_uniform_weight_relation := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast v' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h
        exact hap v' (by linear_combination -h)
    | cast v =>
      induction v' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hap v
      | cast v' =>
        simp only [Fin.lastCases_castSucc]
        exact D.exists_uniform_weight_relation fun h => hvv' (by rw [h])
  z := Fin.lastCases z D.z
  R := Fin.lastCases R D.R
  int v := by
    induction v using Fin.lastCases with
    | last => simpa using hz
    | cast v => simpa using D.int v

private theorem exceptional_fiber_height_le_sum {A : DenseRationalPlaceSystem} {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    isi_100 (D.exi_107.exi_113 p) ≤ ∑ v, isi_100 (D.z v) := by
  let D' : weighted_atlas_transform.Data_1 A.M k :=
    { g := D.g, det := D.det, exists_uniform_weight_relation := D.exists_uniform_weight_relation, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => PrimeLocalAnalysis.AverageEstimates.bounded_integral_filtration_zero }
  have h_loc_4634 : D'.arithmetic_compatibility_of_three_comparisons = 0 := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, D']
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := PrimeLocalAnalysis.paired_integrals_unit A
  have h_mem_2130 : isi_100 (D'.exi_107.exi_113 p).exists_maximal_ideal_of_valuation ≤ 0 := by
    have h := PrimeMatrixConstructions.size_le_of_bounded_filtration (D'.integral_filtration_at_infty hp)
    rwa [h_loc_4634, Nat.cast_zero] at h
  have h_loc_21451 : (D'.exi_107.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [D'.projection_weight_eq_sum_1 hp]
    simp [D', Mri_100.projection_eq_zero_of_galois]
  have hsq := Mri_100.centered_norm_sq hm (D'.exi_107.exi_113 p)
  have h0 : isi_100 (D'.exi_107.exi_113 p) = 0 := by
    have hc0 : isi_100 (D'.exi_107.exi_113 p).exists_maximal_ideal_of_valuation = 0 := le_antisymm h_mem_2130 (matrix_norm_nonneg _)
    rw [hc0, h_loc_21451] at hsq
    have h2 : isi_100 (D'.exi_107.exi_113 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := weighted_atlas_transform.dist_eval_le_sum_dist D D' rfl p hp
  calc isi_100 (D.exi_107.exi_113 p) ≤ dist (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) + isi_100 (D'.exi_107.exi_113 p) := PrimeLocalAnalysis.WeightFiltrationSplitting.size_le_dist_add_size _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, isi_100 (D.z v) := rfl

private theorem uniform_triple_estimate {A : DenseRationalPlaceSystem} {T : ℝ} {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458]
    (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458) (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω))
    (hN : (N : ℝ) ≤ Real.exp T) (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T)
    (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T) (U : characteristic_locus → ℤ) (hU : observable_relation U T₁) (P : Nat.Primes) :
    ∃ matrix_reindex_condition : FilteredNilpotentGenerators, isi_100 (matrix_reindex_condition.top A.toNormalizedMeasureAction) ^ 2 ≤ 3 * T ∧
      A.map_105 P (matrix_reindex_condition.top A.toNormalizedMeasureAction) ⊞₂ A.map_105 P (matrix_reindex_condition.exi_106 A.toNormalizedMeasureAction) = 0 ∧
      ∀ u : ℤ, A.map_105 P (witt_lift_matrix_condition A.toNormalizedMeasureAction T₁) ⊞₂
        A.map_105 P (witt_lift_matrix_condition A.toNormalizedMeasureAction fun ω => (valuation_of_directional_difference X (fun ω => u * U ω) ω, T₀ ω)) = A.map_105 P (matrix_reindex_condition.top A.toNormalizedMeasureAction) := by
  classical
  obtain ⟨matrix_reindex_condition, h_le_3745, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_732 (ResidueSums.indep_const_of_loc h_loc_732.1)
  have adj_101 : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have h2 := h1.trans hN
    by_contra h'
    have := Real.exp_lt_exp.2 (lt_of_not_ge h')
    rw [Real.exp_zero] at this
    linarith only [h2, this]
  refine ⟨matrix_reindex_condition, ?_, ?_, ?_⟩
  · rw [FilteredNilpotentGenerators.Is.top h_le_3745, local_value_sq_eq h_loc_732.1]
    refine (entropy_le_log_card_of_loc h_loc_732.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ZMod N × h_arg_11094 × h_arg_10458)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [adj_101]
    · have hc : (Fintype.card (ZMod N × h_arg_11094 × h_arg_10458) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast
        have spe_100 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [spe_100]
        have h_loc_23187 : (0 : ℝ) ≤ (Fintype.card h_arg_11094 : ℝ) := by positivity
        have h_loc_21736 : (0 : ℝ) ≤ (Fintype.card h_arg_10458 : ℝ) := by positivity
        have lie_103 : (0 : ℝ) ≤ (N : ℝ) := by positivity
        exact mul_le_mul hN (mul_le_mul h_mem_2028 h_loc_22292 h_loc_21736 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ZMod N × h_arg_11094 × h_arg_10458)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · have htop : A.map_105 P (matrix_reindex_condition.top A.toNormalizedMeasureAction) = matrix_reindex_condition.top (A.res P) := by
      rw [FilteredNilpotentGenerators.Is.top h_le_3745, FilteredNilpotentGenerators.Is.top h_le_3745, residue_map_valuation_matrix P h_loc_732.1]
    have hneg : A.map_105 P (matrix_reindex_condition.exi_106 A.toNormalizedMeasureAction) = matrix_reindex_condition.exi_106 (A.res P) := by
      unfold FilteredNilpotentGenerators.exi_106 finite_coordinate_element
      rw [map_to_residue_field_smul]
      congr 1
      exact DenseRationalPlaceSystem.map_to_residue_field_apply_of_eventual_model A P (eventual_residue_model_top _)
    rw [htop, hneg, MetricCone.binary_sum_comm]
    exact PrimeIndexedMeasures.boundary_add_top_eq_zero matrix_reindex_condition
  · intro u
    have hE : siegel_uniformization_1 (exi_114 (fun ω => (X ω, T₀ ω)) T₁) := by
      have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_732 (Equiv.prodAssoc (ZMod N) h_arg_11094 h_arg_10458).symm
      exact h
    obtain ⟨h_loc_1940, pol_110, hind⟩ := uniform_pair_iff.1 hE
    let f : h_arg_10458 → ℤ := fun t => if h : ∃ ω, T₁ ω = t then U h.choose else 0
    have hf : ∀ ω, U ω = f (T₁ ω) := by
      intro ω
      have h : ∃ ω', T₁ ω' = T₁ ω := ⟨ω, rfl⟩
      simp only [f, h, dite_true]
      exact hU ω h.choose h.choose_spec.symm
    let e : h_arg_10458 → (ZMod N × h_arg_11094) ≃ (ZMod N × h_arg_11094) := fun t =>
      (Equiv.addRight (((u * f t : ℤ)) : ZMod N)).prodCongr (Equiv.refl h_arg_11094)
    obtain ⟨h_mem_1021, h_le_3682⟩ := Indep.finite_polynomial_system_estimate h_loc_1940 hind e
    have hY : (fun ω => (e (T₁ ω)) (X ω, T₀ ω)) = fun ω => (valuation_of_directional_difference X (fun ω => u * U ω) ω, T₀ ω) := by
      funext ω
      simp [e, valuation_of_directional_difference, hf ω]
    rw [hY] at h_mem_1021 h_le_3682
    rw [residue_map_valuation_matrix P pol_110.1, residue_map_valuation_matrix P h_mem_1021.1, FilteredNilpotentGenerators.Is.top h_le_3745, residue_map_valuation_matrix P h_loc_732.1,
      ← (independent_sum_and_orthogonality (W := A.res P) h_le_3682.symm).1]
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [valuation_of_directional_difference, hf ω, hf ω', hX, h1]
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [valuation_of_directional_difference, hf ω, hf ω', h1] at hX
      exact add_right_cancel hX

variable (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix lo hi h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (c : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.A.M k)

theorem modular_weight_family_bound_1 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix) (he₁ : e₁ ≤ pair_indexed_matrix)
    (quadratic_scale_le_radius : pair_indexed_matrix ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469)
    (prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) (hV : ∀ α, Loc (V α))
    (exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V)
    (hτ : 0 ≤ τ) (tau_le : τ ≤ h_arg_6757) (galois_error_le_half : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_arg_6757 ≤ 1 / 2)
    (hc : Function.Injective c) (exh_100 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = gal_200 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod N) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T) (h_le_6203 : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, observable_relation (V (some (.inl a))) T₀) (hV₁ : ∀ b', observable_relation (V (some (.inr b'))) T₁)
    (P : Nat.Primes) (ul : ZMod P → ℤ) (hul : ∀ v, ((ul v : ℤ) : ZMod P) = v)
    (h_arg_12615 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T ^ 2) (h_ne_205 : ∀ v w', c w' ≠ ul v)
    (hv' : ∀ v, ω.hol_101 ε fun P' => ∀ w', (c w' : ZMod P') ≠ (ul v : ZMod P'))
    (h_loc_1740 : ∀ v, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      exists_uniform_adjoint_residual_bound X ω + ul v * V (some (.inr j)) ω) ≤ h_arg_6757)
    {θ : ℝ} (hθ : 0 < θ) (h_le_5931 : θ ≤ 1) (h_loc_12721 : hi / lo ≤ ((P : ℕ) : ℝ) * (1 - θ))
    {q : ℕ} (hq : 2 * ceil_sq_mul_sq pair_indexed_matrix T ≤ q) (v : ZMod P) :
    valuation_neighborhood_condition P D.exi_107 v q ≤ (1 + 1 / θ) * (5 * (1 + hi / lo) * residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k) := by
  classical
  have val_151 : 1 ≤ k := le_trans (by norm_num) hk
  have matrix_comparison_of_local_data : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have prime_measure_eq_4 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have adj_101 : (0 : ℝ) ≤ T := by linarith only [hT]
  have h_le_3142 : (0 : ℝ) ≤ pair_indexed_matrix := by linarith only [hundred_le_matrix_index]
  have hle_130 : (0 : ℝ) ≤ lo := by linarith only [hlo]
  have hlt_200 : (0 : ℝ) ≤ hi := by linarith only [hlo, hlh]
  have h_le_3985 : 0 ≤ e₁ := by
    have congruent_one_pow : ε < 1 := by
      by_contra h'
      have h := not_lt.mp h'
      have valuation_condition_of_analytic_hypotheses : (0 : ℝ) ≤ k + 2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left h valuation_condition_of_analytic_hypotheses, hε, matrix_comparison_of_local_data]
    obtain ⟨P', hP', hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (outside_exceptional_primes ⟨0, lt_of_lt_of_le (by norm_num) hk⟩) congruent_one_pow
    obtain ⟨E, hE⟩ := exists_residue_coordinates P' hP'
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨h_loc_24159, h_arg_2701, hme_111, h_le_3798, hneg⟩ := finite_residue_family_bound_1 w j b V c D hT hn hcard hb hundred_le_matrix_index weight_le he₁ quadratic_scale_le_radius hsupp prime_lower_bound
    hint hk weight_difference_bound (by linarith only [hlo]) hlh hhi hV exists_residue_coordinates hτ tau_le galois_error_le_half hc exh_100 residue_injective_outside_exception hg hR hfin hD outside_exceptional_primes hε hΛ
  obtain ⟨y, -, h_loc_2761, h_loc_14963, h_loc_7254, h_arg_6209⟩ := modular_pair_weight_estimate w j b V c D hT hn hcard hb hundred_le_matrix_index weight_le he₁ quadratic_scale_le_radius hsupp prime_lower_bound
    hint hk weight_difference_bound hlo hlh hhi hV exists_residue_coordinates hτ tau_le galois_error_le_half hc exh_100 residue_injective_outside_exception hg hR hfin hD outside_exceptional_primes hε hΛ X T₀ T₁ h_loc_732 hN h_mem_2028 h_loc_22292
    h_le_6203 h_ne_zero_1096 hV₁
  have exists_ad_nilpotent_eigenvector_of_row_pairings := fun v : ZMod P => modular_sum_weight_estimate w j b V c D hT hn hcard hb hundred_le_matrix_index weight_le he₁ quadratic_scale_le_radius hsupp prime_lower_bound
    hint hk weight_difference_bound hlo hlh hhi hV exists_residue_coordinates hτ tau_le galois_error_le_half hc exh_100 residue_injective_outside_exception hg hR hfin hD outside_exceptional_primes hε hΛ X T₀ T₁ h_loc_732 hN h_mem_2028 h_loc_22292
    h_le_6203 h_ne_zero_1096 hV₁ (ul v) (h_arg_12615 v) (hv' v) (h_loc_1740 v)
  choose x _ h_loc_7920 hxd hxn h_arg_9302 using exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨matrix_reindex_condition, h_le_3745, h_le_5528, automorphic_norm_condition_holds⟩ := uniform_triple_estimate (A := w.A) X T₀ T₁ h_loc_732 hN h_mem_2028 h_loc_22292 (V (some (.inr j))) (hV₁ j) P
  have h_le_3145 : 0 ≤ residue_error_bound pair_indexed_matrix T h_arg_6757 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold residue_error_bound exists_uniform_approximation_exponent
    positivity
  have hlo_101 : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T + 10 * pair_indexed_matrix ^ 2 * T + 1 ≤
      residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold residue_count_bound
    linarith only [h_le_3145]
  have h_loc_8620 : (1 : ℝ) ≤ pair_indexed_matrix * T := by nlinarith only [hundred_le_matrix_index, hT]
  have h_le_515 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [matrix_comparison_of_local_data]
  have h_loc_7302 : (projective_point_matrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [projective_point_matrix, Matrix.det_fin_two_of]
  have h_loc_21571 : ∀ v, D.g v 0 0 * projective_point_matrix (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g v 0 1 * projective_point_matrix (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro v
    rw [hg v]
    simp [projective_point_matrix, gal_200]
  have h_loc_17015 : ∀ v : ZMod P, (gal_200 (ul v)).det ≠ 0 := by
    intro v
    simp [gal_200, Matrix.det_fin_two_of]
  have h_loc_10586 : ∀ (v : ZMod P) w', D.g w' 0 0 * gal_200 (ul v) 0 1 ≠ D.g w' 0 1 * gal_200 (ul v) 0 0 := by
    intro v w'
    rw [hg w']
    have h1 : ((c w' : ℤ) : ℚ) ≠ ((ul v : ℤ) : ℚ) := by exact_mod_cast h_ne_205 v w'
    simp only [gal_200, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, mul_one]
    intro h
    exact h1 (by linarith only [h])
  let h_loc_3007 := extend_weighted_transform_data D (projective_point_matrix OnePoint.infty) h_loc_7302 h_loc_21571 y (ceil_sq_mul_sq pair_indexed_matrix T) h_loc_2761
  let Isr_100 : ZMod P → weighted_atlas_transform.Data_1 w.A.M (k + 1) := fun v =>
    extend_weighted_transform_data D (gal_200 (ul v)) (h_loc_17015 v) (h_loc_10586 v) (x v) (ceil_sq_mul_sq pair_indexed_matrix T) (h_loc_7920 v)
  have hgi : ∀ w' : Fin k, h_loc_3007.g w'.castSucc = D.g w' := fun w' => by simp [h_loc_3007, extend_weighted_transform_data]
  have hzi : ∀ w' : Fin k, h_loc_3007.z w'.castSucc = D.z w' := fun w' => by simp [h_loc_3007, extend_weighted_transform_data]
  have h_integrable_31 : ∀ w' : Fin k, h_loc_3007.R w'.castSucc = D.R w' := fun w' => by simp [h_loc_3007, extend_weighted_transform_data]
  have h_loc_6259 : ∀ v (w' : Fin k), (Isr_100 v).g w'.castSucc = D.g w' := fun v w' => by simp [Isr_100, extend_weighted_transform_data]
  have bounded_specialize_integer_variables : ∀ v (w' : Fin k), (Isr_100 v).z w'.castSucc = D.z w' := fun v w' => by simp [Isr_100, extend_weighted_transform_data]
  have h_loc_16840 : ∀ v (w' : Fin k), (Isr_100 v).R w'.castSucc = D.R w' := fun v w' => by simp [Isr_100, extend_weighted_transform_data]
  have h_loc_8979 : h_loc_3007.g (Fin.last k) = projective_point_matrix OnePoint.infty := by simp [h_loc_3007, extend_weighted_transform_data]
  have h_loc_2755 : h_loc_3007.z (Fin.last k) = y := by simp [h_loc_3007, extend_weighted_transform_data]
  have h_mem_1243 : h_loc_3007.R (Fin.last k) = ceil_sq_mul_sq pair_indexed_matrix T := by simp [h_loc_3007, extend_weighted_transform_data]
  have hgl : ∀ v, (Isr_100 v).g (Fin.last k) = gal_200 (ul v) := fun v => by simp [Isr_100, extend_weighted_transform_data]
  have h_le_1280 : ∀ v, (Isr_100 v).z (Fin.last k) = x v := fun v => by simp [Isr_100, extend_weighted_transform_data]
  have h_loc_10868 : ∀ v, (Isr_100 v).R (Fin.last k) = ceil_sq_mul_sq pair_indexed_matrix T := fun v => by simp [Isr_100, extend_weighted_transform_data]
  have h_loc_20331 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hlt_200
  have h_loc_20538 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hle_130
  have h_loc_22453 : (0 : ℝ≥0) < lo.toNNReal := Real.toNNReal_pos.mpr (by linarith only [hlo])
  have hlo_137 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have h_mem_1936 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ ((P : ℕ) : ℝ) * (1 - θ) := by
    rw [h_loc_20331, h_loc_20538]; exact h_loc_12721
  have hsq := Real.sq_sqrt h_loc_24159
  have hs0 := Real.sqrt_nonneg (family_scale n b)
  have h_le_3505 : 0 ≤ (k : ℝ) ^ 2 * pair_indexed_matrix * T := by positivity
  have hz2 : ∀ w', isi_100 (D.z w') ^ 2 ≤ family_scale n b + 3 * pair_indexed_matrix * T * e₁ := by
    intro w'
    have h2 : isi_100 (D.z w') ^ 2 ≤ (√(family_scale n b) + e₁) ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) (hme_111 w') 2
    have h3 := mul_le_mul_of_nonneg_right h_arg_2701 h_le_3985
    have h4 := mul_le_mul_of_nonneg_right he₁ h_le_3985
    have h5 : pair_indexed_matrix * e₁ * 1 ≤ pair_indexed_matrix * e₁ * T :=
      mul_le_mul_of_nonneg_left (by linarith only [hT]) (mul_nonneg h_le_3142 h_le_3985)
    nlinarith only [h2, hsq, h3, h4, h5]
  have h_loc_20426 : ∀ w', (k : ℝ) ^ 2 * isi_100 (D.z w') ^ 2 ≤ (k : ℝ) ^ 2 * family_scale n b +
      residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    intro w'
    have h1 := mul_le_mul_of_nonneg_left (hz2 w') (sq_nonneg (k : ℝ))
    have h2 : 3 * (k : ℝ) ^ 2 * pair_indexed_matrix * T * e₁ ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T := by
      nlinarith only [h_le_3505, h_le_3985]
    nlinarith only [h1, h2, hlo_101, h_le_3142, adj_101]
  have h_loc_20242 : 0 ≤ residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [h_le_3985]
      positivity
    nlinarith only [this, hlo_101, h_le_3142, adj_101]
  have hlo_133 : isi_100 (D.exi_107.exi_113 (0, 1)) ≤ k * (pair_indexed_matrix * T + e₁) := by
    refine (exceptional_fiber_height_le_sum D (by simp)).trans ?_
    calc ∑ w', isi_100 (D.z w') ≤ ∑ h_arg_8761 : Fin k, (pair_indexed_matrix * T + e₁) :=
          Finset.sum_le_sum fun w' _ => (hme_111 w').trans (by linarith only [h_arg_2701])
      _ = k * (pair_indexed_matrix * T + e₁) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : 3 * isi_100 (D.exi_107.exi_113 (0, 1)) ≤ residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h1 : 3 * ((k : ℝ) * (pair_indexed_matrix * T)) ≤ 300 * ((k : ℝ) ^ 2 * pair_indexed_matrix * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right h_le_515 (by positivity : (0 : ℝ) ≤ pair_indexed_matrix * T), h_le_3505]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * pair_indexed_matrix * T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right h_le_515 h_le_3985
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (pair_indexed_matrix * T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, h_loc_8620]
      nlinarith only [h3, h4, h_le_3985, h_le_3505]
    have abv_100 : 100 * ((k : ℝ) ^ 2 * pair_indexed_matrix * T) * e₁ + 300 * ((k : ℝ) ^ 2 * pair_indexed_matrix * T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T := by ring
    nlinarith only [hlo_133, h1, h2, abv_100, hlo_101, h_le_3142, adj_101]
  have h_loc_12741 := h_le_3798
  have h_loc_22637 := h_arg_6209 h_loc_3007 hgi hzi h_integrable_31 h_loc_8979 h_loc_2755 h_mem_1243
  rw [← h_loc_20331] at h_loc_22637
  have h_loc_23247 : ∀ v, 2 * k * (lo.toNNReal : ℝ) * (weight_family_integral n (b none) +
      sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a)))) - residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      isi_100 ((Isr_100 v).exi_107.exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
    intro v
    rw [h_loc_20538]
    exact h_arg_9302 v (Isr_100 v) (h_loc_6259 v) (bounded_specialize_integer_variables v) (h_loc_16840 v) (hgl v) (h_le_1280 v) (h_loc_10868 v)
  have h_ne_zero_1195 : -(k * (hi.toNNReal : ℝ) * (sum_weight_family_integrals n (fun b' : σ₁ => b (some (.inr b'))) +
      (weight_family_integral n (b none) + sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a)))))) -
      residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      (hi.toNNReal : ℝ) * ∑ w', matrix_family_bilinear_form (D.z w') (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) := by
    rw [h_loc_20331]
    set M := sum_weight_family_integrals n (fun b' : σ₁ => b (some (.inr b'))) +
      (weight_family_integral n (b none) + sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a))))
    have hsum : (k : ℝ) * (-M - 10 * (e₁ + 3) * T) ≤ ∑ w', matrix_family_bilinear_form (D.z w') (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) := by
      calc (k : ℝ) * (-M - 10 * (e₁ + 3) * T) = ∑ h_arg_8761 : Fin k, (-M - 10 * (e₁ + 3) * T) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun w' _ => hneg matrix_reindex_condition h_le_3745 w'
    have h1 := mul_le_mul_of_nonneg_left hsum hlt_200
    have h2 : hi * ((k : ℝ) * (10 * (e₁ + 3) * T)) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T := by
      have h_loc_4200 : 0 ≤ (e₁ + 3) * T := by
        have : 0 ≤ e₁ + 3 := by linarith only [h_le_3985]
        positivity
      have h3 : hi * (k : ℝ) ≤ pair_indexed_matrix * (k : ℝ) ^ 2 :=
        mul_le_mul hhi h_le_515 (by positivity) h_le_3142
      have hpos : 0 ≤ pair_indexed_matrix * (k : ℝ) ^ 2 * ((e₁ + 3) * T) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h3 h_loc_4200, hpos]
    nlinarith only [h1, h2, hlo_101, h_le_3142, adj_101]
  have key := unimodular_lift_extension (A := w.A) P val_151 D h_loc_3007 Isr_100 hgi hzi h_integrable_31 h_loc_6259 bounded_specialize_integer_variables h_loc_16840 h_loc_22453 hlo_137 hθ h_le_5931 h_mem_1936
    (fun v => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (valuation_of_directional_difference X (fun ω => ul v * V (some (.inr j)) ω) ω, T₀ ω))
    ul hul h_le_5528 (fun v => automorphic_norm_condition_holds (ul v)) hq x h_loc_2761 h_loc_7920 h_loc_8979 h_loc_2755 h_mem_1243 hgl h_le_1280 h_loc_10868 h_loc_14963 hxd h_loc_20242 h_loc_20426 h_loc_12741 h_loc_22637
    h_loc_23247 h_ne_zero_1195 h_loc_7254 hxn hδ v
  rw [h_loc_20331, h_loc_20538] at key
  exact key

end com_125
