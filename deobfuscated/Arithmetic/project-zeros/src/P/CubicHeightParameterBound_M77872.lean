module

public import P.CubicSplittingHeightData_M91463
public import P.UltrascaleParameterBounds_M71440
public import P.ProfileSelfLe_M68962
public import P.RescaledIntervalsEqMin_M75229

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem cubic_height_parameter_bound : ∀ (ce c : ℕ)  (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → RootEnumerationCertificate) (D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ) (ν : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ s : ModularRootFamilyData w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds
      h_arg_11968 em, specialized_height_data s.y ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by
  intro ce c Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em ν H s
  have pol_110 : 1 ≤ sc.T := (one_le_pow₀ (by linarith [H.step.ge] : (1 : ℝ) ≤ Θ)).trans H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith) c) H.exists_normal_closure_valuations.scale_pow_le_2
  have hmn : m ≤ sc.n := by
    have hm := H.nat_abs_le_level_bound
    rw [← H.n_eq] at hm
    exact_mod_cast hm
  have h_le_3447 : η ≤ 1 / 50 := H.scale_eq_4.trans (by norm_num)
  have hpos : (0 : ℝ) ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by positivity
  unfold specialized_height_data
  split_ifs with hX
  · set X := hX.choose with h_loc_21112
    have h_loc_20584 : siegel_uniformization_1 X := hX.choose_spec
    obtain ⟨h_arg_13010, h_arg_11793, hgm, hgr, h_loc_19040⟩ := s.mab_100
    have hd := h_loc_19040 X h_loc_20584
    have h1 : siegel_uniformization_1 fun o => (X o).1 :=
      FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o => (X o).1) (E' := fun o => (X o).2) h_loc_20584
    have h2 : siegel_uniformization_1 fun o => (X o).2 :=
      FiniteMeasureModels.uniformization_right (E := fun o => (X o).1) (E' := fun o => (X o).2) h_loc_20584
    have nm := ResidueDistribution_4.affine_root_family_bound pol_110 hh H.inv_sq_pos h_le_3447 hmn
      (fun α => ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums.rescale_affine_relations_1 (H.box_parametrization_affine_relations α) _) h_arg_13010 hgm _ h1
    have galois_valuation_estimate := ResidueDistribution_4.affine_root_family_bound pol_110 hh H.inv_sq_pos h_le_3447 hmn
      (fun α => ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums.affine_relation_scale_root (H.box_parametrization_affine_relations α) _) h_arg_11793 hgr _ h2
    have height_bound_scaled_monomial : isi_100 ((Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100)).Y X) ≤
        Real.sqrt ((m + 1) * Fintype.card σ) + Real.sqrt ((m + 1) * Fintype.card σ) := by
      have hb := MetricCone.dist_translate_scaled_sum ((Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100).Y fun o => (X o).1)
        ((Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100).Y fun o => (X o).2) 0 0
      rw [MetricCone.box_zero_eq_top] at hb
      exact hb.trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt nm))
        ((le_abs_self _).trans (Real.abs_le_sqrt galois_valuation_estimate)))
    have hsq : Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
    have he : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
      have h0 := H.linear_count_le_log_cube
      have h_loc_23187 := H.nonneg_of_box_bound
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hsq
    have h_loc_16003 := dist_triangle (s.y.Y X)
      ((Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100)).Y X) 0
    change isi_100 (s.y.Y X) ≤ _
    have hn : isi_100 (s.y.Y X) = dist (s.y.Y X) 0 := rfl
    have hn' : isi_100 ((Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100)).Y X) =
        dist ((Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100)).Y X) 0 := rfl
    linarith
  · exact hpos

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
