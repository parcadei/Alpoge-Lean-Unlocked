module

public import P.Measure_NNReal_M79177
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueDensity_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

theorem swap (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ hi : ℝ, (σ' : ℝ) ≤ hi → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) →
      D.z (Fin.last k) = weighted_atlas_transform.filtration_eq_self_of_bounded R (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) →
    ∃ D' : weighted_atlas_transform.Data_1 w.A.M (k + 1), D'.g = D.g ∧ (∀ u, D'.R u = R) ∧ (∀ u, w.A.type_a_weight_parity_condition (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ ((σ' : ℝ) + hi) * sc.G ^ 20) ∧
      (∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4) ∧
      dist (D'.z (Fin.last k)) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) ≤ hi * (sc.T ^ c₁)⁻¹ + 4 ∧
      ∀ u, dist (D.z u) (D'.z u) ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
  classical
  obtain ⟨h_loc_21981, h_loc_17017⟩ := NonnegativeMeasureBounds_2.exists_modular_family_threshold hS c₁
  refine ⟨max h_loc_21981 (max c₁ 30), ?_⟩
  intro c hc w sc g h_loc_2635 hco_100 Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ bounded_field_representation hCS J k ν hk hν σ' hσ' hi h_arg_3288 hhi R
    hR1 h_loc_20317 h_le_389 B' Z h_mem_481 D h_le_487 hDz h_arg_1242
  have hc1 : h_loc_21981 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_8663 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_loc_2626 : 30 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_2635.2.2.2.1
  have h_le_1918 : sc.T ^ c ≤ sc.G := by
    refine le_trans ?_ hco_100
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have h_le_1668 : sc.T ^ c₁ ≤ sc.G ^ 4 :=
    le_trans (pow_le_pow_right₀ pol_110 h_le_8663) (le_trans h_le_1918 (le_self_pow₀ continuous_matrix_eq (by norm_num)))
  have h_le_8576 : sc.T ^ 30 ≤ sc.G := le_trans (pow_le_pow_right₀ pol_110 h_loc_2626) h_le_1918
  have h_le_5981 : (sc.G ^ 4)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := inv_anti₀ (by positivity) h_le_1668
  have h_le_1001 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have h_le_1058 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h_le_8711 : (sc.G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ continuous_matrix_eq)
  have h_loc_7910 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 : ℝ) / 100 ≤ 1)
    rwa [Real.rpow_one] at h
  have h_loc_11753 : (0 : ℝ) ≤ σ' := NNReal.coe_nonneg σ'
  have h_loc_11049 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ'
  have mul_vec_mem_kernel : 0 ≤ hi := le_trans h_loc_11753 h_arg_3288
  have h_le_1516 : (σ' : ℝ) ≤ sc.G ^ 2 := by
    have h5 : (0 : ℝ) < sc.G ^ 5 := by positivity
    have h7 : sc.G ^ 2 * sc.G ^ 5 = sc.G ^ 7 := by ring
    have : (σ' : ℝ) * sc.G ^ 5 ≤ sc.G ^ 2 * sc.G ^ 5 := by linarith
    exact le_of_mul_le_mul_right this h5
  have h_loc_213 : (k : ℝ) ≤ sc.G := le_trans hk (le_trans h_loc_7910 hle_120)
  have h_loc_7430 : (k : ℝ) * σ' ≤ sc.G ^ 3 := by
    calc (k : ℝ) * σ' ≤ sc.G * sc.G ^ 2 := mul_le_mul h_loc_213 h_le_1516 h_loc_11753 (by linarith)
      _ = sc.G ^ 3 := by ring
  have h_le_2694 : hi ≤ sc.G ^ 3 := by linarith
  have hti : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ mul_vec_mem_kernel
  obtain ⟨h_loc_5448, h_loc_8499, h_loc_24924⟩ := uniform_pair_iff.mp h_mem_481
  have hfo : ∀ {M : σ → ℕ} (V : characteristic_locus → Box M), observable_relation (reindex_box_coordinates e V) V := fun V ω ω' h => by
    show (fun x => V ω (residue_coordinate_index e x)) = (fun x => V ω' (residue_coordinate_index e x))
    rw [h]
  have hind : Indep (reindex_box_coordinates e Z) (reindex_box_coordinates e B') := h_loc_24924.symm.mono (hfo Z) (hfo B')
  have h_le_6972 : Fintype.card (Pl ⊕ h_arg_11590) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
    omega
  have h_loc_2326 : ∀ {M : σ → ℕ} [∀ α, NeZero (M α)], (∀ α, Real.log (M α) ≤ sc.T / 100) →
      ∀ V : characteristic_locus → Box M, Loc V → H (reindex_box_coordinates e V) ≤ sc.T ^ 2 := by
    intro M _ hM V hV
    have hL : Loc (reindex_box_coordinates e V) := hV.smooth_curve_pair_function (hfo V)
    refine le_trans (com_125.entropy_le_log_card_of_loc hL) ?_
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have exh_100 : ∀ x : Pl ⊕ h_arg_11590, Real.log (M (residue_coordinate_index e x)) ≤ sc.T / 100 := fun x => hM _
    refine le_trans (Finset.sum_le_sum fun x _ => exh_100 x) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_ne_zero_1003 : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) ≤ sc.T := by
      have h := hCS.card_le
      have h' : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h_le_6972
      linarith
    have adj_101 : (0 : ℝ) ≤ sc.T / 100 := by positivity
    calc (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
          mul_le_mul_of_nonneg_right h_ne_zero_1003 adj_101
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_le_5243 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
    intro α
    have lie_103 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_loc_1709 : (N α : ℝ) ≤ Q α := by
      have h1 := hCS.hundred_le_Q α
      have h2 : (N α : ℝ) ≤ N α * sc.T ^ c := le_mul_of_one_le_right lie_103.le (one_le_pow₀ pol_110)
      linarith
    exact le_trans (Real.log_le_log lie_103 h_loc_1709) (hCS.pointwise_pos α)
  obtain ⟨hsum, h_arg_9487⟩ := NonnegativeMeasureBounds_2.height_scale_interpolation w (reindex_box_coordinates e Z) (reindex_box_coordinates e B') hind.1 hind.2.1 hind hT h_le_8576
    (h_loc_2326 h_le_5243 Z h_loc_8499.1) (h_loc_2326 hCS.pointwise_pos B' h_loc_5448.1) hi.toNNReal (by rw [hti]; exact h_le_2694)
  have h_mem_1243 : ((hi.toNNReal : ℝ≥0) : ℝ) * (sc.G / 2 + (sc.G ^ 4)⁻¹) + 4 ≤ R := by
    rw [hti]
    have h1 : hi * (sc.G ^ 4)⁻¹ ≤ hi := mul_le_of_le_one_right mul_vec_mem_kernel h_le_8711
    have h2 : 100 * hi ≤ hi * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) mul_vec_mem_kernel
      linarith
    have h3 : 100 ≤ (σ' : ℝ) * sc.G := by
      have := mul_le_mul h_loc_11049 (show (100 : ℝ) ≤ sc.G by linarith) (by norm_num) h_loc_11753
      linarith
    have h4 : hi * (sc.G / 2 + (sc.G ^ 4)⁻¹) = hi * sc.G / 2 + hi * (sc.G ^ 4)⁻¹ := by ring
    have h5 : ((σ' : ℝ) + hi) * sc.G = σ' * sc.G + hi * sc.G := by ring
    linarith
  have h_loc_13663 : 1 ≤ hi.toNNReal := by
    rw [← NNReal.coe_le_coe, hti, NNReal.coe_one]
    linarith
  obtain ⟨sum_imaginary_smul_eq, h_arg_4731, h_arg_10654, h_arg_14380, h_arg_10644, h_arg_763⟩ := NonnegativeMeasureBounds_2.independent_sum_reduction_bound h_arg_9487 h_loc_13663 h_mem_1243
  rw [hti] at h_arg_14380 h_arg_10644 h_arg_763
  rw [← hsum] at h_arg_10644 h_arg_763
  have h_loc_9449 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) + 4 ≤ R := by
    have integral_extension_eq : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
    have h1 : (σ' : ℝ) * sc.G ^ 5 = σ' * sc.G ^ 4 * sc.G := by ring
    have h2 : 100 * ((σ' : ℝ) * sc.G ^ 4) ≤ σ' * sc.G ^ 4 * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) (by positivity : (0 : ℝ) ≤ σ' * sc.G ^ 4)
      linarith
    have h3 : (σ' : ℝ) ≤ σ' * sc.G ^ 4 := le_mul_of_one_le_right h_loc_11753 integral_extension_eq
    have h4 : (σ' : ℝ) * (sc.T ^ c₁)⁻¹ ≤ σ' := mul_le_of_le_one_right h_loc_11753 h_le_1058
    have h5 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) = σ' * sc.G ^ 4 + σ' * (sc.T ^ c₁)⁻¹ := by ring
    linarith
  have hfin : ∀ u : Fin k, ∃ z : w.A.M.F, weighted_atlas_transform.is_bounded_integral_filtration z R ∧ w.A.type_a_weight_parity_condition z ∧ w.d.D z ≤ ((σ' : ℝ) + hi) * sc.G ^ 20 ∧
      dist z (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4 ∧
      dist (D.z u.castSucc) z ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
    intro u
    have h_loc_22492 := h_loc_17017 c hc1 w sc g h_loc_2635 hco_100 e st m l L q₀ N Q bounded_field_representation hCS J (ν u) (hν u) (exi_114 B' Z) h_mem_481
    obtain ⟨z, hzI, h_loc_4881, h_loc_5154, h_diff_64, h_ne_208⟩ := NonnegativeMeasureBounds_2.independent_sum_reduction_bound h_loc_22492 hσ' h_loc_9449
    refine ⟨z, hzI, h_loc_4881, ?_, h_diff_64, ?_⟩
    · exact le_trans h_loc_5154 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [hDz u, dist_comm]
      have h := mul_le_mul_of_nonneg_right (show (σ' : ℝ) ≤ σ' + hi by linarith) h_le_1001
      linarith
  choose valuation_subring_coordinate_criterion hzf using hfin
  set z' : Fin (k + 1) → w.A.M.F := fun v => Fin.lastCases (motive := fun _ => w.A.M.F) sum_imaginary_smul_eq valuation_subring_coordinate_criterion v with hz'
  have h_le_1280 : z' (Fin.last k) = sum_imaginary_smul_eq := by simp [hz']
  have bounded_integral_weighted_coeff : ∀ u : Fin k, z' u.castSucc = valuation_subring_coordinate_criterion u := fun u => by simp [hz']
  have hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z' v) (D.R v) := by
    intro v
    rw [h_le_487 v]
    refine Fin.lastCases ?_ (fun u => ?_) v
    · rw [h_le_1280]; exact h_arg_4731
    · rw [bounded_integral_weighted_coeff]; exact (hzf u).1
  refine ⟨⟨D.g, D.det, D.exists_uniform_weight_relation, z', D.R, hint⟩, rfl, h_le_487, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.A.type_a_weight_parity_condition (z' (Fin.last k))
      rw [h_le_1280]; exact h_arg_10654
    · show w.A.type_a_weight_parity_condition (z' u.castSucc)
      rw [bounded_integral_weighted_coeff]; exact (hzf u).2.1
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.d.D (z' (Fin.last k)) ≤ _
      rw [h_le_1280]
      exact le_trans h_arg_14380 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · show w.d.D (z' u.castSucc) ≤ _
      rw [bounded_integral_weighted_coeff]; exact (hzf u).2.2.1
  · intro u
    show dist (z' u.castSucc) _ ≤ _
    rw [bounded_integral_weighted_coeff]; exact (hzf u).2.2.2.1
  · show dist (z' (Fin.last k)) _ ≤ _
    rw [h_le_1280]
    have h := mul_le_mul_of_nonneg_left h_le_5981 mul_vec_mem_kernel
    linarith
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show dist (D.z (Fin.last k)) (z' (Fin.last k)) ≤ _
      rw [h_le_1280, h_arg_1242, dist_comm]
      have h1 := mul_le_mul_of_nonneg_left h_le_5981 mul_vec_mem_kernel
      have h2 := mul_le_mul_of_nonneg_right (show hi ≤ (σ' : ℝ) + hi by linarith) h_le_1001
      linarith
    · show dist (D.z u.castSucc) (z' u.castSucc) ≤ _
      rw [bounded_integral_weighted_coeff]; exact (hzf u).2.2.2.2

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueDensity_1
