module
public import P.WeightedSequenceElement_M13559
public import P.UniformizationOfBasisImages_M24480
public import P.BilinearFormLowerBound_M42036
public import P.MatrixFamilyPairingComm_M10674
public import P.DisjointAverageNormDistBounds_M28661
public import P.EntropyLeOfObservable_M67268
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.ArithmeticMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace place_norm_bound

theorem neg_mul_le_mul {a s x ε : ℝ} (ha0 : 0 ≤ a) (is_unit_of_invertible_change : a ≤ s) (hx : -ε ≤ x) (hε : 0 ≤ ε) :
    -(s * ε) ≤ a * x := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha0, mul_le_mul_of_nonneg_right is_unit_of_invertible_change hε]

theorem scale_count_le_initial (S : Local_1.ResidueConfigurations_1.rational_scale_bound) (j : ℕ) : S.N j ≤ S.N 0 := by
  unfold Local_1.ResidueConfigurations_1.rational_scale_bound.N
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne S.P))
  have := Nat.mul_le_mul_right (S.υ + 1) (Nat.sub_le S.r j)
  simp only [Nat.sub_zero]
  omega

theorem card_mul_log_le_1 (E : BlowupSequenceOpenCover L) {q : ℕ} (tan_101 : 0 < q) (hq : q ≤ E.top) :
    (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 6 := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.five_le_of_matrix_bound
  have h_loc_19178 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_loc_24871 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_diff
  have h_le_5478 : 0 ≤ Real.log E.Z := Real.log_nonneg map_zeta_ratio
  have h_ne_zero_449 : (0 : ℝ) < q := by exact_mod_cast tan_101
  have hqt : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hq
  have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
    rw [BlowupSequenceOpenCover.top, Nat.cast_pow, Real.log_pow]
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : Real.log q ≤ Real.log (E.top : ℝ) := Real.log_le_log h_ne_zero_449 hqt
  have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_loc_11775 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z := mul_le_mul hceil h_loc_19178 (mul_nonneg hD0 h_loc_11775) (by positivity)
    _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_loc_24871 (by positivity)
    _ ≤ E.Z ^ 6 := by
        have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ map_zeta_ratio (by norm_num)
        have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
        rw [e]; linarith

theorem ultrascale_sqrt_bound {r β Z T e : ℝ} (k : ℕ) (hβ : 0 < β) (int_109 : 1 ≤ Z) (hr : r ≤ Z) (hT : 100 ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ (k + 8) ≤ 1) (hZT : Z ^ (k + 8) ≤ T) :
    (r + 1) * (β * Z * (e * T ^ 2)) ≤ β * (Z ^ k)⁻¹ := by
  have h_diff : 0 < Z := by linarith
  have adj_101 : 0 < T := by linarith
  have h_lt_1098 : 0 < Z ^ k := pow_pos h_diff k
  have hZ2 : Z ^ (k + 2) ≤ T := le_trans (pow_le_pow_right₀ int_109 (by omega)) hZT
  have h_le_1841 : e * T ^ 3 * 100 ≤ 1 := by
    have h1 : T ^ 3 * 100 ≤ T ^ (k + 8) := by
      calc T ^ 3 * 100 ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = T ^ 4 := by ring
        _ ≤ T ^ (k + 8) := pow_le_pow_right₀ (by linarith) (by omega)
    calc e * T ^ 3 * 100 = e * (T ^ 3 * 100) := by ring
      _ ≤ e * T ^ (k + 8) := mul_le_mul_of_nonneg_left h1 he0
      _ ≤ 1 := he
  have h_loc_3471 : (r + 1) * (Z * (e * T ^ 2)) * Z ^ k ≤ 1 := by
    have hr1 : r + 1 ≤ 2 * Z := by linarith
    have hA : 0 ≤ Z * (e * T ^ 2) * Z ^ k := by positivity
    calc (r + 1) * (Z * (e * T ^ 2)) * Z ^ k = (r + 1) * (Z * (e * T ^ 2) * Z ^ k) := by ring
      _ ≤ 2 * Z * (Z * (e * T ^ 2) * Z ^ k) := mul_le_mul_of_nonneg_right hr1 hA
      _ = 2 * Z ^ (k + 2) * (e * T ^ 2) := by ring
      _ ≤ 2 * T * (e * T ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 2 * (e * T ^ 3) := by ring
      _ ≤ 1 := by linarith
  have e1 : (r + 1) * (β * Z * (e * T ^ 2)) = β * ((r + 1) * (Z * (e * T ^ 2))) := by ring
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  have e2 : (r + 1) * (Z * (e * T ^ 2)) = (r + 1) * (Z * (e * T ^ 2)) * Z ^ k * (Z ^ k)⁻¹ := by
    rw [mul_assoc _ (Z ^ k), mul_inv_cancel₀ h_lt_1098.ne', mul_one]
  rw [e2]
  exact mul_le_of_le_one_left (inv_nonneg.2 h_lt_1098.le) h_loc_3471

end place_norm_bound

theorem uniform_selected_coordinates (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      ∀ {m : ℕ} (C : characteristic_locus → Fin m), siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      observable_relation C (fun ω => (F.X.V ω, F.X.A ω)) →
      observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ matrix_family_bilinear_form F.B (coloring_weight F C) := by
  intro k
  refine ⟨0, k + 8, ?_⟩
  intro E hE F _ m C hU hC _
  have int_109 := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hcR : k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith
  have adj_101 : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ E.sc.e := E.sc.ramification_index_pos.le
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have h_loc_6344 : E.sc.e * E.sc.T ^ (k + 8) ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
      E.log_terms_le_fractional_powers.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hcR))
    calc E.sc.e * E.sc.T ^ (k + 8) ≤ (E.sc.T ^ (k + 8))⁻¹ * E.sc.T ^ (k + 8) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_le_919 : E.Z ^ 4 ≤ E.sc.T := le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega)) hZT
  have h_le_5337 : E.Z ^ 8 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 8 = (E.Z ^ 4) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) h_le_919 2
  have h_le_4405 : E.Z ^ 6 ≤ E.Z ^ 8 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.index_le_scale
  have h_ne_zero_8 : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_7468 : F.S.N 0 ≤ E.top :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → mem_of_coordinate_extension E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+
        mem_of_coordinate_extension E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact siegel_uniformization_1.comp h (prime_condition_of_surjective g hg)
  obtain ⟨h_loc_22190, h_loc_20016, -⟩ := uniform_pair_iff.mp hU
  have h_loc_17281 : ∀ j : Fin F.S.r, siegel_uniformization_1 (F.X.H j) := fun j => (joint_iff_marginals_and_independence.mp h_loc_22190).1 j
  have h_loc_14383 : ∀ j : Fin F.S.r, H (F.X.H j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(h_loc_17281 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h_loc_1383 : F.S.residue_specialization_index j ≤ E.top := by
      have h1 : F.S.residue_specialization_index j ≤ F.S.N j := by
        rw [Local_1.ResidueConfigurations_1.rational_scale_bound.modulus_eq_prime_mul]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans ((place_norm_bound.scale_count_le_initial F.S j).trans h_le_7468)
    have := place_norm_bound.card_mul_log_le_1 E (Nat.pos_of_ne_zero (NeZero.ne _)) h_loc_1383
    linarith
  have h_le_2823 : siegel_uniformization_1 (fun ω => (F.X.V ω, F.X.A ω)) := by
    let f : mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+ mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1))) :=
      ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)).comp (AddMonoidHom.snd _ _)
    have hf : Function.Surjective f := by
      rintro ⟨v, a⟩
      exact ⟨(0, v, a, 0), rfl⟩
    exact siegel_uniformization_1.comp F.X.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective f hf)
  have h_loc_18160 : H (fun ω => (F.X.V ω, F.X.A ω)) ≤ E.sc.T ^ 2 := by
    have h_loc_19944 : F.S.weighted_residue_transform ≤ E.top := by
      have h1 : F.S.weighted_residue_transform ≤ F.S.N 0 := by
        rw [Local_1.ResidueConfigurations_1.rational_scale_bound.count_zero_eq]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans h_le_7468
    have hcard : Fintype.card (mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1)))) ≤
        E.top ^ Fintype.card E.w.D * (E.top ^ Fintype.card E.w.D) ^ F.S.r := by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left h_loc_19944 _) ((Finset.prod_le_prod' fun j _ =>
        Nat.pow_le_pow_left ((place_norm_bound.scale_count_le_initial F.S _).trans h_le_7468) _).trans (le_of_eq ?_))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h_le_2823.H]
    have hpos : (0 : ℝ) < Fintype.card (mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1)))) := by
      exact_mod_cast Fintype.card_pos
    have core_of_structural_hypotheses := place_norm_bound.card_mul_log_le_1 E h_ne_zero_8 le_rfl
    have h_loc_8640 : (1 : ℝ) ≤ E.top := by exact_mod_cast h_ne_zero_8
    have hlt : 0 ≤ Real.log (E.top : ℝ) := Real.log_nonneg h_loc_8640
    refine (Real.log_le_log hpos (Nat.cast_le.mpr hcard)).trans ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ)) ≤ E.Z * E.Z ^ 6 :=
      mul_le_mul h_linIndep_34 core_of_structural_hypotheses (mul_nonneg (Nat.cast_nonneg _) hlt) (by linarith)
    have h7 : E.Z ^ 7 * 2 ≤ E.Z ^ 8 := by
      have differential_control_of_integrality : E.Z ^ 8 = E.Z ^ 7 * E.Z := by ring
      rw [differential_control_of_integrality]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_le_6345 : E.Z ^ 6 ≤ E.Z ^ 7 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    have h_loc_14860 : E.Z * E.Z ^ 6 = E.Z ^ 7 := by ring
    nlinarith [core_of_structural_hypotheses, h1, h7, h_le_6345, h_le_5337]
  have h_loc_23420 : H C ≤ E.sc.T ^ 2 := (entropy_le_of_observable h_le_2823.1 hC).trans h_loc_18160
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have h_loc_14658 : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have h_loc_6410 : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W (F.X.H j)) := fun j =>
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bilinear_form_lower_bound_1 E.ℛ hc1 h_loc_14658 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386 (h_loc_17281 j).1 (h_loc_14383 j)
  have h_le_2895 : -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W C) :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bilinear_form_lower_bound_1 E.ℛ hc1 h_loc_14658 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386 h_loc_20016.1 h_loc_23420
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have h_loc_23419 : F.σ F.r = 0 := F.finite_matrix_identity_3 F.r le_rfl
  have h_le_6533 : 0 ≤ F.σ 0 := h_loc_23419 ▸ F.scale_witness (Nat.zero_le F.r)
  have h_loc_8049 : F.σ 0 ≤ E.g.β * E.Z := F.sigma_le_beta_mul_z 0
  have h_loc_5629 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤
      matrix_family_bilinear_form F.B ((F.σ 0 - F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (F.X.H j)) := by
    intro j
    have hj : (j : ℕ) ≤ F.r := by have := j.2; have h2 := F.r_eq; omega
    have h_ne_zero_124 : 0 ≤ F.σ j := h_loc_23419 ▸ F.scale_witness hj
    rw [Ari_102.MetricCone.matrix_family_bilinear_form_smul_right, Real.coe_toNNReal _ (sub_nonneg.mpr (F.scale_witness (Nat.zero_le _)))]
    exact place_norm_bound.neg_mul_le_mul (sub_nonneg.mpr (F.scale_witness (Nat.zero_le _))) (by linarith) (h_loc_6410 j) hε0
  have h_le_3844 : -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ matrix_family_bilinear_form F.B ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W C) := by
    rw [Ari_102.MetricCone.matrix_family_bilinear_form_smul_right, Real.coe_toNNReal _ h_le_6533]
    exact place_norm_bound.neg_mul_le_mul h_le_6533 h_loc_8049 h_le_2895 hε0
  have hsum : -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤
      matrix_family_bilinear_form F.B (prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (F.X.H j)) := by
    refine le_trans ?_ (Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le F.B Finset.univ _)
    calc -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)))
        = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => h_loc_5629 j
  have height_bound_scaled_monomial := Ari_102.MetricCone.pairing_box_add_of_opposite F.B
    (prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (F.X.H j))
    ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W C)
  have h_loc_12195 := place_norm_bound.ultrascale_sqrt_bound k h_ne_zero_1056 map_zeta_ratio h_linIndep_34 h_loc_22210 he0 h_loc_6344 hZT
  have log_height_add_le_of_finrank_le : -(((F.S.r : ℝ) + 1) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤ matrix_family_bilinear_form F.B (coloring_weight F C) :=
    le_trans (by linarith) height_bound_scaled_monomial
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.ArithmeticMeasures_1

end
