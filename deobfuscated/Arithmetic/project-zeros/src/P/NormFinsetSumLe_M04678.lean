module

public import P.MulVecEqDerivativeSum_M49084
public import P.ConeNormLeAddDist_M03134
public import P.UniformizationOfEncodingBounds_M69489
public import P.UniformizationOfBasisImages_M24216
public import P.BoundedParameterSetFamily_M35002

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7.GaloisMeasure_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticMeasure_8

theorem norm_finset_sum_le_1 (E : BlowupSequenceOpenCover L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  have height_bound_scaled_monomial : ∀ x y : E.w.W.M.F, isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
    intro x y
    have h := norm_add_sq_1 x y
    have hi := (abs_le.mp (abs_bilinear_form_le_1 x y)).2
    nlinarith [matrix_norm_nonneg (x ⊞₂ y), matrix_norm_nonneg x, matrix_norm_nonneg y]
  have key : ∀ l : List E.w.W.M.F, isi_100 (l.foldr (· ⊞₂ ·) 0) ≤ (l.map isi_100).sum := by
    intro l
    induction l with
    | nil => simp [prime_local_map_zero]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (height_bound_scaled_monomial _ _).trans (by linarith)
  unfold prime_power_fiber_scaling_finset_sum
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem mul_log_le_pow_of_le (E : BlowupSequenceOpenCover L) {m r q : ℕ} (h : E.RelativeDifferentialPointData m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_11658 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have h_le_3273 : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have h_le_4649 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.five_le_of_matrix_bound; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ h_le_4649
        _ ≤ E.top := h'
    · exact h'.le
  have h_monic_15 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_le_3273
    simpa [BlowupSequenceOpenCover.top, BlowupSequenceOpenCover.P] using h0
  have h2 := Real.log_le_log h_monic_15 h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_loc_9480 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_loc_3635 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.preserves_product_and_polynomial := by exact_mod_cast E.first_index_le
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.relation_term_weight, E.canonical_order_change_frame]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.inv_sq_pos.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.exp_le_pow_mul_exp
  have h_loc_11775 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 h_loc_11775 h_loc_9480 (by positivity)

theorem card_sq_le_scale (E : BlowupSequenceOpenCover L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.five_le_of_matrix_bound
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

end ArithmeticMeasure_8

theorem bounded_coordinate_image : ∃ κ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    E.ultrafilter_bounded (coordinate_image F) ∧ isi_100 (coordinate_image F) ≤ E.Z ^ κ ∧ bou_100 (fun ω (j : Fin F.S.r) => IntegralMatrixRealization F j ω) (coordinate_image F) := by
  obtain ⟨c, hc⟩ := ExtendedRiemannHypothesis_1.AdelicMeasure.joint_coordinate_measure (L := L) 8
  refine ⟨8, c, fun E hE F => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.index_le_scale
  have hfr : siegel_uniformization_1 (exi_114 (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    Local_1.ResidueConfigurations_1.Frame.uniformization_of_basis_images F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := uniform_pair_iff.1 hfr
  have hX' : ∀ j : Fin F.S.r, siegel_uniformization_1 (F.X.X' j) := fun j => (joint_iff_marginals_and_independence.1 hXs).1 j
  have h_diff_52 : ∀ j : Fin F.S.r, siegel_uniformization_1 (IntegralMatrixRealization F j) := by
    intro j
    have hij : Ari_102.PrimeLocalAnalysis.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (Ari_102.PrimeLocalAnalysis.Indep.finite_polynomial_system_estimate (hX' j) hij
      fun u => Equiv.subRight (Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (u j))).1
  have h_loc_1851 : 0 < E.g.β * E.Z := mul_pos E.g.beta_condition (by linarith)
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ h_loc_1851.le
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
    rw [Real.coe_toNNReal']; exact max_le (F.sigma_le_beta_mul_z j) h_loc_1851.le
  have mem_base_of_mem_dvr_localizations : ∀ j : Fin F.S.r, (E.A)⁻¹ * (F.σ j).toNNReal ≤ 1 := by
    intro j
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_inv, hA, NNReal.coe_one,
      inv_mul_le_iff₀ h_loc_1851, mul_one]
    exact hσ j
  have hw : coordinate_image F = prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r =>
      ((E.A)⁻¹ * (F.σ j).toNNReal) • witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j) := by
    show (E.A)⁻¹ • weight_sequence_function F = _
    unfold weight_sequence_function
    rw [PrimeLocalAnalysis.smul_finset_sum_character]
    congr 1
    funext j
    rw [smul_smul]
  have exh_100 : ∀ j : Fin F.S.r, Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N j))) ≤ E.Z ^ 8 := by
    intro j
    have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
    have hl := ArithmeticMeasure_8.mul_log_le_pow_of_le E (F.side j hj) hN1
    have hcd : (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
      simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
    have hlo_200 : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have h_le_210 : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ map_zeta_ratio
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right int_109 (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    rw [hcd, Real.log_pow]
    calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
          mul_le_mul (ArithmeticMeasure_8.card_sq_le_scale E) hl hlo_200 (by linarith)
      _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
      _ = E.Z ^ 8 := by ring
  have hF : ∀ j : Fin F.S.r, isi_100 (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) ≤ E.Z ^ 4 := by
    intro j
    have h2 : isi_100 (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [size_sq_eq_log_card E _ (h_diff_52 j), show (E.Z ^ 4) ^ 2 = E.Z ^ 8 by ring]
      exact exh_100 j
    exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) (by norm_num)).1 h2
  refine ⟨?_, ?_, ?_⟩
  · have hT := hc E hE (ν := Empty) (μ := Fin F.S.r) 0 (fun i => i.elim) (fun _ => 1)
      (fun i => i.elim) (fun j => mem_of_coordinate_extension E.w.D (F.S.N j)) (fun j => IntegralMatrixRealization F j) (fun _ => 0)
      (fun j => (E.A)⁻¹ * (F.σ j).toNNReal)
      (by rw [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by rw [Fintype.card_fin]; exact h_linIndep_34.trans (le_self_pow₀ map_zeta_ratio (by norm_num)))
      (fun i => i.elim) (fun i => i.elim) h_diff_52 exh_100 (fun i => i.elim) mem_base_of_mem_dvr_localizations
    rw [hw]
    simpa only [Finset.univ_eq_empty, sum_character_empty, zero_box_add_1] using hT
  · rw [hw]
    refine (ArithmeticMeasure_8.norm_finset_sum_le_1 E _ _).trans ?_
    calc ∑ j : Fin F.S.r, isi_100 (((E.A)⁻¹ * (F.σ j).toNNReal) • witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j))
          ≤ ∑ _j : Fin F.S.r, E.Z ^ 4 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [gauss_valuation_smul]
          calc _ ≤ 1 * E.Z ^ 4 :=
                mul_le_mul (by exact_mod_cast mem_base_of_mem_dvr_localizations j) (hF j) (matrix_norm_nonneg _) zero_le_one
            _ = E.Z ^ 4 := one_mul _
      _ = F.S.r * E.Z ^ 4 := by simp
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right h_linIndep_34 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
  · rw [hw]
    refine com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.bounded_parameter_set_family E.w Finset.univ fun j _ => ?_
    have h0 : bou_100 (fun ω (i : Fin F.S.r) => IntegralMatrixRealization F i ω) (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) :=
      (bounded_parameter_set_of_loc (h_diff_52 j).1).mono fun ω ω' h => congrFun h j
    intro g hg
    rw [smul_comm, h0 g hg]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7.GaloisMeasure_8

end
