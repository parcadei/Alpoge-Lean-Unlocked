module

public import P.IntegralMatrixRealization_M20465
public import P.UniformizationOfEncodingBounds_M69489
public import P.WeightSequenceBounds_M17198
public import P.MatrixFamilyPairingComm_M10674
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinsetSumMemCone_M52545

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.AdditiveHaar
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MultiplicativeHaar

variable {E : BlowupSequenceOpenCover L}

theorem uniformization_weighted_bound (x y : E.w.W.M.F) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := dist_translate_scaled_sum x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem dist_fold_add_le_length_mul (M : ℝ) : ∀ l : List E.w.W.M.F, (∀ x ∈ l, isi_100 x ≤ M) →
    isi_100 (l.foldr (· ⊞₂ ·) 0) ≤ l.length * M
  | [], _ => by
    show dist (0 : E.w.W.M.F) 0 ≤ ((0 : ℕ) : ℝ) * M
    simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := dist_fold_add_le_length_mul M l (fun y hy => h y (by simp [hy]))
    have h3 := uniformization_weighted_bound (E := E) x (l.foldr (· ⊞₂ ·) 0)
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem norm_finset_sum_le_1 {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) (M : ℝ) (h : ∀ i ∈ s, isi_100 (u i) ≤ M) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ s.card * M := by
  have h1 := dist_fold_add_le_length_mul (E := E) M (s.toList.map u) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (Finset.mem_toList.1 hi))
  rw [List.length_map, Finset.length_toList] at h1
  exact h1

theorem uniform_initial_coordinate (F : E.WeightSequenceData) : siegel_uniformization_1 (F.X.X 0) := by
  have h := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
  have h1 := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.snd h)
  exact (joint_iff_marginals_and_independence.1 h1).1 ⟨0, by omega⟩

theorem gluing_trace_uniformization (F : E.WeightSequenceData) : siegel_uniformization_1 fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j) := by
  have h := F.X.uniformization_of_basis_images F.S.r le_rfl
  let e : ((i : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → mem_of_coordinate_extension E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) ≃
      ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N j) × mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → mem_of_coordinate_extension E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : siegel_uniformization_1 (exi_114 (fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h e
  exact siegel_uniformization_1.exists_level_three_translate h2

theorem log_card_coordinate_extension_le (E : BlowupSequenceOpenCover L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) :
    Real.log (Fintype.card (mem_of_coordinate_extension E.w.D q)) ≤ E.Z ^ 8 := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (mem_of_coordinate_extension E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
  have h_loc_11658 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have h_le_110 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_loc_18785 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ map_zeta_ratio
    linarith
  have h_loc_13896 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [BlowupSequenceOpenCover.top]
  have hqt : (q : ℝ) ≤ ((E.top : ℕ) : ℝ) := by exact_mod_cast hq
  have hlq : Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := by
    rw [← Real.log_pow, ← h_loc_13896]; exact Real.log_le_log tan_101 hqt
  rw [hcard, Real.log_pow]
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlq has_matrix_derivative_at_ratio
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) := by ring
    _ ≤ 2 * E.Z ^ 5 * E.Z :=
        mul_le_mul hceil (h_loc_18785.trans h_loc_24871) (mul_nonneg has_matrix_derivative_at_ratio h_le_110) (by positivity)
    _ ≤ E.Z ^ 2 * E.Z ^ 5 * E.Z := by gcongr
    _ = E.Z ^ 8 := by ring

theorem valuation_matrix_le_sqrt (E : BlowupSequenceOpenCover L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) (V : characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (hV : siegel_uniformization_1 V) : isi_100 (witt_lift_matrix_condition E.w.W V) ≤ E.Z ^ 4 := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h := BlowupSequenceOpenCover.size_sq_eq_log_card E V hV
  have h2 : isi_100 (witt_lift_matrix_condition E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
    rw [h, ← pow_mul]; exact log_card_coordinate_extension_le E q hq
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2

theorem normalized_sum_local_integral (E : BlowupSequenceOpenCover L) (F : E.WeightSequenceData) (q : Fin F.S.r → ℕ) [∀ j, NeZero (q j)]
    (hq : ∀ j, q j ≤ E.top) (V : ∀ j, characteristic_locus → mem_of_coordinate_extension E.w.D (q j)) (hV : ∀ j, siegel_uniformization_1 (V j)) :
    isi_100 (E.A⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (V j)) ≤ E.Z ^ 5 := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have h_ne_zero_861 : E.A ≠ 0 := by
    unfold BlowupSequenceOpenCover.A; exact (Real.toNNReal_pos.2 (mul_pos h_ne_zero_1056 h_diff)).ne'
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.index_le_scale
  rw [com_125.smul_finset_sum_character]
  have h_loc_5629 : ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      isi_100 (E.A⁻¹ • ((F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (V j))) ≤ E.Z ^ 4 := by
    intro j _
    have hle : (F.σ j).toNNReal ≤ E.A := by
      unfold BlowupSequenceOpenCover.A; exact Real.toNNReal_le_toNNReal (F.sigma_le_beta_mul_z j)
    have h1 : E.A⁻¹ * (F.σ j).toNNReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (inv_mul_cancel₀ h_ne_zero_861).le
    have h_loc_21736 : ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [smul_smul, MetricCone.gauss_valuation_smul]
    have hF := valuation_matrix_le_sqrt E (q j) (hq j) (V j) (hV j)
    calc ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) * isi_100 (witt_lift_matrix_condition E.w.W (V j)) ≤ 1 * E.Z ^ 4 :=
          mul_le_mul h_loc_21736 hF dist_nonneg zero_le_one
      _ = E.Z ^ 4 := one_mul _
  have h := norm_finset_sum_le_1 Finset.univ _ (E.Z ^ 4) h_loc_5629
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc _ ≤ (F.S.r : ℝ) * E.Z ^ 4 := h
    _ ≤ E.Z * E.Z ^ 4 := by gcongr
    _ = E.Z ^ 5 := by ring

end MultiplicativeHaar

open MultiplicativeHaar in
theorem exists_uniform_weight_power_bound : ∃ κ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    isi_100 F.B ≤ E.Z ^ κ ∧
      isi_100 (E.residue_family_element (fun j : Fin F.S.r => F.e j) (fun _ => F.S.nilpotent_period_map_det_norm_criterion) (fun j ω => F.X.U ω j) ⊞₂
        E.A⁻¹ • ArithmeticDistribution.weight_sequence_function F) ≤ E.Z ^ κ ∧
      isi_100 (E.A⁻¹ • ArithmeticDistribution.weight_sequence_element_1 F) ≤ E.Z ^ κ := by
  obtain ⟨c₂, h₂⟩ := BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  obtain ⟨c₃, h₃⟩ := BlowupSequenceOpenCover.exists_uniform_index_card_bound (L := L) 1
  refine ⟨10, c₂ + c₃, ?_⟩
  intro E hE F
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.index_le_scale
  have h_le_5373 := gluing_trace_uniformization F
  have h_loc_24473 : ∀ i : Fin F.S.r, siegel_uniformization_1 fun ω => (IntegralMatrixRealization F i ω, F.X.U ω i) := fun i => (joint_iff_marginals_and_independence.1 h_le_5373).1 i
  have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_loc_9300 : ∀ j, j ≤ F.r → F.S.N j ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · exact (Nat.le_mul_of_pos_right _ h_le_6670).trans h
    · exact h.le
  have h_le_2742 : F.S.nilpotent_period_map_det_norm_criterion ≤ E.top :=
    ((Nat.le_mul_of_pos_left _ h_le_6670).trans F.root_submonoid_le).trans (h_loc_9300 F.r le_rfl)
  have h_le_4131 : E.Z ≤ E.Z ^ 10 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have h_le_6563 : E.Z ^ 5 ≤ E.Z ^ 10 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.frame_vanishing_and_independence F.v) (F.X.X 0) F.exists_uniform_encoding_bounds (uniform_initial_coordinate F)
  have hnB : isi_100 F.B ≤ E.Z := (pow_le_pow_iff_left₀ dist_nonneg h_diff.le two_ne_zero).1 hB
  have hS := h₃ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun _ => F.S.nilpotent_period_map_det_norm_criterion)
    (fun j ω => F.X.U ω j) (by rw [Fintype.card_fin, pow_one]; exact h_linIndep_34)
    (fun j => ⟨F.one_le_m.trans F.nat_abs_le_level_bound, F.index_le_scale_size, F.index_le_scale, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j, F.small_range_sequence⟩)
    (fun j => siegel_uniformization_1.snd (h_loc_24473 j))
  have h_mem_1241 : isi_100 (E.A⁻¹ • ArithmeticDistribution.weight_sequence_function F) ≤ E.Z ^ 5 :=
    normalized_sum_local_integral E F (fun j => F.S.N j)
      (fun j => h_loc_9300 j (by have := j.isLt; have := F.r_eq; omega)) (IntegralMatrixRealization F) (fun j => siegel_uniformization_1.exists_level_three_translate (h_loc_24473 j))
  have h_loc_15684 : isi_100 (E.A⁻¹ • ArithmeticDistribution.weight_sequence_element_1 F) ≤ E.Z ^ 5 :=
    normalized_sum_local_integral E F (fun _ => F.S.nilpotent_period_map_det_norm_criterion) (fun _ => h_le_2742) (fun j ω => F.X.U ω j)
      (fun j => siegel_uniformization_1.snd (h_loc_24473 j))
  refine ⟨hnB.trans h_le_4131, ?_, h_loc_15684.trans h_le_6563⟩
  have h := uniformization_weighted_bound (E := E) (E.residue_family_element (fun j : Fin F.S.r => F.e j) (fun _ => F.S.nilpotent_period_map_det_norm_criterion) (fun j ω => F.X.U ω j))
    (E.A⁻¹ • ArithmeticDistribution.weight_sequence_function F)
  have h_loc_10886 : E.Z ^ (1 + 1) ≤ E.Z ^ 5 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
  have h2 : (2 : ℝ) ≤ E.Z ^ 5 := by linarith [le_self_pow₀ map_zeta_ratio (by norm_num : (5 : ℕ) ≠ 0)]
  have abv_100 : 2 * E.Z ^ 5 ≤ E.Z ^ 10 := by
    calc 2 * E.Z ^ 5 ≤ E.Z ^ 5 * E.Z ^ 5 := by gcongr
      _ = E.Z ^ 10 := by ring
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.AdditiveHaar

end
