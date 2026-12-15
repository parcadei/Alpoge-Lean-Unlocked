module

public import P.SmallRangeSequence_M22798
public import P.DistLeOfRareResidueError_M97387
public import P.BilinearFormLowerBound_M42036
public import P.FieldRangeLeOfRatiosGenerate_M73694
public import P.EllipticRelationDescent_M53885
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem kernel_projector_zero (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) : exi_148 (0 : w.W.M.F) = 0 := by
  refine (mem_polar_cone_iff_pairing_eq_zero (0 : w.W.M.F)).1 fun p _ => ?_
  simp [matrix_family_bilinear_form, isi_100, dist_comm]

theorem exp_nine_lt_ten_pow_four : Real.exp 9 < 10 ^ 4 := by
  have h := Real.exp_one_lt_d9
  have h_loc_102 : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h_loc_102]
  calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
    _ < 10 ^ 4 := by norm_num

theorem uniform_residue_dimension_estimate (hc : 1 ≤ c) (nor_101 : 2 ≤ c) {m q : ℕ} [NeZero q] {a : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (ta : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) (hX : siegel_uniformization_1 X) (hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T)
    (y : w.W.M.F) (hy : dist y (R.pow_100 a q X) ≤ sc.e / sc.T ^ 2) :
    isi_100 y ≤ sc.T / 2 ∧ isi_100 (exi_148 y) ≤ 10 * (sc.e * sc.T ^ 2) := by
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have he0 := sc.ramification_index_pos
  have polynomial_relation_iff : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have hx2 := R.power_basis_different_norm_bound hc nor_101 ta hq hX
  have hxn : 0 ≤ isi_100 (R.pow_100 a q X) := dist_nonneg
  have hx : isi_100 (R.pow_100 a q X) ≤ 0.48 * sc.T := by
    by_contra hh
    push_neg at hh
    nlinarith
  have h_loc_16003 : isi_100 y ≤ dist y (R.pow_100 a q X) + isi_100 (R.pow_100 a q X) := dist_triangle _ _ _
  have hp0 : exi_148 (R.pow_100 a q X) = 0 := (mem_polar_cone_iff_pairing_eq_zero _).1 (R.preserved_under_nonneg_shift X ta hq hX)
  have hp := ModularMeasures.projector_value_le_add_dist y (R.pow_100 a q X)
  rw [hp0] at hp
  have hz : isi_100 (0 : w.W.M.F) = 0 := dist_self _
  have he1 : sc.e ≤ 0.01 := sc.linear_count_le_log_cube.trans (by rw [div_le_iff₀ adj_101]; linarith)
  have h_loc_9387 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he0.le polynomial_relation_iff
  have h_le_7977 : sc.e ≤ sc.e * sc.T ^ 2 := le_mul_of_one_le_right he0.le polynomial_relation_iff
  constructor
  · linarith
  · linarith

theorem power_basis_projection_eq_zero {m q : ℕ} [NeZero q] {b : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension w.D q} (tb : SublatticeShiftAndTailConditions w sc c B m b)
    (hq : SmallRangeSequence w sc m q) (hX : siegel_uniformization_1 X) : (R.pow_100 b q X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have ht := (R.parameter_estimate m (fun _ : Unit => b) (fun _ => q) (fun _ => X) (fun _ => 1) (by simpa using hT)
    (fun _ => tb) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)).1
  rwa [PrimeIndexedMeasures.sum_character_eq_single (Finset.mem_univ ()) (fun j _ hj => absurd (Subsingleton.elim j ()) hj), one_smul] at ht

theorem adjusted_galois_weight_sum_bound (hc : 1 ≤ c) (nor_101 : 2 ≤ c) {g : FiniteSetWithZeroAndFinset} {m q : ℕ} [NeZero q] {b : galois_weight_type L}
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hb : galois_weight_type.power_series_evaluation_condition g m b) (tb : SublatticeShiftAndTailConditions w sc c B m b)
    (scale_upper_bound : SublatticeShiftAndTailConditions w sc c B m (LocalIntegration_4.adjust_galois_weight ⟨sc.e, sc.ramification_index_pos.le⟩ b)) (hq : SmallRangeSequence w sc m q) (hX : siegel_uniformization_1 X)
    (hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4) :
    dist (R.pow_100 b q X) (R.pow_100 (LocalIntegration_4.adjust_galois_weight ⟨sc.e, sc.ramification_index_pos.le⟩ b) q X) ≤ 2 * (sc.e * sc.T ^ 2) := by
  have h1 := R.equivariant_weight_comparison hc nor_101 tb scale_upper_bound hq hX
  have h2 := LocalIntegration_4.adjusted_galois_pairing_le hb (ε := ⟨sc.e, sc.ramification_index_pos.le⟩) sc.ramification_index_pos
  have h3 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (((⟨sc.e, sc.ramification_index_pos.le⟩ : ℝ≥0) : ℝ)) ^ 2 * (g.K * g.η) ≤
      (sc.e * sc.T ^ 2) ^ 2 := by
    show (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η) ≤ (sc.e * sc.T ^ 2) ^ 2
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η)
        = sc.e ^ 2 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η)) := by ring
      _ ≤ sc.e ^ 2 * sc.T ^ 4 := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (sc.e * sc.T ^ 2) ^ 2 := by ring
  have he0 := sc.ramification_index_pos
  have h4 : √(galois_weight_pairing_1 m b (LocalIntegration_4.adjust_galois_weight ⟨sc.e, sc.ramification_index_pos.le⟩ b)) ≤ sc.e * sc.T ^ 2 := by
    calc √(galois_weight_pairing_1 m b (LocalIntegration_4.adjust_galois_weight ⟨sc.e, sc.ramification_index_pos.le⟩ b)) ≤ √((sc.e * sc.T ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans h3)
      _ = sc.e * sc.T ^ 2 := Real.sqrt_sq (by positivity)
  linarith

theorem mesh_ultrascale_bounds (g : FiniteSetWithZeroAndFinset) (hc : 1 ≤ c) (hY : sc.lo ≤ sc.Y) (hg : w.ball_scale_condition c sc g) {m₀ q₀ : ℕ}
    (hA₀ : SmallRangeSequence w sc m₀ q₀) :
    (g.K : ℝ) ≤ sc.T ∧ (g.K : ℝ) * g.η ≤ sc.T ∧ (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T ∧
      (sc.n : ℝ) ≤ sc.T ∧ 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨⟨⟨-, -⟩, hK, h_loc_12435, h_loc_22088, h_le_6179, -, -, -, -⟩, -⟩ := hg
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hlo : sc.T ^ (c * (c + 1)) ≤ sc.lo := by
    have h1 : (sc.T ^ c * sc.T) ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_loc_22088 adj_101.le) c
    have h2 : (sc.T ^ c * sc.T) ^ c = sc.T ^ (c * (c + 1)) := by
      rw [← pow_succ, ← pow_mul, mul_comm]
    linarith
  have h_le_1780 : 1 ≤ sc.lo := le_trans (one_le_pow₀ (by linarith)) hlo
  have hle_130 : 0 < sc.lo := by linarith
  have h_loc_3903 : 9 ≤ 2 * Real.log sc.T := by
    have h1 : Real.exp 9 ≤ sc.T ^ 2 := by nlinarith [exp_nine_lt_ten_pow_four]
    have h2 := Real.log_le_log (Real.exp_pos 9) h1
    rw [Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hcc : (2 : ℝ) ≤ c * (c + 1) := by nlinarith
  have h_le_5574 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.lo := by
    have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_le_5037 : 0 ≤ Real.log sc.T := by linarith
  have h_le_2832 : 9 ≤ c * (c + 1) * Real.log sc.T := by nlinarith
  have h_loc_3706 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.Y := h_le_5574.trans (Real.log_le_log hle_130 hY)
  have hn : (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T :=
    (mul_le_mul_of_nonneg_left h_loc_3706 (Nat.cast_nonneg _)).trans sc.log_bound_eq
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_le_4595 : (sc.n : ℝ) ≤ sc.T := by nlinarith
  have h_loc_9287 : (g.K : ℝ) * g.η ≤ sc.T := by
    have := Real.log_le_log (Real.exp_pos _) h_loc_12435
    rw [Real.log_exp] at this
    linarith [Real.log_le_sub_one_of_pos adj_101]
  have hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := hA₀
    have h_le_6454 : 1 ≤ sc.Y ^ m₀ := one_le_pow₀ (by linarith)
    have hq : sc.lo ≤ (q₀ : ℝ) := by nlinarith
    have hlq : 9 ≤ Real.log q₀ := by
      have := Real.log_le_log hle_130 hq
      linarith
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  exact ⟨hK, h_loc_9287, hn, h_le_4595, hd⟩

theorem exists_bounded_quotient_family (g : FiniteSetWithZeroAndFinset) (hc : 1 ≤ c) (nor_101 : 2 ≤ c) (he : (sc.T ^ c)⁻¹ ≤ sc.e) (hY : sc.lo ≤ sc.Y) (hg : w.ball_scale_condition c sc g) (hB : g.β * sc.T ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → w.W.M.F × w.W.M.F), (Fintype.card ι : ℝ) ≤ Real.exp (sc.T ^ 4) ∧
      (∀ i, w.IsRat (ℓ i).1 sc.G sc.G ∧ w.IsRat (ℓ i).2 sc.G sc.G ∧ isi_100 (ℓ i).1 ≤ sc.T / 2 ∧ isi_100 (ℓ i).2 ≤ sc.T / 2 ∧
        isi_100 (exi_148 (ℓ i).1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ isi_100 (exi_148 (ℓ i).2) ≤ 10 * (sc.e * sc.T ^ 2)) ∧
      ∀ (m q : ℕ) [NeZero q] (a a' : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension w.D q), 1 ≤ m → m ≤ sc.n → galois_weight_type.power_series_evaluation_condition g m a →
        galois_weight_type.power_series_evaluation_condition g m a' → SmallRangeSequence w sc m q → siegel_uniformization_1 X →
        (R.pow_100 a q X, R.pow_100 a' q X) ∈ WeightReflectionOrbit w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
  classical
  by_cases hex : ∃ m q : ℕ, q ≠ 0 ∧ SmallRangeSequence w sc m q
  swap
  · refine ⟨Empty, inferInstance, Empty.elim, by simp; positivity, fun i => i.elim, ?_⟩
    intro m q _ a a' X _ _ _ _ hq _
    exact absurd ⟨m, q, NeZero.ne q, hq⟩ hex
  obtain ⟨m₀, q₀, -, hA₀⟩ := hex
  obtain ⟨hK, h_loc_9287, hn, h_le_4595, hd⟩ := mesh_ultrascale_bounds g hc hY hg hA₀
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have he0 := sc.ramification_index_pos
  have h_loc_19729 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.is_transcendence_basis_sum_elim 1)]
  set ε : ℝ≥0 := ⟨sc.e, sc.ramification_index_pos.le⟩ with hε
  set N : ℕ := ⌊ε⁻¹⌋₊ with h_loc_22791
  have hN : (N : ℝ) ≤ sc.T ^ c := by
    have h1 : (N : ℝ) ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast Nat.floor_le bot_le
    have h2 : ((ε⁻¹ : ℝ≥0) : ℝ) = sc.e⁻¹ := by rw [NNReal.coe_inv]; rfl
    have h3 : sc.e⁻¹ ≤ sc.T ^ c := by
      have := inv_anti₀ (by positivity) he
      rwa [inv_inv] at this
    linarith
  set Q : ℕ := ⌊Real.exp sc.T⌋₊ with hQ
  let C := (L ≃ₐ[ℚ] L) → Fin sc.n → Fin g.K → Fin (N + 1)
  let Spec : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F → Prop := fun i p =>
    w.IsRat p.1 sc.G sc.G ∧ w.IsRat p.2 sc.G sc.G ∧ isi_100 p.1 ≤ sc.T / 2 ∧ isi_100 p.2 ≤ sc.T / 2 ∧
      isi_100 (exi_148 p.1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ isi_100 (exi_148 p.2) ≤ 10 * (sc.e * sc.T ^ 2) ∧
      ∃ (m : ℕ) (a a' : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension w.D ((i.2.2 : ℕ) + 1)), 1 ≤ m ∧ m ≤ sc.n ∧ galois_weight_type.power_series_evaluation_condition g m a ∧
        galois_weight_type.power_series_evaluation_condition g m a' ∧ SmallRangeSequence w sc m ((i.2.2 : ℕ) + 1) ∧ siegel_uniformization_1 X ∧ LocalIntegration_4.exists_bounded_projection_code g sc.n N ε a = i.1 ∧
        LocalIntegration_4.exists_bounded_projection_code g sc.n N ε a' = i.2.1 ∧
        dist p.1 (R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a) ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2 ∧
        dist p.2 (R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a') ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2
  let ℓ : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F := fun i =>
    if h : ∃ p, Spec i p then h.choose else (0, 0)
  have hℓ : ∀ i, (∃ p, Spec i p) → Spec i (ℓ i) := fun i h => by
    simp only [ℓ, dif_pos h]
    exact h.choose_spec
  have polynomial_relation_iff : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have h_loc_18716 : sc.e / sc.T ^ 2 ≤ sc.e * sc.T ^ 2 :=
    (div_le_self he0.le polynomial_relation_iff).trans (le_mul_of_one_le_right he0.le polynomial_relation_iff)
  refine ⟨C × C × Fin (Q + 1), inferInstance, ℓ, ?_, ?_, ?_⟩
  ·
    have hcard : Fintype.card (C × C × Fin (Q + 1)) =
        (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) * (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) *
          (Q + 1) := by
      simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    rw [hcard]
    exact LogExp_4.elliptic_relation_descent hT hc hK (by rw [h_loc_19729]; exact hd) hn hN
  · intro i
    by_cases h : ∃ p, Spec i p
    · obtain ⟨h1, h2, h3, h4, h5, abv_100, -⟩ := hℓ i h
      exact ⟨h1, h2, h3, h4, h5, abv_100⟩
    · have h0 : ℓ i = (0, 0) := by simp only [ℓ, dif_neg h]
      have hz : isi_100 (0 : w.W.M.F) = 0 := dist_self _
      have hr : w.IsRat (0 : w.W.M.F) sc.G sc.G :=
        (Ext.IsRat.exists_bounded_local_ideal_expansion (h := w.toExt)).mono (by linarith [sc.cubic_splitting_bound]) (by linarith [sc.cubic_splitting_bound])
      rw [h0]
      simp only [kernel_projector_zero w, hz]
      exact ⟨hr, hr, by linarith, by linarith, by positivity, by positivity⟩
  · intro m q _ a a' X hm hmn ha ha' hq hX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne q)
    have hk : k < Q + 1 := by
      have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by
        rw [← h_loc_19729]
        exact_mod_cast Fintype.card_pos
      have h0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hl : Real.log ((k + 1 : ℕ) : ℝ) ≤ sc.T := by
        have := hq.2
        nlinarith
      have hle : ((k + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact Real.exp_le_exp.2 hl
      have : k + 1 ≤ Q := Nat.le_floor hle
      omega
    have ta : SublatticeShiftAndTailConditions w sc c B m a := ⟨hm, hmn, g, hg, hB, ha⟩
    have h_loc_5229 : SublatticeShiftAndTailConditions w sc c B m a' := ⟨hm, hmn, g, hg, hB, ha'⟩
    have t0 : SublatticeShiftAndTailConditions w sc c B m (LocalIntegration_4.adjust_galois_weight ε a) := ⟨hm, hmn, g, hg, hB, LocalIntegration_4.adjust_galois_weight_preserves_condition ε ha⟩
    have h_loc_14697 : SublatticeShiftAndTailConditions w sc c B m (LocalIntegration_4.adjust_galois_weight ε a') := ⟨hm, hmn, g, hg, hB, LocalIntegration_4.adjust_galois_weight_preserves_condition ε ha'⟩
    let i : C × C × Fin (Q + 1) := (LocalIntegration_4.exists_bounded_projection_code g sc.n N ε a, LocalIntegration_4.exists_bounded_projection_code g sc.n N ε a', ⟨k, hk⟩)
    have hi : ∃ p, Spec i p := by
      obtain ⟨y, hyr, h_loc_14963⟩ := R.approx X t0 hq hX
      obtain ⟨y', h_loc_5085, h_loc_18424⟩ := R.approx X h_loc_14697 hq hX
      obtain ⟨n1, p1⟩ := R.uniform_residue_dimension_estimate hc nor_101 t0 hq hX hd y h_loc_14963
      obtain ⟨power_growth_estimate_of_le_pow, p2⟩ := R.uniform_residue_dimension_estimate hc nor_101 h_loc_14697 hq hX hd y' h_loc_18424
      exact ⟨(y, y'), hyr, h_loc_5085, n1, power_growth_estimate_of_le_pow, p1, p2, m, a, a', X, hm, hmn, ha, ha', hq, hX, rfl, rfl, h_loc_14963, h_loc_18424⟩
    obtain ⟨-, -, -, -, -, -, m₁, a₁, a₁', X₁, -, hm₁, ha₁, h_arg_1018, -, hX₁, hc₁, h_loc_10947, hd₁, h_loc_2245⟩ := hℓ i hi
    have he₁ : LocalIntegration_4.adjust_galois_weight ε a₁ = LocalIntegration_4.adjust_galois_weight ε a := LocalIntegration_4.projection_code_congruence le_rfl ha₁ ha hm₁ hmn hc₁
    have h_loc_17232 : LocalIntegration_4.adjust_galois_weight ε a₁' = LocalIntegration_4.adjust_galois_weight ε a' :=
      LocalIntegration_4.projection_code_congruence le_rfl h_arg_1018 ha' hm₁ hmn h_loc_10947
    rw [he₁] at hd₁
    rw [h_loc_17232] at h_loc_2245
    obtain ⟨γ, hγ⟩ := conj' hX₁.1 hX.1 (fun x => (hX₁.2 x).trans (hX.2 x).symm)
    have h_cont_63 : γ • R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a) (k + 1) X₁ = R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a) (k + 1) X := by
      rw [R.eqv t0 hq γ X₁ hX₁, hγ]
    have h_loc_13368 : γ • R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a') (k + 1) X₁ = R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a') (k + 1) X := by
      rw [R.eqv h_loc_14697 hq γ X₁ hX₁, hγ]
    have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4 := by
      have h_le_7190 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le
      have h_le_4108 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hmn) h_le_4595
      have h_loc_24193 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
        rw [h_loc_19729]
        linarith
      have h1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T * sc.T * sc.T :=
        mul_le_mul (mul_le_mul h_loc_24193 h_le_4108 (Nat.cast_nonneg _) adj_101.le) h_loc_9287 h_le_7190 (by positivity)
      have h2 : sc.T * sc.T * sc.T ≤ sc.T ^ 4 := by
        have : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc sc.T * sc.T * sc.T = sc.T ^ 3 := by ring
          _ ≤ sc.T ^ 4 := this
      linarith
    have hpos : 0 ≤ sc.e * sc.T ^ 2 := by positivity
    refine ⟨R.power_basis_projection_eq_zero ta hq hX, R.power_basis_projection_eq_zero h_loc_5229 hq hX, i, γ, ?_, ?_⟩
    · calc dist (R.pow_100 a (k + 1) X) (γ • (ℓ i).1)
          ≤ dist (R.pow_100 a (k + 1) X) (R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a) (k + 1) X) +
              dist (R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a) (k + 1) X) (γ • (ℓ i).1) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.adjusted_galois_weight_sum_bound hc nor_101 ha ta t0 hq hX hA
          · rw [← h_cont_63, _root_.dist_smul, dist_comm]
            exact hd₁
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith
    · calc dist (R.pow_100 a' (k + 1) X) (γ • (ℓ i).2)
          ≤ dist (R.pow_100 a' (k + 1) X) (R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a') (k + 1) X) +
              dist (R.pow_100 (LocalIntegration_4.adjust_galois_weight ε a') (k + 1) X) (γ • (ℓ i).2) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.adjusted_galois_weight_sum_bound hc nor_101 ha' h_loc_5229 h_loc_14697 hq hX hA
          · rw [← h_loc_13368, _root_.dist_smul, dist_comm]
            exact h_loc_2245
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
