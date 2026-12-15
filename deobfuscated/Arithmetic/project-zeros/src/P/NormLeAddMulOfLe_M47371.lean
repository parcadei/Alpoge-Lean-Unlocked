module

public import P.LargeScaleUniformEstimate_M53687
public import P.DistNormalizeLeOfZero_M88122
public import P.TranscendentalSecondCoordinate_M31256
public import P.FieldTowerDerivationPropertyOfUniformi_M38292
public import P.BoundedAndZeroSmul_M44795
public import P.MatrixActionMemOfMapsLe_M07785
public import P.BoundedParameterSetOfLoc_M68071
public import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueMeasure_10

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem local_test_le_sum {A : DenseRationalPlaceSystem} {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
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

theorem neg_sum_le_bilinear_form {A : DenseRationalPlaceSystem} {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) (s : ℤ) (x : A.M.F) :
    -((∑ v, isi_100 (D.z v)) * isi_100 x) ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) x := by
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  have h1 := abs_bilinear_form_le_1 (D.exi_107.exi_113 ((s : ℚ), 1)) x
  have h2 := local_test_le_sum D hp
  have h3 := matrix_norm_nonneg x
  have h4 : isi_100 (D.exi_107.exi_113 ((s : ℚ), 1)) * isi_100 x ≤ (∑ v, isi_100 (D.z v)) * isi_100 x :=
    mul_le_mul_of_nonneg_right h2 h3
  have h5 := neg_abs_le (matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) x)
  linarith

theorem norm_le_add_mul_of_le {X : Type*} [MetricSpace X] [MetricCone X] {z y : X} {a : ℝ≥0} {e₀ ε : ℝ}
    (hz : dist z (a • y) ≤ e₀) (hy : isi_100 y ≤ ε) : isi_100 z ≤ e₀ + a * ε := by
  have h1 := PrimeLocalAnalysis.WeightFiltrationSplitting.size_le_dist_add_size z (a • y)
  rw [gauss_valuation_smul] at h1
  have h2 : (a : ℝ) * isi_100 y ≤ a * ε := mul_le_mul_of_nonneg_left hy a.2
  linarith


theorem endpoint_residue_scale_bound {c : ℕ} (hc : 1 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h_le_8075 : FiniteMeasureScaleBounds c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) {Pl h_arg_11590 σ : Type} [Fintype σ] {e : endpoint_order_condition Pl h_arg_11590 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (hC : PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H)
    {lo hi : ℝ} (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) {σ' : ℝ}
    (h_loc_18522 : σ' ≤ lo) (h_loc_15676 : sc.G ^ 3 < (σ' + hi) * sc.G + 3) : ∀ α j μ, st α j μ = 0 := by
  intro α j μ
  by_contra eva_108
  obtain ⟨i, hi', hμ⟩ := hC.supp α j μ eva_108
  obtain ⟨hlo, h_loc_4268⟩ := hs α j μ eva_108
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hβ : sc.T ^ c ≤ g.β := h_le_8075.2.2.2.1
  have h_le_363 : Real.exp (g.K * g.η) ≤ sc.T := h_le_8075.2.2.1
  have pol_110 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
  have h_le_1699 : 1 ≤ g.β := pol_110.trans hβ
  have h_loc_21171 : ((i : ℝ) + 1) ≤ g.K := by
    have h1 := (Finset.mem_Ico.1 hi').2
    have h2 := hC.weight_sequence_bounds
    have : i + 1 ≤ g.K := by omega
    exact_mod_cast this
  have hμB : μ ≤ g.β * sc.T := by
    have h1 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.2
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_loc_21171 g.inv_sq_pos.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T :=
      mul_le_mul_of_nonneg_left (h2.trans h_le_363) g.beta_condition.le
    linarith
  set B := g.β * sc.T with hB
  have h_le_3144 : 100 ≤ B := by nlinarith
  have h_lt_646 : B ≤ sc.G := (le_self_pow₀ (by linarith) (by omega)).trans hG
  have h_le_50 : 100 ≤ sc.G := by linarith
  have hsum : σ' + hi ≤ 3 * sc.G := by linarith
  have h1 : (σ' + hi) * sc.G ≤ 3 * sc.G * sc.G := mul_le_mul_of_nonneg_right hsum (by linarith)
  have h2 : 3 * sc.G * sc.G + 3 ≤ sc.G ^ 3 := by
    have h_le_5658 : 100 * (sc.G * sc.G) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul_of_nonneg_right h_le_50 (mul_nonneg (by linarith) (by linarith))
    have differential_eq : 1 ≤ sc.G * sc.G := by nlinarith
    have : sc.G ^ 3 = sc.G * (sc.G * sc.G) := by ring
    rw [this]
    nlinarith
  linarith

theorem stage_weights_eq_zero {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) (n : ℕ) {st : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α j μ, st α j μ = 0) :
    stage_measure_bound n st = 0 ∧ aggregate_weight e n st = 0 ∧ family_scale_sum e n st = 0 ∧ aggregate_statistic e n st = 0 := by
  have hst : st = fun _ _ _ => 0 := by
    funext α j μ
    exact h α j μ
  subst hst
  simp [stage_measure_bound, aggregate_weight, family_scale_sum, aggregate_statistic, profile_comparison, family_mass, weight_family_integral]

theorem siegel_shift_estimate {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, Inv_100 w (ZMod (Q α)))
    (u : ℤ) (Z : characteristic_locus → Box N) : (box_siegel_family_1 e J u N).Y Z = 0 := by
  have hQ : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
  show Inv_100.evaluate_invariant_family _ Z = 0
  unfold Inv_100.evaluate_invariant_family
  split_ifs with h
  · have h1 : (fun o => (exi_114 h.choose Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
      funext o
      exact Subsingleton.elim _ _
    have hy : (FiniteIndexData.square_corner_bounds_map 1 Prod.fst (FiniteIndexData.exi_108 (fun V : Box Q × Box N => combine_residue_families_1 V.1 V.2) combine_residue_coordinates_spec
        (siegel_family_product e J u))).Y (exi_114 h.choose Z) = 0 := by
      show (FiniteIndexData.exi_108 (fun V : Box Q × Box N => combine_residue_families_1 V.1 V.2) combine_residue_coordinates_spec (siegel_family_product e J u)).Y (exi_114 h.choose Z) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (exi_114 h.choose Z o).1) = 0
      rw [h1, valuation_matrix_const, MetricCone.smul_zero_1, box_zero_eq_top]
      show Inv_100.evaluate_siegel_family J _ = 0
      simp [Inv_100.evaluate_siegel_family, prime_power_fiber_scaling_finset_sum, Finset.univ_eq_empty]
    rw [hy]
    exact WeightFiltrationSplitting.filtration_map_eq_self (FiniteIndexData.bounded_parameter_set_zero_2 Z)
  · rfl

theorem box_observable_entropy_bound (w : com_125.FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Z : characteristic_locus → Box N} (int_109 : siegel_uniformization_1 Z) {Γ : Type} (f : Box N → Γ) {T : ℝ} (adj_101 : 0 ≤ T)
    (hT : Real.log (Fintype.card (Box N)) ≤ T ^ 2) : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o)) ≤ T := by
  have hL : Loc Z := int_109.1
  have h_mem_505 : Loc fun o => f (Z o) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have h_loc_24996 : observable_relation (fun o => f (Z o)) Z := fun o o' h => by simp only [h]
  have h2 := pairing_eq_entropy_of_observable (W := w.A.toNormalizedMeasureAction) hL h_loc_24996
  have h1 := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) h_mem_505
  have h3 := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) hL
  have hcs := abs_bilinear_form_le_1 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o))
  have h_loc_6305 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o)) ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := by
    rcases (matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o))).eq_or_lt with h | h
    · rw [← h]; exact matrix_norm_nonneg _
    · nlinarith [le_abs_self (matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o))),
        matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)]
  have h4 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ^ 2 ≤ T ^ 2 := by rw [h3, int_109.H]; exact hT
  have h5 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ T :=
    (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) adj_101 two_ne_zero).1 h4
  linarith

theorem small_parameter_error_bound_2 {k e₀ σ' hi T x ε₀ b S A : ℝ} (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ')
    (hT : 100 ≤ T) (hε : ε₀ * T = A) (congruent_one_pow : ε₀ ≤ 1) (hx0 : 0 ≤ x) (h_le_1241 : x ≤ ε₀) (hxb : x ≤ b)
    (hlt_200 : 0 ≤ hi) (h_arg_3755 : 4 * hi ≤ k * σ') (hS : S ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    S * x ≤ (k + 1) * e₀ * b + k * σ' * A := by
  have hε0 : 0 ≤ ε₀ := hx0.trans h_le_1241
  have h_loc_7430 : 0 ≤ k * σ' := mul_nonneg hk hσ
  have h1 : S * x ≤ (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x := mul_le_mul_of_nonneg_right hS hx0
  have h2 : (k + 1) * e₀ * x ≤ (k + 1) * e₀ * b := mul_le_mul_of_nonneg_left hxb (by positivity)
  have h3 : k * σ' * ε₀ * x ≤ k * σ' * ε₀ * ε₀ := mul_le_mul_of_nonneg_left h_le_1241 (mul_nonneg h_loc_7430 hε0)
  have h4 : k * σ' * ε₀ * ε₀ ≤ k * σ' * ε₀ := by
    have := mul_le_mul_of_nonneg_left congruent_one_pow (mul_nonneg h_loc_7430 hε0)
    linarith
  have h5 : 100 * ε₀ ≤ A := by rw [← hε]; nlinarith
  have abv_100 : k * σ' * ε₀ ≤ k * σ' * A := by
    have := mul_le_mul_of_nonneg_left (show ε₀ ≤ A by linarith) h_loc_7430
    linarith
  have h7 : hi * T * x ≤ hi * A := by
    rw [← hε]
    have := mul_le_mul_of_nonneg_left h_le_1241 (mul_nonneg hlt_200 (by linarith : (0 : ℝ) ≤ T))
    nlinarith
  have h_loc_9582 : hi * A ≤ k * σ' * A / 4 := by
    have hA : 0 ≤ A := by rw [← hε]; nlinarith
    nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x =
      (k + 1) * e₀ * x + k * σ' * ε₀ * x + hi * T * x := by ring
  nlinarith

theorem exists_measure_scale_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (σ' : ℝ), σ' ≤ lo →
    sc.G ^ 3 < (σ' + hi) * sc.G + 3 → ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z →
      (∀ α j μ, st α j μ = 0) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ≤ c * Θ ^ 2 * √(Fintype.card σ : ℝ)) ∧
      (∀ {Γ : Type} (f : Box N → Γ), isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o)) ≤ sc.T) := by
  obtain ⟨h_loc_21981, hL⟩ := large_scale_uniform_estimate hS (2 * c₁ + 2)
  refine ⟨max h_loc_21981 1, le_max_right _ _, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi Θ h_arg_12993 J σ' h_loc_18522 h_loc_15676 Z h_loc_8499
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : h_loc_21981 ≤ c := (le_max_left _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have house_zero_2 := endpoint_residue_scale_bound hc1 h_le_8075 hG hC hs hhi h_loc_18522 h_loc_15676
  have hsq := (stage_weights_eq_zero e sc.n house_zero_2).1
  have congruent_one_pow : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hε : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro u hu
    have h2 := (hL c hc0 w sc g h_le_8075 hG e st m l L q₀ N Q H hC J u hu).2.1 Z h_loc_8499
    rw [hsq, sub_zero] at h2
    have h3 : isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ^ 2 ≤ ((sc.T ^ (c₁ + 1))⁻¹) ^ 2 := by
      have h4 := (le_abs_self _).trans h2
      rw [inv_pow, ← pow_mul]
      have h5 : (c₁ + 1) * 2 = 2 * c₁ + 2 := by ring
      rw [h5]
      exact h4
    exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 h3
  refine ⟨house_zero_2, hε, ?_, ?_⟩
  · intro u hu
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [siegel_shift_estimate]
      simp
    · obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α))
      have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
      have hQ : sc.T ≤ Q α := by
        have h1 := hC.hundred_le_Q α
        have h2 : sc.T ^ c ≤ (N α : ℝ) * sc.T ^ c := le_mul_of_one_le_left (by positivity) hN1
        linarith
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp 1 ≤ Q α := by
        have := Real.exp_one_lt_d9
        linarith
      have h_le_5806 : 1 ≤ Θ := by
        have h1 : Real.log (Real.exp 1) ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos 1) parabolic_lie_automorphism_exp_of_nilpotent_ad
        rw [Real.log_exp] at h1
        exact h1.trans (h_arg_12993 α)
      have hM1 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hpos)
      have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have h_le_1350 : 1 ≤ Θ ^ 2 := one_le_pow₀ h_le_5806
      have h1 : 1 ≤ (c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcR h_le_1350) hM1
      exact (hε u hu).trans (congruent_one_pow.trans h1)
  · intro Γ f
    refine box_observable_entropy_bound w h_loc_8499 f (by linarith) ?_
    have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
      simp only [ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card]
      push_cast
      rfl
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
    have h_le_6305 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h_le_5243 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
      intro α
      have lie_103 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
      have h1 := hC.hundred_le_Q α
      have h2 : (N α : ℝ) ≤ Q α := by nlinarith
      exact (Real.log_le_log lie_103 h2).trans (hC.pointwise_pos α)
    have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => h_le_5243 α
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hM : (Fintype.card σ : ℝ) ≤ sc.T := by
      have h1 := hC.card_le
      have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith

theorem small_norm_scale_bound {A' : DenseRationalPlaceSystem} {n : ℕ} (D : weighted_atlas_transform.Data_1 A'.M n) (s : ℤ) (y : A'.M.F) {k e₀ σ' hi T ε₀ b A : ℝ}
    (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ') (hT : 100 ≤ T) (hε : ε₀ * T = A) (congruent_one_pow : ε₀ ≤ 1)
    (h_le_1241 : isi_100 y ≤ ε₀) (hxb : isi_100 y ≤ b) (hlt_200 : 0 ≤ hi) (h_arg_3755 : 4 * hi ≤ k * σ')
    (hS : ∑ v, isi_100 (D.z v) ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    -((k + 1) * e₀ * b + k * σ' * A) ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) y := by
  have h1 := small_parameter_error_bound_2 hk he₀ hσ hT hε congruent_one_pow (matrix_norm_nonneg y) h_le_1241 hxb hlt_200 h_arg_3755 hS
  have h2 := neg_sum_le_bilinear_form D s y
  linarith

theorem inv_pow_succ_mul {T : ℝ} (hT : 0 < T) (c₁ : ℕ) : (T ^ (c₁ + 1))⁻¹ * T = (T ^ c₁)⁻¹ := by
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]

end ExtendedRiemannHypothesis_1.ResidueMeasure_10
