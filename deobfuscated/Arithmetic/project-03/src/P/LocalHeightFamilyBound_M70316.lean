module
public import P.UniformBoundOfNormalizedScaling_M93748
public import P.ExistsNormalizedChartScaling_M86537
public import P.PolynomialIndexSizeBound_M60432
public import P.PivotChartExponentialBound_M32511
public import P.EllipticRelationDescent_M34673
public import P.ExistsAlgebraicallyClosedLift_M16715

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {Γ : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ}

theorem LocalMarkedLineData.local_height_family_bound (hΓ : polynomial_system_local_height_estimate Γ) (hs : s.SeparatedBasisData) (hb : s.UniformBasisBound b) (hd : d ≤ b)
    {V : LocalHeightFamily hT s d Unit} (hV : V.UniformBasisBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ} (hA : A ≤ b) {c : ℝ} (hc : c ≤ b)
    (h : LocalMarkedLineData V pivot A c (m : ℝ)⁻¹ ()) :
    V.J () < ((jump_1^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  have hG : Num_100 Γ := hΓ.1
  have hH : Num_100 (jump_1^[7] Γ) := hG.prime_power_window_iterate_jump_1 7
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨D, hD⟩ := LocalMarkedLineData.exists_normalized_chart_scaling hG hs hb (fun _ : Unit => h) (Λ := h.filtration_pair_component)
    (fun _ => rfl)
  obtain ⟨h_loc_16015, hdesc, hbase⟩ := hD ()
  obtain ⟨h_mem_1036, h_loc_14439, h_loc_2456⟩ := hdesc.auxiliary_index_card_le hG hb hd hV hA hc rfl
  obtain ⟨_, -, hc'⟩ := LocalMarkedLineData.exists_uniform_marked_line_bound s c
  have h_loc_322 : ∀ l, h.number_field_extension_identity l ∈ h.filtration_pair_component := fun l => Or.inl ⟨l, rfl⟩
  have h_loc_17787 : ∀ v, h.dedekind_extension_identity v ∈ h.filtration_pair_component := fun v => Or.inr ⟨v, rfl⟩
  have h7 : jump_1^[7] Γ b ≤ (jump_1^[7] Γ)^[3] b := hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hj : ∀ {k x}, k ≤ 7 → x ≤ jump_1^[k] Γ b → x ≤ (jump_1^[7] Γ)^[3] b :=
    fun hk hx => (hG.le_jump_iterate_of_le hx hk).trans h7
  have hbb' : b ≤ (jump_1^[7] Γ)^[3] b := hH.le_iterate_of_growth 3 b
  have h_le_4931 : 8 * m ≤ (jump_1^[7] Γ)^[3] b := hH.mat_101 (show 8 ≤ (jump_1^[7] Γ)^[2] b from hH.exists_uniform_auxiliary_threshold (by norm_num)) (hH.hei_100 2 hmb)
  have h3 : jump_1^[3] Γ ((jump_1^[7] Γ)^[3] b) ≤ (jump_1^[7] Γ)^[4] b := hG.le_iterate_jump_succ (by norm_num) le_rfl
  have h5 : jump_1^[5] Γ b ≤ (jump_1^[7] Γ)^[4] b :=
    hH.up (i := 1) (hG.le_iterate_jump_succ (k := 5) (i := 0) (by norm_num) (by rw [Function.iterate_zero_apply])) (by norm_num)
  have h_loc_2275 : jump_1^[3] Γ ((jump_1^[7] Γ)^[3] b) ≤ (jump_1^[7] Γ)^[100] b := hH.up h3 (by norm_num)
  have h_le_5461 : ((jump_1^[3] Γ ((jump_1^[7] Γ)^[3] b) : ℕ) : ℝ) ≤ ((jump_1^[7] Γ)^[100] b : ℕ) := Nat.cast_le.2 h_loc_2275
  have h_loc_9171 : ((jump_1^[5] Γ b : ℕ) : ℝ) * (jump_1^[3] Γ ((jump_1^[7] Γ)^[3] b) : ℕ) ≤ ((jump_1^[7] Γ)^[100] b : ℕ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 (hH.up (hH.mat_101 h5 h3) (by norm_num))
  have hS : 0 ≤ (V.X ()).size := zero_le_one.trans (V.X ()).one_le_prod_max_abs_1
  have h_loc_1336 : (0 : ℝ) < jump_1^[3] Γ ((jump_1^[7] Γ)^[3] b) := by
    exact_mod_cast Nat.zero_lt_of_lt ((hG.prime_power_window_iterate_jump_1 3).weight_lt_of_boundary_bound _)
  have hSK : (V.X ()).size * (jump_1^[3] Γ ((jump_1^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    exact (mul_le_mul_of_nonneg_left h_le_5461 hS).trans ((mul_comm _ _).le.trans hlt)
  have h_loc_2309 : (jump_1^[5] Γ b : ℕ) * (V.X ()).size * (jump_1^[3] Γ ((jump_1^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h_loc_9171 hS).trans hlt
  have hlt' := WeightedThetaTable.uniform_bound_of_normalized_scaling hΓ (hm.trans_le (hmb.trans hbb'))
    (by rw [(V.X ()).finrank_eq]; exact hd.trans hbb') (V.one_le_log_norm_discr_sum ()) (hb.mono hbb')
    (hj (k := 1) (by norm_num) (MarkedLineFamily.elliptic_relation_descent hG hb _))
    ((MarkedLineFamily.uniform_basis_bound_chart hG hb h.filtration_pair_component hA pivot).mono (hj (k := 1) (by norm_num) le_rfl)) h_loc_16015
    ⟨hbase.mono (hj (by norm_num) le_rfl), h_mem_1036.mono h7, fun _ _ => weighted_size_le _, fun _ _ => weighted_size_le _⟩
    (fun f z hz => (h_loc_14439 f z hz).trans h7) (fun f => (h_loc_2456 f).trans h7)
    (fun v => ⟨_, h_loc_17787 v⟩) (fun w => ⟨_, h_loc_322 w.maximalIdeal⟩)
    ((ApproximateRootTranslations.number_field_log_bound_le_size _).trans ((le_div_iff₀ h_loc_1336).2 hSK))
    (fun w z hz => by
      have := (hdesc.finite_place_relation_bound (h_loc_322 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hdesc.pivot_chart_exponential_bound hG hb hc (h_loc_17787 v) z hz).trans
      (Real.exp_le_exp.2 ((le_div_iff₀ h_loc_1336).2 h_loc_2309)))
  have hU := h.dedekind_data_eq
  have hq := h.q_pos
  rw [place_selection_height_of_constant_values hU (r := (((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ))
    (inv_pos.2 (Nat.cast_pos.2 (Nat.mul_pos hU hq)))
    (fun w => (hdesc.finite_place_relation_bound (h_loc_322 w.maximalIdeal)).2) (fun v => (hc' hdesc (h_loc_17787 v)).2)] at hlt'
  have exh_100 : Real.log (((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) + Real.log h.U = -Real.log h.q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (Nat.cast_ne_zero.2 hU.ne') (Nat.cast_ne_zero.2 hq.ne')]
    ring
  rw [exh_100] at hlt'
  have hfr : (1 : ℝ) ≤ finrank ℚ (V.X ()).F := by exact_mod_cast Module.finrank_pos
  have hlq : 0 ≤ Real.log h.q := Real.log_nonneg (by exact_mod_cast hq)
  have h_loc_16152 : (8 * m : ℝ) ≤ (jump_1^[7] Γ)^[3] b := by exact_mod_cast h_le_4931
  have h_loc_23855 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_loc_13515 : V.J () / ((jump_1^[7] Γ)^[3] b : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / 8 := by
    calc V.J () / ((jump_1^[7] Γ)^[3] b : ℕ) ≤ V.J () / (8 * m) :=
          div_le_div_of_nonneg_left (by linarith [V.one_le_log_norm_discr_sum ()]) (by linarith) h_loc_16152
      _ = (m : ℝ)⁻¹ * V.J () / 8 := by ring
  generalize ((jump_1^[7] Γ)^[3] b : ℕ) = B at hlt' h_loc_13515
  linarith only [hlt', h_loc_13515, mul_le_mul_of_nonneg_right hfr hlq, h.local_data_eq_1]

end w_arith.scalar_extension_condition_1
