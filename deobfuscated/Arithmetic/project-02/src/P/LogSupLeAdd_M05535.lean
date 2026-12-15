import P.ValuativeRankOneBounds_M01964

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

theorem log_sup_le_add {s : ℕ} (x y : Fin s → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, x i ≤ Real.exp c * max 1 (⨆ j, y j)) :
    Real.log (max 1 (⨆ i, x i)) ≤ Real.log (max 1 (⨆ j, y j)) + c := by
  have hM : 1 ≤ max 1 (⨆ j, y j) := le_max_left _ _
  have first_period_eq : 0 < max 1 (⨆ j, y j) := lt_of_lt_of_le one_pos hM
  have he := Real.one_le_exp hc
  have h1 : 1 ≤ Real.exp c * max 1 (⨆ j, y j) := by nlinarith
  have hle : max 1 (⨆ i, x i) ≤ Real.exp c * max 1 (⨆ j, y j) :=
    max_le h1 (Real.iSup_le h (by linarith))
  calc Real.log (max 1 (⨆ i, x i)) ≤ Real.log (Real.exp c * max 1 (⨆ j, y j)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = _ := by rw [Real.log_mul (Real.exp_pos c).ne' first_period_eq.ne', Real.log_exp]; ring

theorem number_field_absolute_value_bound_40 : norm_extension_condition := by
  intro ValuationDegreeRules prime_measure_space series_evaluation_algebra d s
  obtain ⟨finite_size_condition_1, h_loc_19225, hCB⟩ := series_evaluation_algebra d s
  refine ⟨finite_size_condition_1 + 1, by linarith, ?_⟩
  intro F _ _ _ hd b r u η hη hP hM a
  obtain ⟨S, h_mem_2436, h_arg_5820⟩ := hCB F hd b hP
  obtain ⟨P⟩ := ValuationDegreeRules.finite_place_sum_bound F
  obtain ⟨h_arg_11000, h_arg_4768⟩ := ValuationDegreeRules.abelian_height_galois_bound F P
  have h_le_6253 : 0 ≤ algebraic_dependence_over_tower F := (ValuationDegreeRules.plain F).2.2.2.1
  obtain ⟨E, _, _, _, hFE, int_109⟩ :=
    (ValuationDegreeRules.plain F).2.1 (Finset.univ.image b ∪ Finset.univ.image (u a))
  have h_loc_16184 : ∀ i, GeneratedFunctionAlgebra E (b i) := fun i => int_109 _ (by simp)
  have h_mem_758 : ∀ i, GeneratedFunctionAlgebra E (u a i) := fun i => int_109 _ (by simp)
  obtain ⟨T, hT⟩ := ValuationDegreeRules.ext E
  obtain ⟨pointed_space_comparison⟩ := ValuationDegreeRules.below F E T hFE
  obtain ⟨-, h_arg_9369, h_arg_10433⟩ := ValuationDegreeRules.sum E T (Fin s) (u a) h_mem_758
  obtain ⟨-, exists_finite_nonvanishing_family, h_arg_13864⟩ := ValuationDegreeRules.sum E T (Fin s) b h_loc_16184
  simp only [Ext.lie_word_functional_of_graph_condition] at h_arg_10433 h_arg_13864
  obtain ⟨φ, hφ⟩ : ∃ φ : FinitePlace F → ℝ,
      ∀ l, φ l = P.exists_integral_tuple_nonvanishing l + (↑S : Set (FinitePlace F)).indicator sum_sq_norm_inner_matrix_mul_vec_eq l := ⟨_, fun l => rfl⟩
  have h_le_3880 : ∀ l, 0 ≤ P.exists_integral_tuple_nonvanishing l := by
    intro l
    have hp := P.prime l
    have h_loc_17082 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have h_lt_652 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 h_loc_17082
    have hle : 1 ≤ l (P.π l / P.p l) := by
      rw [map_div₀, le_div_iff₀ h_lt_652, one_mul]; exact P.top l _ (P.lt l)
    exact Real.log_nonneg hle
  have h_le_3487 : ∀ l, 0 ≤ sum_sq_norm_inner_matrix_mul_vec_eq l := fun l =>
    le_trans (Real.log_nonneg (by exact_mod_cast (P.prime l).one_lt.le)) (P.le l)
  have h_le_170 : ∀ l, 0 ≤ φ l := fun l => by
    rw [hφ]; exact add_nonneg (h_le_3880 l) (Set.indicator_nonneg (fun l _ => h_le_3487 l) l)
  have h_finite_60 : (Function.support φ).Finite := by
    apply (h_arg_11000.union S.finite_toSet).subset
    intro l hl
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not, Finset.mem_coe] at hc
    apply hl
    rw [hφ, hc.1, Set.indicator_of_notMem (by simpa using hc.2)]
    simp
  have h_loc_18500 : ∑ᶠ l, φ l ≤ algebraic_dependence_over_tower F + finite_size_condition_1 * (ht b + 1) := by
    rw [finsum_congr hφ, finsum_add_distrib h_arg_11000
      (S.finite_toSet.subset Set.support_indicator_subset), ← finsum_mem_def,
      finsum_mem_coe_finset]
    linarith
  have h_finite_119 : (Function.support fun w => pointed_space_comparison.t w * φ (pointed_space_comparison.fin w)).Finite := by
    refine (h_finite_60.preimage' fun l _ => pointed_space_comparison.fibre l).subset ?_
    intro w hw
    simp only [Set.mem_preimage, Function.mem_support] at hw ⊢
    intro h0
    exact hw (by rw [h0, mul_zero])
  have hinf : ∀ v : InfinitePlace E, Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      Real.log (max 1 (⨆ i, T.inf v (b i))) + η := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    apply log_sup_le_add _ _ η hη
    intro i
    have hs := ((hM.inf σ) a).1 i
    have e1 : T.inf v (u a i) = T.inf v (u a i / b i) * T.inf v (b i) := by
      rw [← AbsoluteValue.map_mul, div_mul_cancel₀ _ (hP.ne i)]
    have hle : T.inf v (b i) ≤ max 1 (⨆ j, T.inf v (b j)) :=
      le_trans (le_ciSup (f := fun j => T.inf v (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    rw [e1, hσ (u a i / b i)]
    calc ‖σ (u a i / b i)‖ * T.inf v (b i) ≤ Real.exp η * T.inf v (b i) :=
          mul_le_mul_of_nonneg_right hs (AbsoluteValue.nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos η).le
  have hfin : ∀ w : FinitePlace E, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      Real.log (max 1 (⨆ i, T.fin w (b i))) + pointed_space_comparison.t w * φ (pointed_space_comparison.fin w) := by
    intro w
    set l := pointed_space_comparison.fin w with hl
    have mem_base_of_mem_dvr_localizations : 1 ≤ pointed_space_comparison.t w := pointed_space_comparison.pos w
    have h_loc_11385 : UniformSectionFrameBounds (T.fin w) l := ⟨hT.fin w, pointed_space_comparison.t w, by linarith, pointed_space_comparison.exists_finite_homogeneous_equations w⟩
    have hp := P.prime l
    have h_loc_17082 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have h_lt_652 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 h_loc_17082
    have h_lt_1246 : l (P.p l) < 1 := P.lt l
    have h_loc_14403 : l (P.π l) = Real.exp (-sum_sq_norm_inner_matrix_mul_vec_eq l) := P.size l
    have uniformizer_ne_zero_1 : P.π l ≠ 0 :=
      NumberField.FinitePlace.pos_iff.1 (by rw [h_loc_14403]; exact Real.exp_pos _)
    have h_loc_2301 : P.exists_integral_tuple_nonvanishing l = Real.log (l (P.π l)) - Real.log (l (P.p l)) := by
      unfold FinitePlaceParameters.exists_integral_tuple_nonvanishing
      rw [map_div₀, Real.log_div (by rw [h_loc_14403]; exact (Real.exp_pos _).ne') h_lt_652.ne']
    have h_loc_13578 : T.fin w (P.p l : base_field) = l (P.p l) ^ pointed_space_comparison.t w := by
      rw [← pointed_space_comparison.exists_finite_homogeneous_equations w, up, map_natCast (algebraMap F base_field)]
    have hM1 : 1 ≤ max 1 (⨆ j, T.fin w (b j)) := le_max_left _ _
    have h_le_6898 : ∀ i, T.fin w (b i) ≤ max 1 (⨆ j, T.fin w (b j)) := fun i =>
      le_trans (le_ciSup (f := fun j => T.fin w (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    by_cases hS : l ∈ S
    · have h_loc_23145 : φ l = P.exists_integral_tuple_nonvanishing l + sum_sq_norm_inner_matrix_mul_vec_eq l := by
        rw [hφ, Set.indicator_of_mem (by simpa using hS)]
      rw [h_loc_23145]
      apply log_sup_le_add _ _ _
        (mul_nonneg (by linarith) (add_nonneg (h_le_3880 l) (h_le_3487 l)))
      intro i
      have h_loc_20222 := hM.fin (T.fin w) (hT.fin w) (P.p l) hp
        (by rw [h_loc_13578]; exact Real.rpow_lt_one h_lt_652.le h_lt_1246 (by linarith))
      have hc := h_loc_20222.coord a i
      rw [AbsoluteValue.map_mul, h_loc_13578] at hc
      have hlo_102 : Real.exp (pointed_space_comparison.t w * (P.exists_integral_tuple_nonvanishing l + sum_sq_norm_inner_matrix_mul_vec_eq l)) * l (P.p l) ^ pointed_space_comparison.t w = 1 := by
        rw [Real.rpow_def_of_pos h_lt_652, ← Real.exp_add, h_loc_2301, h_loc_14403, Real.log_exp, ← Real.exp_zero]
        congr 1
        ring
      calc T.fin w (u a i)
          = Real.exp (pointed_space_comparison.t w * (P.exists_integral_tuple_nonvanishing l + sum_sq_norm_inner_matrix_mul_vec_eq l)) * (l (P.p l) ^ pointed_space_comparison.t w * T.fin w (u a i)) := by
            rw [← mul_assoc, hlo_102, one_mul]
        _ ≤ Real.exp (pointed_space_comparison.t w * (P.exists_integral_tuple_nonvanishing l + sum_sq_norm_inner_matrix_mul_vec_eq l)) * T.fin w (b i) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (h_le_6898 i) (Real.exp_pos _).le
    · have h_loc_23145 : φ l = P.exists_integral_tuple_nonvanishing l := by
        rw [hφ, Set.indicator_of_notMem (by simpa using hS), add_zero]
      rw [h_loc_23145]
      apply log_sup_le_add _ _ _ (mul_nonneg (by linarith) (h_le_3880 l))
      intro i
      have hU := prime_measure_space F P s r b u η (T.fin w) l hP hM h_loc_11385 (h_arg_5820 l hS (T.fin w) h_loc_11385) a i
      rw [pointed_space_comparison.exists_finite_homogeneous_equations w] at hU
      have hpos : 0 < l (P.π l / P.p l) :=
        NumberField.FinitePlace.pos_iff.2 (div_ne_zero uniformizer_ne_zero_1 h_loc_17082)
      have e2 : l (P.π l / P.p l) ^ pointed_space_comparison.t w = Real.exp (pointed_space_comparison.t w * P.exists_integral_tuple_nonvanishing l) := by
        rw [Real.rpow_def_of_pos hpos, FinitePlaceParameters.exists_integral_tuple_nonvanishing, mul_comm]
      calc T.fin w (u a i) ≤ Real.exp (pointed_space_comparison.t w * P.exists_integral_tuple_nonvanishing l) := hU.trans_eq e2
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hM1
  have h_loc_2456 : ∑ v : InfinitePlace E, (v.mult : ℝ) = (finrank ℚ E : ℝ) := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq
  have h_loc_19043 : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      (finrank ℚ E : ℝ) * η +
        ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) := by
    calc _ ≤ ∑ v : InfinitePlace E,
          ((v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) + (v.mult : ℝ) * η) :=
          Finset.sum_le_sum fun v _ => by
            have h1 := hinf v
            have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
            nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h_loc_2456]; ring
  have h_loc_12545 : ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (b i))) + ∑ᶠ w, pointed_space_comparison.t w * φ (pointed_space_comparison.fin w) := by
    rw [← finsum_add_distrib exists_finite_nonvanishing_family h_finite_119]
    exact finsum_le_finsum h_arg_9369 (Function.HasFiniteSupport.fun_add exists_finite_nonvanishing_family h_finite_119) hfin
  have hg0 : 0 ≤ ∑ᶠ w, pointed_space_comparison.t w * φ (pointed_space_comparison.fin w) :=
    finsum_nonneg fun w => mul_nonneg (by linarith [pointed_space_comparison.pos w]) (h_le_170 _)
  have hDF : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have pairing_sub_left := pointed_space_comparison.finite_place_fiber_formula φ h_finite_60
  have h_loc_21563 := mul_le_mul_of_nonneg_left h_loc_18500 hDE.le
  have hg1 : ∑ᶠ w, pointed_space_comparison.t w * φ (pointed_space_comparison.fin w) ≤ (finrank ℚ E : ℝ) * (algebraic_dependence_over_tower F + finite_size_condition_1 * (ht b + 1)) := by
    nlinarith
  have key : (finrank ℚ E : ℝ) * ht (u a) ≤
      (finrank ℚ E : ℝ) * (η + ht b + (algebraic_dependence_over_tower F + finite_size_condition_1 * (ht b + 1))) := by
    nlinarith
  have h2 := le_of_mul_le_mul_left key hDE
  nlinarith [mul_nonneg h_loc_19225 h_le_6253]

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
