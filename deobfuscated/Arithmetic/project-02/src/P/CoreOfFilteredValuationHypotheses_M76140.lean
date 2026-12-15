import P.CutOutInWeight_M09808
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module IntermediateField
open scoped NNReal

theorem genus_estimate_of_size_bounds {g k n s h m mem_level_three_of_related : ℝ} (hg : 10 ^ 20 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h) (hm : h + 2 ≤ k * m)
    (hm0 : 0 ≤ m) (hka : mem_level_three_of_related ≤ 20 * h) (hn : 400 * g ≤ n) (hs : s ≤ 399 * g) (hn' : n ≤ 2 * s)
    (H : -(100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n) + (n - s) * m ≤ n * (200 * mem_level_three_of_related / (2 * g - 2))) :
    g ≤ 10 ^ 30 * k := by
  have symmetric_shear_conjugation : 0 < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  have g2 : 2 ≤ g := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have e1 : 200 * mem_level_three_of_related / (2 * g - 2) ≤ 4000 * h / g := div_le_div₀ (by positivity) (by linarith) symmetric_shear_conjugation (by linarith)
  have e2 : n / g ≤ 800 := by rw [div_le_iff₀ symmetric_shear_conjugation]; linarith
  have spe_100 : g * m ≤ n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) := by
    have a1 : g * m ≤ (n - s) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have a2 : n * (200 * mem_level_three_of_related / (2 * g - 2)) ≤ n * (4000 * h / g) := mul_le_mul_of_nonneg_left e1 (by linarith)
    have a3 : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) =
        100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n + n * (4000 * h / g) := by field_simp; ring
    linarith
  have finite_prime_condition_of_max_valuation_diff : g * m ≤ 10 ^ 30 * (h + 2) := by
    have : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) ≤ 800 * (4 * 10 ^ 22 * h + 20100 + 4000 * h) :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    linarith
  have integral_polynomial_hypothesis_of_aux_conditions : g * (h + 2) ≤ 10 ^ 30 * k * (h + 2) := by
    have := mul_le_mul_of_nonneg_left hm symmetric_shear_conjugation.le
    have := mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff hk
    nlinarith
  exact le_of_mul_le_mul_right integral_polynomial_hypothesis_of_aux_conditions (by linarith)

theorem valuation_pos_of_mem_subspace {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : PeriodPairCorrespondence b ν W) {v : V} (wed_100 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, rfl, he⟩ := h
  obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests v wed_100
  rw [he a, pos_iff_ne_zero]
  refine fun hz => h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := hz ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(Valuation.zero_iff b).1 (le_zero_iff.1 this), zero_smul]

theorem core_of_filtered_valuation_hypotheses : valuation_extension_condition_5 := by
  intro cl al bu chart_linear_comp_eq_transition co two twist choose cut conj function_subring_on diag dual h_arg_7649 L Ω F _ _ _ _ _ _ t hb h2 C hg r d₀ d a₀ a hS hσ
  obtain ⟨h0, hka, hV, hint⟩ := co L Ω F t hb h2 C hg r d₀ d a₀ a hS
  obtain ⟨-, -, -, h_loc_15804⟩ := chart_linear_comp_eq_transition L Ω F t hb h2 C
  obtain ⟨h_loc_20622, h1, eva_108⟩ := choose L Ω t hb C.N
  obtain ⟨σ, h_cont_63, hm⟩ := eva_108 fun h => by linarith [h1 h]
  obtain ⟨F', _, _, _, X', j, hj, hg', hR⟩ := twist Ω F C.X σ.toRingEquiv
  obtain ⟨ν', hlo_166, ten_101⟩ := h_arg_7649 L Ω F t hb h2 C σ F' j h_cont_63 hj
  obtain ⟨e, five_dimensional_bracket, uniform_points_of_dehomogenization, hef, normalized_weight_parameter_eq⟩ := dual L Ω F t hb h2 C r d₀ d a₀ a hS
  have hb2 := bu L Ω F t hb h2 C
  have scaled_det_eq_of_mem_span := al.mean L Ω t hb
  have heR : ∀ i, e i ∈ C.X.R 2 0 := fun i => by simpa [Pi.single_apply] using (normalized_weight_parameter_eq (Pi.single i 1)).1
  have T := (hlo_166 2 le_rfl r e five_dimensional_bracket heR hef).1
  obtain ⟨hD, hD0⟩ := diag L Ω t hb C.N σ F F' r _ _ _ e T fun b c i => by
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := normalized_weight_parameter_eq c
    exact (eva_104 i ▸ hint b i _ bracket_quadratic_form_le definable_formula_exists_arrays).trans ((hb2 2 le_rfl).2.2.2.1 b _ bracket_quadratic_form_le).1
  set D := Submodule.span Ω (Set.range fun i => (e i, j.toAddEquiv (e i))) with h_arg_1973
  have h_le_7686 := (conj L Ω t hb C.N σ F F' r _ _ _ e T).1
  have h_le_3096 : D ≤ both Ω j.toAddEquiv e := by
    rw [h_arg_1973, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
  have h_loc_21159 := (al.degree L Ω t hb (F × F') F F).sub _ _ _ (function_subring_on L Ω t hb C.N σ F F' r _ _ _ e T).1 h_le_3096
  have h_loc_9630 : finrank Ω D = r := by
    have : LinearIndependent Ω fun i => (e i, j.toAddEquiv (e i)) := .of_comp (LinearMap.fst Ω F F') five_dimensional_bracket
    rw [h_arg_1973, finrank_span_eq_card this, Fintype.card_fin]
  set g := prime_matrix_condition_of_siegel_geometry Ω F with h_arg_11927
  have h_loc_23712 : (10 : ℝ) ^ 20 ≤ g := by exact_mod_cast hg
  have symmetric_shear_conjugation : (0 : ℝ) < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  obtain ⟨U, hU, hc, h_loc_15485⟩ := (cut L Ω t hb _ _ D h_loc_21159).1 (200 * (2 * 10 ^ 18 * C.N.analytic_growth_of_local_bounds + 1) / g) (1 / g)
    (by positivity) (by positivity) hD0
  have h_le_7004 : 200 * r ≤ 200 * finrank Ω U + g := by
    have e1 : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one symmetric_shear_conjugation]; linarith [show (1 : ℝ) < 10 ^ 20 by norm_num]
    rw [h_loc_9630, div_mul_eq_mul_div, div_le_iff₀ symmetric_shear_conjugation] at hc
    rw [← uniform_points_of_dehomogenization] at hV
    have e2 : (2 * 10 ^ 18 * C.N.analytic_growth_of_local_bounds + 1) * (200 * ((r : ℝ) - finrank Ω U)) ≤ (2 * 10 ^ 18 * C.N.analytic_growth_of_local_bounds + 1) * g := by
      refine le_trans (le_of_eq (by ring)) (hc.trans (mul_le_mul_of_nonneg_right (by linarith) symmetric_shear_conjugation.le))
    have spe_100 := le_of_mul_le_mul_left e2 (by positivity)
    have : (200 : ℝ) * r ≤ 200 * finrank Ω U + g := by linarith
    exact_mod_cast this
  have blo_104 : PairedFrameCondition C.X X' g U := by
    refine ⟨⟨rfl, hg'⟩, ⟨fun ψ => ?_⟩, hU.trans ?_, fun u hu h => ?_⟩
    · obtain ⟨c, hle_103, hc'⟩ := h_cont_63
      refine hc' (hσ σ (j.trans ψ.symm.toRingEquiv) (fun c => ?_) c hle_103)
      simp [hj]
    · rw [h_arg_1973, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨heR i, (hR 2 _).1 (heR i)⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hU hu)
      have : ∀ i, c i = 0 := by
        rcases h with h | h
        · exact Fintype.linearIndependent_iff.1 five_dimensional_bracket c (by simpa [Prod.fst_sum] using h)
        · exact Fintype.linearIndependent_iff.1 h_le_7686 c (by simpa [Prod.snd_sum] using h)
      simp [this]
  have hcard := hS.card
  have hrank := two Ω F F' C.X X' g U blo_104 (g / 100) (by omega) (by omega) (by omega)
  obtain ⟨s, f, hfi, pairing_sub_left, hff, hle, hN⟩ := ten_101 r e U _ five_dimensional_bracket heR hef (hU.trans h_le_3096) h_loc_15485 99
  rw [show (2 : ℤ) * (((99 : ℕ) : ℤ) + 1) = 200 by norm_num] at pairing_sub_left hN
  rw [show 99 + 1 = 100 from rfl] at hle hN
  generalize (U ^ 100 : Submodule Ω (F × F')) = J at hle hN hrank
  have T' := (hlo_166 200 (by norm_num) s f hfi (fun i => pairing_sub_left ▸ Submodule.subset_span ⟨i, rfl⟩) hff).1
  obtain ⟨hPa, -, hP⟩ := function_subring_on L Ω t hb C.N σ F F' s _ _ _ f T'
  obtain ⟨hν, h_loc_11213, -, hcmp, -⟩ := hb2 200 (by norm_num)
  have g1 : (0 : ℝ) < 2 * g - 2 := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have key := hP _ hle (200 * C.mem_level_three_of_related / (2 * g - 2)) fun v wed_100 height_cons_one_le_sum => by
    rw [pairing_sub_left] at wed_100
    have dl := al.degree L Ω t hb F F F
    have m1 : bivariate_polynomial_size (C.hat 200) v ≤ bivariate_polynomial_size (C.ν 200) v := scaled_det_eq_of_mem_span.valuation_extension_condition_77.mono scaled_det_eq_of_mem_span.both (dl.line _ _ v h_loc_11213 wed_100 height_cons_one_le_sum).1
      (dl.line _ _ v hν wed_100 height_cons_one_le_sum).1 fun b => fin_104 (valuation_pos_of_mem_subspace (hν.1 b) wed_100 height_cons_one_le_sum) (hcmp b v wed_100).1
    have dot_product_singleton_words := h_loc_15804 200 (by norm_num) v wed_100 height_cons_one_le_sum
    rw [le_div_iff₀ g1]
    push_cast at dot_product_singleton_words
    nlinarith
  have hbot := hN ⊥ bot_le
  rw [(cut L Ω t hb _ _ _ hPa).2.2.2, finrank_bot] at hbot
  have hs : (s : ℤ) ≤ 399 * g := by
    have e1 : ((200 : ℤ) • C.X.K + 0).finrank_adjoin_le_card_of_galois_labels = 200 * (2 * g - 2) := by rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, cl.algebraic_extension_condition_2]
    have e2 := cl.field_algebra_condition_16 Ω F ((200 : ℤ) • C.X.K + 0) (by rw [e1]; omega)
    have spe_100 : finrank Ω (C.X.R 200 0) = s := by rw [← pairing_sub_left, finrank_span_eq_card hfi, Fintype.card_fin]
    rw [e1, show finrank Ω (galois_double_theta_translate Ω ((200 : ℤ) • C.X.K + 0)) = s from spe_100] at e2
    omega
  have hn' : finrank Ω J ≤ 2 * s := by
    have e1 : both Ω j.toAddEquiv f ≤ .span Ω (Set.range (Sum.elim (fun i => (f i, 0)) fun i => (0, j (f i)))) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx
      obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
      exact (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨Sum.elim c c', by
        simp [Fintype.sum_sum_type, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]⟩
    have := Module.Finite.span_of_finite Ω
      (Set.finite_range (Sum.elim (fun i => ((f i, 0) : F × F')) fun i => (0, j (f i))))
    refine (Submodule.finrank_mono (hle.trans e1)).trans ((finrank_range_le_card _).trans ?_)
    simp [two_mul]
  have hm0 : 0 ≤ mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 C.N σ) := scaled_det_eq_of_mem_span.valuation_extension_condition_77.nonneg _ (h_loc_20622 σ h_cont_63) fun b => by
    unfold extension_weight_1
    split_ifs
    exacts [(scaled_det_eq_of_mem_span.eventually_norm_sub_fderiv_le_second_variable C.N b).1.le, le_rfl]
  have fin := genus_estimate_of_size_bounds (n := finrank Ω J) (s := s) h_loc_23712 (Nat.cast_nonneg _) h0 hm hm0 hka
    (by exact_mod_cast hrank) (by exact_mod_cast hs) (by exact_mod_cast hn') (by
      push_cast at hbot key
      linarith)
  exact_mod_cast fin

end w_arith.IntermediateFieldIndependence_2.Pair
