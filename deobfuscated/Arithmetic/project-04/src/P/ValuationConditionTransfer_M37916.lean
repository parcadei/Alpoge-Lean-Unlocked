import P.WittFiltrationFinsetProd_M68862
import P.ExplicitInequalities_M91314
import P.ExistsUniformTraceBound_M18476

namespace w_arith.ArithmeticExtensions_1

open MvPolynomial NumberField Height Module AbcStatement_1 V.EffectiveForm_1 HeightTransfer_1

def polynomial_growth_condition_42 (G : ℕ → ℕ) : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M) (q : X.K), Data_1 g B e p → X.Pol_100 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → Alg_102 g (X.x ∘ X.T) q → (∀ i, X.Wei_100 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y →
    Exceptional_1 (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * count_1 B e y + (k + 1) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem valuation_condition_transfer {G₀ G G' : ℕ → ℕ} (le : ∀ b, G₀ b ≤ G b) (hL : Lift G G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G)
    (height_bound_of_error_estimate : polynomial_submodule_integrality_condition.height_comparison_principle G₀) : polynomial_growth_condition_42 G' := by
  intro g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_of_growth i g
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  have hM := hd.1
  have hn := X.independent_germ_family_bound
  let P := complex_coordinate_relation_1.exi_114 X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), complex_coordinate_relation_1.filtration_polynomial_data X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => complex_coordinate_relation_1.filtration_coordinate_of_ne_zero w (X.parameter_coordinate_ne_zero i)
  have size : ∀ b, Alg_102 g (X.x ∘ X.T) (complex_coordinate_relation_1.filtration_polynomial_data X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := complex_coordinate_relation_1.filtration_polynomial_data_eq_coordinate X.one b
    rw [hc _ _ X.one]
    exact hX c
  have analytic_growth_bound_of_local_estimates : ∀ {s}, Bounded_1 g s → Bounded_1 (G^[5] g) (complex_coordinate_relation_1.map_coefficients_of_algebra_compatibility X.x s) := fun h =>
    effective_form_bound_mono (hG.up (hG.lev_100 (up 0) (by simp)) (by norm_num)) (complex_coordinate_relation_1.exists_uniform_eval_bound h)
  have quot : ∀ i, Quo_100 (G^[5] g) (complex_coordinate_relation_1.filtration_polynomial_data X.x X.x) (aeval X.x (p i) * q / X.hilbert_growth_and_card_bound (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : Alg_102 (G (G^[3] g)) X.reconstruction_field.y (aeval X.x (p i) * q / X.hilbert_growth_and_card_bound (X.x ∘ X.T) ^ m) := by
      refine (exists_bihomogeneous_coordinates.2.1 X.reconstruction_field _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, bounded_of_variable_or_constant,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [alg_111 (up 3) hs, alg_111 (up 3) (hX b)]
      · refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_rename_of_le (hd.2.2 i) _) (degree_coeff_bound_variable _)) (bounded_pow_1
          ((bombieri_lang_height_conjecture_holds_1 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => degree_coeff_bound_variable _).2 m))
        refine hG.lev_100 (hG.up (le_trans (by omega) two) (by norm_num)) (hG.mat_101 (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.growth_factor_eq_inv_prod]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have exi_138 : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.weight_lt_of_boundary_bound _).le
    rw [← h₅]
    exact exists_bihomogeneous_coordinates.2.2.2.2.1 X.reconstruction_field _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) exi_138),
      (Fintype.card_fin _).trans_le (le_trans (by omega) exi_138),
      fun b => alg_111 (le_trans (by omega) exi_138) (size b)⟩
      h₄ (P.integral_comparison_eq.ge trivial)
  have h₀ := complex_coordinate_relation_1.jacobian_power_relation_specialization hy
  have h₁ := complex_coordinate_relation_1.period_jacobian_relation hy X.one
  have key := height_bound_of_error_estimate (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => complex_coordinate_relation_1.map_coefficients_of_algebra_compatibility X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact alg_111 (up 5) (size b),
      fun j => analytic_growth_bound_of_local_estimates (hd.2.1 j).2⟩, hG.up (hG.lev_100 (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := complex_coordinate_relation_1.exists_chart_for_parameter_fiber X.one O b hb
      obtain ⟨u, u₁, finite_index_system_data, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at finite_index_system_data, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => analytic_growth_bound_of_local_estimates (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (complex_coordinate_relation_1.map_coefficients_of_algebra_compatibility X.x (p i)) = _ from complex_coordinate_relation_1.aeval_map_coefficients (fun _ h => h) _]
      field_simp)
    F (complex_coordinate_relation_1.filtration_polynomial_data X.x y) (complex_coordinate_relation_1.derivation_minor_specialises hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.apply_le_iterate_succ (hG.lev_100
    (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 5 _))))
  refine key.imp (fun h => exceptional_mono_1 (hL.le ((le _).trans (hG.apply_le_iterate_succ (i := 5) le_rfl)) (by norm_num))
    (by rwa [comp] at h)) fun h => ?_
  have hc : P.projective_height_1 (complex_coordinate_relation_1.filtration_polynomial_data X.x y) = count_1 B e y / d := by
    simp only [Pair.projective_height_1, count_1, P, complex_coordinate_relation_1.aeval_map_coefficients h₀, complex_coordinate_relation_1.exists_lt_filtration_valuation_iff _ X.one h₀ h₁]
    rfl
  simp only [complex_coordinate_relation_1.aeval_map_coefficients h₀] at h
  rw [hc, complex_coordinate_relation_1.log_height_filtration_data h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.mat_101 ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (one_le_one_add_log_discr_1 F))
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * count_1 B e y + (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y +
    d * G₀ (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) ≤ _ by linarith))
  field_simp

theorem small_polynomial_transfer {G G' : ℕ → ℕ} (hL : Lift G G') (height_bound_of_error_estimate : polynomial_growth_condition_42 G) (small : integral_chart_condition G) :
    valuation_condition_on_number_fields_1 G' := by
  intro g M r N m k B e p X q hd hX hm ne hq sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_of_growth i g
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * (g + 1) := ⟨_, rfl⟩
  have j₂ : j ≤ G^[2] g := hj ▸ hG.mat_101 (le_trans (by omega) two) (le_trans (by omega) two)
  have h_le_2310 : j * g ≤ G^[3] g := hG.mat_101 j₂ (up 2)
  have hw : m * j + k * j ≤ G^[3] g := le_trans (by nlinarith) h_le_2310
  have hd' := hd.pow j (up 3) h_le_2310
  obtain ⟨L, q', L₀, L₁, hq', hs, exists_smul_of_nearby⟩ := small (G^[3] g) M r N (m * j) (k * j) B e _ X (q ^ j) hd' (hX.mono (up 3))
    hw ne (pow_ne_zero j hq) fun i => by simpa only [map_pow, mul_pow] using (sec i).pow j
  have four : G (G^[3] g) ≤ G^[4] g := hG.apply_le_iterate_succ le_rfl
  have L₄ := L₁.trans four
  have succ : G^[3] g + 1 ≤ G^[4] g := (hG.weight_lt_of_boundary_bound _).trans_le four
  have key := height_bound_of_error_estimate (G^[5] g) M r N _ _ B e _ X q' (hd'.pow L (hG.up le_rfl (by norm_num))
    (hG.mat_101 L₄ (hG.up le_rfl (by norm_num)))) (hX.mono (up 5))
    (show m * j * L + (k * j + 1) * L ≤ _ from le_trans (by nlinarith) (hG.mat_101 succ L₄)) ne hq'
    (alg_111 (hG.up four (by norm_num)) hs) (fun i => by simpa only [map_pow] using exists_smul_of_nearby i) F y hy
  set d := finrank ℚ F
  have hb : G (G^[5] g + d) ≤ G' (g + d) := hL.le (hG.apply_le_iterate_succ (hG.lev_100
    (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 5 _)))) (by norm_num)
  refine key.imp (exceptional_mono_1 (hL.le (hG.apply_le_iterate_succ (i := 5) le_rfl) (by norm_num))) fun h => ?_
  rw [log_height_aeval_pow, log_height_aeval_pow] at h
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L₀
  have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
  have h_loc_7561 : (j : ℝ) * (1 / (g + 1)) = 2 := by
    rw [hj]
    push_cast
    field_simp
  have hb' : (G (G^[5] g + d) : ℝ) ≤ L * (j * G' (g + d)) := (Nat.cast_le.2 hb).trans
    ((le_mul_of_one_le_left (by positivity) hj₁).trans (le_mul_of_one_le_left (by positivity) hL₁))
  have hc := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (one_le_one_add_log_discr_1 F))
  have ht := mul_le_mul_of_nonneg_right hL₁ (logHeight_nonneg y)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le hL₁)) (one_pos.trans_le hj₁)
  have : (L : ℝ) * (j * ((k + 1 / (g + 1)) * logHeight y)) = (k * j + 2) * L * logHeight y := by
    rw [← h_loc_7561]
    ring
  push_cast
  nlinarith

end w_arith.ArithmeticExtensions_1
