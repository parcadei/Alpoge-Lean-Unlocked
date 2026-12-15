import P.LeExpandedBoundOfLevelLe_M87340

set_option autoImplicit false
namespace PolynomialMethods.AdjointGeneratingTriple.CoordinateSubmodule
open finite_scale_index finite_scale_index.IsHypersurfacePresentation
variable {F G : ℕ → ℕ} {D : IsHypersurfacePresentation} {R B j k : ℕ} {κ : Type}

theorem iterate_eq_mul_ninety_nine (F : ℕ → ℕ) (j : ℕ) : mem_succ_of_bounded_iteration F^[j] = F^[j * 99] := (Function.iterate_mul F j 99).symm
theorem le_iterate_bounded_step (g : GradedFractionGenerators F) (h : j ≤ k) : F^[j] ≤ F^[k] := map_mul_eq_trace_mul g h
theorem le_positive_iterate (g : GradedFractionGenerators F) (h : 0 < k) : F ≤ F^[k] := map_mul_eq_trace_mul g (j := 1) h
theorem valuation_reduction_iterate (g : GradedFractionGenerators F) (h : valuation_reduction_principle F) (p : 0 < k) : valuation_reduction_principle F^[k] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact valuation_reduction_iterate_succ g h k
theorem valuation_iterate_succ (g : GradedFractionGenerators F) {u : _ → κ → ℂ} (h : Val F^[j] D (F B) u) : Val F^[j + 1] D B u :=
  fun B' b y c => h (F B') (g.mono b) y (c.mono (indicator_transform_le_smul g _))
theorem iterate_condition_succ (g : GradedFractionGenerators F) (h : bounded_field_extension_condition F^[j] D (F R)) : bounded_field_extension_condition F^[j + 1] D R := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h (F B) (g.mono b) M (arithmetic_family_mono_3 m (indicator_transform_le_smul g _))
  ⟨Γ, a, k, r, u, ⟨c.sz.1, c.sz.2.1, valuation_iterate_succ g c.sz.2.2⟩, c.exists_valuation_comparison_family, c.sep⟩
theorem effective_bound_of_prime_power_window (g : GradedFractionGenerators F) (b : ℕ) : b + b ≤ F b := by
  have h : (b + 3) ^ 2 ≤ (b + 3) ^ (b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : b + b ≤ (b + 3) ^ 2 := by nlinarith
  exact h2.trans (h.trans ((specializes_of_normalized_monomials b).trans ((stage_bound_mono_1 (by norm_num) b).trans (g.le b))))

theorem finite_field_group_conditions (g : GradedFractionGenerators F) (en : bounded_field_extension_criterion F) (sr : field_extension_bound_of_auxiliary_polynomials F) (padic_valuation_scale : subfield_valuation_hypothesis_1 F) (sp : theta_number_field_differential_condition F) (de : weighted_valuation_extension_condition_2 F) (pow_100 : valuation_reduction_principle F)
    (H : ∀ G, GradedFractionGenerators G → (theta_number_field_differential_condition G → prime_power_valuation_comparison G) ∧ (valuation_reduction_principle G → measure_continuity_condition_5 G) ∧ intermediate_field_valuation_condition_22 G ∧ annihilator_analytic_continuation G ∧ base_change_compatibility_transfer G) (a : ℕ) (e : F^[a] = mem_succ_of_bounded_iteration F) (p : 0 < a)
    (h : (a * 99 + 1) * 99 * 99 * 99 * 99 ≤ k) : square_corner_polynomial_condition F^[k] := by
  have s1 : ∀ D R, HeightGrowthBounds D R → W.valuative_differential_condition D → FilteredSectionBounds F^[a * 99 + 1] D R ∧ bounded_field_extension_condition F^[a * 99 + 1] D R := by
    intro D R s t
    refine ⟨(padic_valuation_scale D R s t).mono (le_positive_iterate g (by omega)) le_rfl, iterate_condition_succ g ?_⟩
    have s' := height_growth_bounds_mono s (indicator_transform_le_smul g R)
    rcases en D R s t with c | ⟨D', ι, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩
    · exact (sr D _ s' t c).mono (le_positive_iterate g (by omega)) le_rfl
    · have em := (H F g).1 sp D' _ (padic_valuation_scale D' _ a1 a2) iterate_two_pow_le_ack
      rw [← e] at em
      have := (H _ (graded_fraction_generators_iterate g p)).2.1 (valuation_reduction_iterate g pow_100 p) D D' ι _ s' a1 t a2 a3 le_one_sub_inv_mul em
      rwa [iterate_eq_mul_ninety_nine] at this
  generalize hb : a * 99 + 1 = b at s1 h
  have pb : 0 < b := by omega
  intro D R s
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (H _ (graded_fraction_generators_iterate g pb)).2.2.1 (de.mono (le_positive_iterate g pb)) (valuation_reduction_iterate g pow_100 pb) s1 D R s
  rw [iterate_eq_mul_ninety_nine] at bracket_quadratic_form_le definable_formula_exists_arrays
  have eva_104 := (H _ (graded_fraction_generators_iterate g (by omega : 0 < b * 99))).2.2.2.1 D R bracket_quadratic_form_le definable_formula_exists_arrays
  rw [iterate_eq_mul_ninety_nine] at eva_104
  have definable_exists_finite_coefficient_data := (H _ (graded_fraction_generators_iterate g (by omega : 0 < b * 99 * 99))).2.2.2.2 D R (bracket_quadratic_form_le.mono (le_iterate_bounded_step g (by omega)) le_rfl) eva_104
  rw [iterate_eq_mul_ninety_nine, iterate_eq_mul_ninety_nine] at definable_exists_finite_coefficient_data
  exact ⟨bracket_quadratic_form_le.mono (le_iterate_bounded_step g (by omega)) le_rfl, definable_exists_finite_coefficient_data.mono (le_iterate_bounded_step g h) le_rfl fun _ _ _ _ u => u⟩

theorem valuation_reduction_of_local_conditions (F : ℕ → ℕ) : polynomial_valuation_lifting F := fun g en sr padic_valuation_scale sp de pow_100 H => by
  rw [iterate_shift_le_ack]
  exact finite_field_group_conditions g en sr padic_valuation_scale sp de pow_100 H 99 rfl (by norm_num) (by norm_num)

theorem auxiliary_polynomial_substitution_1 (g : GradedFractionGenerators F) (s : HeightGrowthBounds D R) (h : BaseChangeCompatibility F D (recursive_degree_bound_1 D) R) :
    ∃ Y : OrthogonalMatrixSplitting D, WeightedIrreducibilityBounds F^[1 + 1] Y R ∧ ∀ M, 0 < M → 3 ∣ M → ‖Y.η M D.y₀‖ = 1 := by
  have exi_138 : 65536 ≤ R := s.1
  have l := indicator_transform_le_smul g R
  obtain ⟨analytic_tensor_entry, add_le_mul_add_div, h_le_4886, -, def_100, curve_point_vanishing_of_fiber_hypotheses, v3⟩ := h R le_rfl 3 1 ⟨by omega, dvd_rfl, by omega⟩ one_pos (by omega)
  have key : ∀ M, ∃ (w r : ℕ) (η : complex_coordinate_condition D.n ℝ → Fin r → ℂ), (M = 3 → w = analytic_tensor_entry) ∧ (0 < M → 3 ∣ M → analytic_tensor_entry ∣ w ∧
      w + r ≤ F (max (F R) M) ∧ recursive_degree_bound_1 D M w η ∧ Val F D (max (F R) M) η) := by
    intro M
    have l' : R ≤ max (F R) M := l.trans (le_max_left _ _)
    by_cases e : M = 3
    · subst e
      exact ⟨analytic_tensor_entry, add_le_mul_add_div, h_le_4886, fun _ => rfl, fun _ _ => ⟨dvd_rfl, def_100.trans (g.mono l'), curve_point_vanishing_of_fiber_hypotheses, v3.mono le_rfl l'⟩⟩
    by_cases m : 0 < M ∧ 3 ∣ M
    · obtain ⟨w, r, η, a⟩ := h _ l' M analytic_tensor_entry ⟨m.1, m.2, le_max_right _ _⟩ curve_point_vanishing_of_fiber_hypotheses.1.2.1
        ((Nat.le_add_right _ _).trans (def_100.trans (le_max_left _ _)))
      exact ⟨w, r, η, fun u => (e u).elim, fun _ _ => a⟩
    · exact ⟨analytic_tensor_entry, add_le_mul_add_div, h_le_4886, fun _ => rfl, fun a b => (m ⟨a, b⟩).elim⟩
  choose w r η shifted_commutator_sandwich_eq_zero mul_106 using key
  refine ⟨⟨w, r, η, fun M a b => ⟨(shifted_commutator_sandwich_eq_zero 3 rfl).symm ▸ (mul_106 M a b).1, (mul_106 M a b).2.2.1.1⟩⟩, fun B b M m => ?_,
    fun M a b => (mul_106 M a b).2.2.1.2⟩
  have u : max (F R) M ≤ F B := max_le (g.mono b) (m.2.2.trans (indicator_transform_le_smul g B))
  obtain ⟨-, x, -, z⟩ := mul_106 M m.1 m.2.1
  exact ⟨x.trans (g.mono u), valuation_iterate_succ (j := 1) g (z.mono le_rfl u)⟩

theorem analytic_growth_of_local_bounds (g : GradedFractionGenerators F) (cn : analytic_matrix_data.splitting_analytic_polynomial_bound) (ch : analytic_matrix_data.monic_division_continuity_condition) (al : square_corner_polynomial_condition F) (H : ∀ G, GradedFractionGenerators G → conjugate_point_of_theta_level G ∧ small_integral_dedekind_field_condition G) (a : ℕ) (e : 1 + 1 = a)
    (h : a * 99 * 99 * 99 ≤ k) (D : IsHypersurfacePresentation) : ∃ C : D.LevelIndexedCoordinateFamily, ∀ R M, HeightGrowthBounds D R → Ari_100 M R → NormalizedWeightCoordinates C M (F^[k] R) ∧
      ∃ w, w + C.r M ≤ F^[a] R ∧ analytic_matrix_data.AnalyticParametrization M w (C.θ M) ∧ Val F^[a] D R (C.θ M) := by
  classical
  by_cases ex : ∃ R, HeightGrowthBounds D R
  swap
  · exact ⟨(cn D).some, fun R _ s => (ex ⟨R, s⟩).elim⟩
  have s := Nat.find_spec ex
  have exi_136 : ∀ R, HeightGrowthBounds D R → Nat.find ex ≤ R := fun R => Nat.find_min' ex
  generalize Nat.find ex = R₀ at s exi_136
  obtain ⟨q, hs⟩ := al D R₀ s
  obtain ⟨Y, cont_diff_at_smul_fderiv_apply, sc⟩ := auxiliary_polynomial_substitution_1 g s hs
  rw [e] at cont_diff_at_smul_fderiv_apply
  have p : 0 < a := by omega
  obtain ⟨K⟩ := ch D
  have exists_alg_equiv_of_fixed_values := (H _ (graded_fraction_generators_iterate g p)).1 D R₀ (q.mono (le_positive_iterate g p) le_rfl) (hs.mono (le_positive_iterate g p) le_rfl fun _ _ _ _ u => u) K Y cont_diff_at_smul_fderiv_apply
  rw [iterate_eq_mul_ninety_nine, iterate_eq_mul_ninety_nine] at exists_alg_equiv_of_fixed_values
  have p' : 0 < a * 99 * 99 := by omega
  obtain ⟨C, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (H _ (graded_fraction_generators_iterate g p')).2 D R₀ (q.mono (le_positive_iterate g p') le_rfl) K Y exists_alg_equiv_of_fixed_values
  rw [iterate_eq_mul_ninety_nine] at curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨w, r, η, bs⟩ := Y
  dsimp only at c1 c2 sc
  subst c1
  obtain rfl := eq_of_heq c2
  refine ⟨C, fun R M t m => ?_⟩
  obtain ⟨x, v⟩ := cont_diff_at_smul_fderiv_apply R (exi_136 R t) M m
  obtain ⟨z, o⟩ := curve_point_vanishing_of_fiber_hypotheses R (exi_136 R t) M m
  have x : w M + C.r M ≤ F^[a] R := x
  have l : F^[a] R ≤ F^[k] R := map_mul_eq_trace_mul g (by omega) R
  exact ⟨⟨by omega, ⟨w M, by omega, (bs M m.1 m.2.1).2⟩, o, is_dependent_over_set_mono z (map_mul_eq_trace_mul g h R), sc M m.1 m.2.1⟩, w M, x, (bs M m.1 m.2.1).2, v⟩

theorem polynomial_conditions_of_characteristic_relation (g : GradedFractionGenerators F) (cn : analytic_matrix_data.splitting_analytic_polynomial_bound) (ch : analytic_matrix_data.monic_division_continuity_condition) (al : square_corner_polynomial_condition F) (de : weighted_valuation_extension_condition_2 F) (affine_lie_morphism_of_torsion_fixed : auxiliary_polynomial_specialization_condition F)
    (H : ∀ G, GradedFractionGenerators G → polynomial_coordinates_of_base_change G ∧ smooth_continuity_condition_2 G ∧ joint_value_automorphy_bound G ∧ conjugate_point_of_theta_level G ∧ small_integral_dedekind_field_condition G) (a b : ℕ) (e : 1 + 1 = a) (e' : F^[b] = mem_succ_of_bounded_iteration F) (p : a ≤ b)
    (h : a * 99 * 99 * 99 ≤ k) (h' : b * 99 + (a + 1) ≤ k) : intermediate_field_valuation_extension_condition_2 F^[k] := by
  choose C hC using analytic_growth_of_local_bounds g cn ch al (fun G u => (H G u).2.2.2) a e h
  have ld := (H F g).1 de affine_lie_morphism_of_torsion_fixed fun D R s => (al D R s).2
  rw [← e'] at ld
  have pb : 0 < b := by omega
  have invariant_eq_prod_one_sub_sq := (H _ (graded_fraction_generators_iterate g pb)).2.2.1 ld (H _ (graded_fraction_generators_iterate g pb)).2.1
  refine ⟨⟨C⟩, fun D M R s m => (hC D R M s m).1, fun D D' α z M M' R s s' m m' sα sz mp => ?_⟩
  obtain ⟨w, x, bs, v⟩ := (hC D R M s m).2
  obtain ⟨w', x', bs', v'⟩ := (hC D' R M' s' m').2
  have l : R ≤ F^[a + 1] R := map_mul_eq_trace_mul g (Nat.zero_le _) R
  have t : F^[a] R + F^[a] R ≤ F^[a + 1] R := by rw [Function.iterate_succ_apply']; exact effective_bound_of_prime_power_window g _
  have := invariant_eq_prod_one_sub_sq D D' α z M' _ (height_growth_bounds_mono s l) (height_growth_bounds_mono s' l) (arithmetic_family_mono_3 m' l) (iterated_ideal_bounds_mono sα l) (valuation_parameter_mono sz l) mp M w w' _ _ _ _
    ((al D R s).1.mono (le_positive_iterate g pb) l) (arithmetic_family_mono_3 m l) (by omega) bs bs' (v.mono (le_iterate_bounded_step g p) l) (v'.mono (le_iterate_bounded_step g p) l)
  rw [iterate_eq_mul_ninety_nine, ← Function.iterate_add_apply] at this
  exact bounded_automorphy_mono_3 this (map_mul_eq_trace_mul g h' R)

theorem adjoin_eq_top_of_generators (F : ℕ → ℕ) : rational_witness_intermediate_field_matrix_cond F := fun g cn ch al de affine_lie_morphism_of_torsion_fixed H => by
  rw [iterate_shift_le_ack]
  exact polynomial_conditions_of_characteristic_relation g cn ch al de affine_lie_morphism_of_torsion_fixed H 2 99 rfl rfl (by norm_num) (by norm_num) (by norm_num)

end PolynomialMethods.AdjointGeneratingTriple.CoordinateSubmodule
