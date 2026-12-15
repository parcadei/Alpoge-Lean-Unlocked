import P.EquivariantDomainMap_M43224

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1 ValueGroupArithmetic

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F} {S : DirectionalValuationData 2 K F D}
  {u θ η : Fin 4 → F} {q : S.Dir → F → F}
local notation "ι" => algebraMap K F
variable (E S u θ η q) in
structure WittLiftValuationData : Prop where
  pt : WittCoordinateLift E u θ η S.wei_121 1
  hz : S.wei_121 (1 ^ 7 * hypersurface_coefficient_family E u θ) ≤ S.wei_121 8
  fr : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)
  hs : ∃ (s : Fin 4 → F) (k : Fin 4 → K), ∀ d i, s i * s i = θ i - θ 3 ∧
    2 * s i * S.δ d (s i) = η i - η 3 + 2 * ι (k i) ∧ ι (k i) ∈ S.wei_121.valuationSubring
  hH : ∀ d, S.wei_121 (gram_form_eq_quadratic_of_sum E (S.δ d) (q d) (bilinear_mem_span_of_mem_span u 0) (bilinear_mem_span_of_mem_span u 1)) < 1 ∧ S.wei_121 (gram_form_eq_quadratic_of_sum E (S.δ d) (q d) (bilinear_mem_span_of_mem_span u 1) (bilinear_mem_span_of_mem_span u 2)) < 1
  matrix_reduction_of_auxiliary_bounds : ∀ i, ∃ c, θ i - θ 3 = ι c
  mv : ∃ i j, ∀ c, ¬ S.wei_121 (u j / u i - ι c) < 1
omit [CharZero F] in
theorem residue_inv_mul {x : F} (h : S.wei_121 x = 1) : derivation_residue_set S x⁻¹ * derivation_residue_set S x = 1 := by
  rw [← derivation_residue_set_mul (exists_inverse_with_denominator_1 h) h.le, inv_mul_cancel₀ fun z => by simp [z] at h, residue_action_one]
omit [CharZero F] in
theorem bilinear_derivation_bound (hu : ∀ i, u i ≠ 0) : ∀ m, bilinear_mem_span_of_mem_span u 0 * bilinear_mem_span_of_mem_span u 1 * bilinear_mem_span_of_mem_span u 2 =
    bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 1 * bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 2 * bilinear_mem_span_of_mem_span u (derivation_bound_of_galois m id 3) ^ 4 := by
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  refine exists_admissible_scale_index ?_ ?_ ?_ ?_ <;> simp only [derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, bilinear_mem_span_of_mem_span, id] <;> field_simp
namespace WittLiftValuationData
variable (h : WittLiftValuationData E S u θ η q)
include h
omit [CharZero F] in
theorem residue_difference_mem (i : Fin 4) (hi : i ≠ 3) : derivation_residue_set S (θ i - θ 3) ∈ algebraic_relation_of_cofinite_specializations S := by
  obtain ⟨c, e⟩ := h.matrix_reduction_of_auxiliary_bounds i
  exact ⟨c, e ▸ (h.pt.un i 3 hi).le, by rw [e]⟩
omit [CharZero F] in
theorem lift_compatibility_of_intertwining : derivation_residue_set S (bilinear_mem_span_of_mem_span u 3) = 1 := by
  rw [bilinear_mem_span_of_mem_span, neg_div, div_self (h.pt.ne 3), ← zero_sub, residue_derivation_sub (zero_mem _) (one_mem _), valuation_extension_from_projection, residue_action_one]
  c2 (transcendence_tower_criterion (S := S)), (transcendence_tower_criterion (S := S))
omit [CharZero F] in
theorem not_mem_of_residue_relations {z : complex_embedding_condition S} (specialize_integer_variables : ∀ i, i ≠ 3 → derivation_residue_set S (θ i - θ 3) ≠ 0 ∧ derivation_residue_set S (bilinear_mem_span_of_mem_span u i) = 1 + derivation_residue_set S (θ i - θ 3) * z) :
    z ∉ algebraic_relation_of_cofinite_specializations S := fun hz => by
  obtain ⟨i, j, mv⟩ := h.mv
  have u1 := (valuation_comparison_of_transcendental h.pt).1
  have c : ∀ i, derivation_residue_set S (bilinear_mem_span_of_mem_span u i) ∈ algebraic_relation_of_cofinite_specializations S := fun i => by
    rcases eq_or_ne i 3 with rfl | hi
    · rw [h.lift_compatibility_of_intertwining]; exact one_mem _
    · rw [(specialize_integer_variables i hi).2]; exact add_mem (one_mem _) (mul_mem (h.residue_difference_mem i hi) hz)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := mul_mem (c j) (inv_mem (c i))
  rw [← eq_inv_of_mul_eq_one_left (residue_inv_mul (u1 i)), ← derivation_residue_set_mul (u1 j).le (exists_inverse_with_denominator_1 (u1 i))] at mul_106
  have := h.pt.ne i; have := h.pt.ne 3
  refine mv k ?_
  rw [show u j / u i = bilinear_mem_span_of_mem_span u j * (bilinear_mem_span_of_mem_span u i)⁻¹ by simp only [bilinear_mem_span_of_mem_span]; field_simp]
  exact (mem_residue_set_iff_conjugate (set_lintegral_le_mul_of_subset (u1 j).le (exists_inverse_with_denominator_1 (u1 i))) shifted_commutator_sandwich_eq_zero).1 mul_106.symm
theorem directional_valuation_bounds {Y : Γ} (d : S.Dir) (h2 : S.wei_121 2 ≤ Y) (hL : S.wei_121 (NondegenerateAdjointRepresentation E u θ η (S.δ d)) ≤ Y) :
    S.wei_121 (weighted_polynomial_submodule_of_lattice_pairs E u θ η (S.δ d) 1) ≤ Y ∧ S.wei_121 (distinguished_element E u θ η (S.δ d) - NondegenerateAdjointRepresentation E u θ η (S.δ d)) < Y := by
  have a : S.wei_121 (weighted_polynomial_submodule_of_lattice_pairs E u θ η (S.δ d) 1) ≤ Y := le_of_not_gt fun c => by
    have p := zero_le'.trans_lt c
    have n : weighted_polynomial_submodule_of_lattice_pairs E u θ η (S.δ d) 1 ≠ 0 := S.wei_121.ne_zero_iff.1 p.ne'
    have cont_diff_at_smul_fderiv_apply : ∀ {x}, S.wei_121 x ≤ Y → S.wei_121 (x * (weighted_polynomial_submodule_of_lattice_pairs E u θ η (S.δ d) 1)⁻¹) < 1 := fun b => by
      rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ p]; exact b.trans_lt c
    obtain ⟨s, k, hs⟩ := h.hs
    obtain ⟨z, e0, specialize_integer_variables⟩ := exists_branched_fibers_and_pullback h.pt
    have := ideal_height_bound_of_extension (k := fun i => ι (k i)) (directional_weighted_fiber_estimate_1 S d) (base_quadratic_valuation_estimates S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 specialize_integer_variables (cont_diff_at_smul_fderiv_apply h2).le
      (cont_diff_at_smul_fderiv_apply hL).le (by rw [mul_inv_cancel₀ n]; exact one_mem _)
    rw [residue_eq_zero_of_weight_lt_one (cont_diff_at_smul_fderiv_apply h2), residue_eq_zero_of_weight_lt_one (cont_diff_at_smul_fderiv_apply hL), mul_inv_cancel₀ n, residue_action_one] at this
    exact pow_ne_zero 2 (mul_ne_zero (fun c : z = 0 => h.not_mem_of_residue_relations specialize_integer_variables (by rw [c]; exact zero_mem _)) (mul_ne_zero (mul_ne_zero (specialize_integer_variables 0 (by decide)).1
      (specialize_integer_variables 1 (by decide)).1) (specialize_integer_variables 2 (by decide)).1)) (by linear_combination -this)
  obtain ⟨r, hr, e, -⟩ := weighted_minor_identity_1 (η := η) (base_quadratic_valuation_estimates S d (h.fr d)) h.pt (by decide) (by decide) (h.hH d).1
  have b := S.wei_121.map_add_le ((valuation_subring_le_of_center_le hr e).trans h2) ((valuation_subring_le_of_center_le ((valuation_comparison_of_transcendental h.pt).2 0 (by decide)).2.1.le rfl).trans a)
  rw [sub_add_cancel, map_mul, h.pt.determinant_equations_of_local_bounds, mul_one] at b
  obtain ⟨g, hg, eg⟩ := dvd_of_common_eval_zero h.pt.function_subring_on
  refine ⟨a, (valuation_subring_le_of_center_le (y := 2 * weighted_polynomial_submodule_of_lattice_pairs E u θ η (S.δ d) 0) (mul_mem (mul_mem (h.pt.FreeGradedGenerators h.hz).le hg) h.pt.inv_seven_mem_valuation_subring)
    (by rw [distinguished_element]; linear_combination intertwining_condition E u * weighted_polynomial_submodule_of_lattice_pairs E u θ η (S.δ d) 0 / 7 * eg)).trans_lt ?_⟩
  rw [map_mul]
  exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left
    ((zero_lt_iff.2 (S.wei_121.ne_zero_iff.2 two_ne_zero)).trans_le h2) h.pt.two)
theorem sec_103 (d : S.Dir) : S.w d (mutual_dependence_and_separation_1 E u (S.δ d)) ≤ S.w d 2 := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := valuation_comparison_of_transcendental h.pt
  have a : ∀ i, i ≠ 3 → S.w d (q d (bilinear_mem_span_of_mem_span u i) / bilinear_mem_span_of_mem_span u i ^ 2) ≤ 1 ∧ mul_vec_mem_valuation_ring E u i 3 ∈ (S.w d).valuationSubring := fun i hi => by
    obtain ⟨c, e⟩ := h.matrix_reduction_of_auxiliary_bounds i
    refine ⟨?_, (mab_100 S d (((mem_subfield_of_algebraic_sequence i hi).1.trans_lt h.pt.two).trans_eq (h.pt.un i 3 hi).symm)).trans_le ?_⟩
    · rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 (h.pt.toIsHypersurfacePresentation.symmetric_shear_conjugation i))) 2)]
      exact (h.fr d).bound _
    · rw [e, weight_algebra_map, ← e]; exact (h.pt.un i 3 hi).le
  have H := directional_lt_of_order_zero S d order_one_of_is_big_o (h.hH d).1
  rw [gram_form_eq_quadratic_of_sum, h.pt.toIsHypersurfacePresentation.exists_commuting_adjoint_operator, h.pt.toIsHypersurfacePresentation.exists_commuting_adjoint_operator] at H
  obtain ⟨a1, a2⟩ := a 0 (by decide)
  obtain ⟨a3, le_one_sub_inv_mul⟩ := a 1 (by decide)
  have := h.pt.toIsHypersurfacePresentation.symmetric_shear_conjugation 0; have := h.pt.toIsHypersurfacePresentation.symmetric_shear_conjugation 1
  refine valuation_subring_le_of_center_le (r := LevelSeven_1.sec_103 E (S.δ d) (bilinear_mem_span_of_mem_span u 0) (bilinear_mem_span_of_mem_span u 1)) (sum_squares_mem_pow ((congrArg (S.w d) (by ring)).trans_le
    ((S.w d).map_sub_le H.le (add_mem (s := (S.w d).valuationSubring) (add_mem (mul_mem a1 (pow_mem le_one_sub_inv_mul 2))
      (mul_mem a3 (pow_mem a2 2))) (mul_mem a2 le_one_sub_inv_mul))))) ?_
  simp only [mutual_dependence_and_separation_1, LevelSeven_1.sec_103, symbol, h.pt.toIsHypersurfacePresentation.period_growth_condition_1]
  field_simp
theorem exit (cm : direction_set_condition_1 S ∅) {y : K} {L : F} (h2 : 2 * ι y ∈ S.wei_121.valuationSubring) (hL : L ∈ S.wei_121.valuationSubring)
    (h0 : S.wei_121 (2 * ι y) = 1 ∨ S.wei_121 L = 1) (hl : ∀ d, S.wei_121 (NondegenerateAdjointRepresentation E u θ η (S.δ d) * ι y - L) < 1)
    (hA : ∀ d, (∀ i, S.w d (bilinear_mem_span_of_mem_span u i) = 1) → S.w d L ≤ 1 ∧ S.w d (weighted_polynomial_submodule_of_lattice_pairs E u θ η (S.δ d) 1 * ι y) ≤ 1)
    (hP : ∀ d, ∃ j, S.w d (bilinear_mem_span_of_mem_span u 0 * bilinear_mem_span_of_mem_span u 1 * bilinear_mem_span_of_mem_span u 2 * L ^ 4) ≤ S.w d (bilinear_mem_span_of_mem_span u j) ^ 4) :
    ∃ d i, S.w d (bilinear_mem_span_of_mem_span u i) < 1 ∧ (∀ j, S.w d (bilinear_mem_span_of_mem_span u j) ≤ 1) ∧ 1 ≤ S.w d (bilinear_mem_span_of_mem_span u 0 * bilinear_mem_span_of_mem_span u 1 * bilinear_mem_span_of_mem_span u 2 * L ^ 4) := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := valuation_comparison_of_transcendental h.pt
  obtain ⟨s, k, hs⟩ := h.hs
  obtain ⟨z, e0, specialize_integer_variables⟩ := exists_branched_fibers_and_pullback h.pt
  have two := transcendence_tower_criterion (S := S)
  have symmetric_shear_conjugation : bilinear_mem_span_of_mem_span u 0 ∈ S.wei_121.valuationSubring := (u1 0).le
  have g1 : bilinear_mem_span_of_mem_span u 1 ∈ S.wei_121.valuationSubring := (u1 1).le
  have g2 : bilinear_mem_span_of_mem_span u 2 ∈ S.wei_121.valuationSubring := (u1 2).le
  have h_ne_99 : bilinear_mem_span_of_mem_span u 0 * bilinear_mem_span_of_mem_span u 1 * bilinear_mem_span_of_mem_span u 2 * L ^ 4 ∈ S.wei_121.valuationSubring := by vr
  have eq_of_power_products_eq : ∀ d i, val d (derivation_residue_set S (bilinear_mem_span_of_mem_span u i)) = S.w d (bilinear_mem_span_of_mem_span u i) := fun d i => residue_parameter_eq_weight d (u1 i)
  have c0 : derivation_residue_set S (θ 0 - θ 3) ∈ (toGradedFractionGenerators cm).C := h.residue_difference_mem 0 (by decide)
  have c1 : derivation_residue_set S (θ 1 - θ 3) ∈ (toGradedFractionGenerators cm).C := h.residue_difference_mem 1 (by decide)
  have curve_point_vanishing_of_fiber_hypotheses : derivation_residue_set S (θ 2 - θ 3) ∈ (toGradedFractionGenerators cm).C := h.residue_difference_mem 2 (by decide)
  have exists_residue_unit_generator : derivation_residue_set S (2 * ι y) ∈ (toGradedFractionGenerators cm).C := ⟨2 * y, by rwa [map_mul, map_ofNat], by rw [map_mul, map_ofNat]⟩
  have arithmetic_analytic_parametrization_base_change : ∀ i, derivation_residue_set S (ι (k i)) ∈ (toGradedFractionGenerators cm).C := fun i => by
    by_cases c : S.wei_121 (ι (k i)) ≤ 1
    exacts [⟨_, c, rfl⟩, by rw [derivation_residue_set, dif_neg c]; exact zero_mem _]
  have prime_weight_term : ∀ d j, S.w d (bilinear_mem_span_of_mem_span u j) ≤ max 1 (val d z) := fun d j => by
    rw [← eq_of_power_products_eq]
    rcases eq_or_ne j 3 with rfl | hj
    · rw [h.lift_compatibility_of_intertwining, map_one]; exact le_max_left _ _
    · have c : derivation_residue_set S (θ j - θ 3) ∈ (toGradedFractionGenerators cm).C := h.residue_difference_mem j hj
      rw [(specialize_integer_variables j hj).2, ← pow_one (max _ _)]
      exact (show (toGradedFractionGenerators cm).H z 1 (1 + derivation_residue_set S (θ j - θ 3) * z) by hh) d
  have leibniz_defect_le_1 : derivation_residue_set S (intertwining_condition E u)⁻¹ * (derivation_residue_set S (θ 0 - θ 3) * derivation_residue_set S (θ 1 - θ 3) * derivation_residue_set S (θ 2 - θ 3)) = 1 := by
    have def_101 : mul_vec_mem_valuation_ring E u 1 3 ∈ S.wei_121.valuationSubring := h.pt.determinant_equations_of_local_bounds.le
    have ist_100 : mul_vec_mem_valuation_ring E u 2 3 ∈ S.wei_121.valuationSubring := h.pt.evr_100.le
    have valuation_index_type : intertwining_condition E u ∈ S.wei_121.valuationSubring := (h.pt.FreeGradedGenerators h.hz).le
    have a := residue_eq_zero_of_weight_lt_one ((h.pt.valuation_intertwining_error_le h.hz).trans_lt h.pt.two)
    rw [sub_neg_eq_add] at a
    simp (disch := vr) only [derivation_residue_add, residue_derivation_sub, residue_map_monomial_mul, residue_pow, residue_derivation_two, valuation_extension_from_projection, residue_action_one] at a
    rw [(mem_subfield_of_algebraic_sequence 1 (by decide)).2.2, (mem_subfield_of_algebraic_sequence 2 (by decide)).2.2] at a
    rw [e0]
    c2 two, residue_inv_mul (h.pt.FreeGradedGenerators h.hz) + derivation_residue_set S (intertwining_condition E u)⁻¹ * a
  have polynomial_bound_by_sixth_power := right_ne_zero_of_mul (leibniz_defect_le_1.trans_ne one_ne_zero)
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun a b c i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨d, i, evr_100, blm_100⟩ := fourth_degree_relation_criterion (G := toGradedFractionGenerators cm) (P := derivation_residue_set S (bilinear_mem_span_of_mem_span u 0 * bilinear_mem_span_of_mem_span u 1 * bilinear_mem_span_of_mem_span u 2 * L ^ 4))
    (t := ![derivation_residue_set S (θ 0 - θ 3), derivation_residue_set S (θ 1 - θ 3), derivation_residue_set S (θ 2 - θ 3)]) (h.not_mem_of_residue_relations specialize_integer_variables)
    (three ⟨c0, (specialize_integer_variables 0 (by decide)).1⟩ ⟨c1, (specialize_integer_variables 1 (by decide)).1⟩ ⟨curve_point_vanishing_of_fiber_hypotheses, (specialize_integer_variables 2 (by decide)).1⟩) e0
    (pow_mem (mul_mem (mul_mem exists_residue_unit_generator (mul_mem (mul_mem c0 c1) curve_point_vanishing_of_fiber_hypotheses)) (add_mem (add_mem (arithmetic_analytic_parametrization_base_change 0) (arithmetic_analytic_parametrization_base_change 1)) (arithmetic_analytic_parametrization_base_change 2))) 4)
    (mul_mem (pow_mem exists_residue_unit_generator 2) (pow_mem (mul_mem (mul_mem c0 c1) curve_point_vanishing_of_fiber_hypotheses) 3))
    (fun (d : S.Dir) => by
      obtain ⟨j, hj⟩ := hP d
      exact ((residue_parameter_le_value d h_ne_99).trans hj).trans (pow_le_pow_left' (prime_weight_term d j) 4))
    (by
      by_cases c : derivation_residue_set S (2 * ι y) = 0
      · refine Or.inr ⟨by rw [c]; ring, fun c' => ((residue_eq_zero_iff_lt_one h_ne_99).1 c').ne ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, u1, u1, u1, h0.resolve_left ((residue_eq_zero_iff_lt_one h2).1 c).ne]; simp
      · exact Or.inl (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 3 polynomial_bound_by_sixth_power)))
    (fun (d : S.Dir) hd => by
      have hd' : val d z < 1 := hd
      have shifted_commutator_sandwich_eq_zero : ∀ {x}, x ∈ (toGradedFractionGenerators cm).C → x ∈ (val d).valuationSubring := fun c => (toGradedFractionGenerators cm).const d _ c
      have un : ∀ i, S.w d (bilinear_mem_span_of_mem_span u i) = 1 := fun i => by
        rw [← eq_of_power_products_eq]
        rcases eq_or_ne i 3 with rfl | hi
        · rw [h.lift_compatibility_of_intertwining, map_one]
        · rw [(specialize_integer_variables i hi).2]
          refine Valuation.map_one_add_of_lt _ ?_
          rw [mul_comm, map_mul]; exact mul_lt_one_of_lt_of_le hd' (shifted_commutator_sandwich_eq_zero (h.residue_difference_mem i hi))
      have mul_106 : ∀ {x}, S.w d x ≤ 1 → derivation_residue_set S x ∈ (val d).valuationSubring := fun c => (residue_parameter_le_value d (mem_102 S d order_one_of_is_big_o c)).trans c
      have galois_integral_coordinate := S.wei_121.map_add_le (hl d).le hL
      rw [sub_add_cancel] at galois_integral_coordinate
      have sc := ideal_height_bound_of_extension (k := fun i => ι (k i)) (directional_weighted_fiber_estimate_1 S d) (base_quadratic_valuation_estimates S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 specialize_integer_variables h2 galois_integral_coordinate
        (mem_102 S d order_one_of_is_big_o (hA d un).2)
      rw [(mem_residue_set_iff_conjugate galois_integral_coordinate hL).2 (hl d)] at sc
      have m1 := mul_106 (hA d un).1
      have dot_product_singleton_words := mul_106 (hA d un).2
      have ad_cube_apply_eq_ad_apply := mul_106 (x := q d (bilinear_mem_span_of_mem_span u 1) * (bilinear_mem_span_of_mem_span u 1)⁻¹ ^ 2) (mul_mem (s := (S.w d).valuationSubring)
        (((h.fr d).bound _).trans (pow_le_one' (un 1).le 2)) (pow_mem (exists_inverse_with_denominator_1 (un 1)) 2))
      have number_field_polynomial_data_2 := shifted_commutator_sandwich_eq_zero c1; have core_condition_22 := shifted_commutator_sandwich_eq_zero curve_point_vanishing_of_fiber_hypotheses; have linear_independence_eq := shifted_commutator_sandwich_eq_zero exists_residue_unit_generator
      have analytic_compatibility := shifted_commutator_sandwich_eq_zero (arithmetic_analytic_parametrization_base_change 0); have number_field_eq := shifted_commutator_sandwich_eq_zero (arithmetic_analytic_parametrization_base_change 1); have algebra_identity_eq_1 := shifted_commutator_sandwich_eq_zero (arithmetic_analytic_parametrization_base_change 2)
      have prime_ideal_matrix_lift : z ∈ (val d).valuationSubring := hd'.le
      have n1 := (specialize_integer_variables 1 (by decide)).1
      show val d _ ≤ val d z ^ 4
      rw [← map_pow, residue_map_monomial_mul (by vr) (by vr), residue_map_monomial_mul (by vr) g2, residue_map_monomial_mul symmetric_shear_conjugation g1, residue_pow hL]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(specialize_integer_variables 0 (by decide)).2, (specialize_integer_variables 1 (by decide)).2, (specialize_integer_variables 2 (by decide)).2] at sc ⊢
      rw [e0] at sc leibniz_defect_le_1 ⊢
      generalize derivation_residue_set S (θ 1 - θ 3) = t1, derivation_residue_set S (θ 2 - θ 3) = t2, derivation_residue_set S L = l, derivation_residue_set S (2 * ι y) = e, derivation_residue_set S (ι (k 0)) = com_109,
        derivation_residue_set S (ι (k 1)) = k1', derivation_residue_set S (ι (k 2)) = ad_inclusion_eq, derivation_residue_set S (weighted_polynomial_submodule_of_lattice_pairs E u θ η (S.δ d) 1 * ι y) = x,
        derivation_residue_set S (q d (bilinear_mem_span_of_mem_span u 1) * (bilinear_mem_span_of_mem_span u 1)⁻¹ ^ 2) = n, derivation_residue_set S (intertwining_condition E u)⁻¹ = m at sc leibniz_defect_le_1 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 linear_independence_eq analytic_compatibility number_field_eq algebra_identity_eq_1 n1 ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = ((t1 + t2) * t1 * t2) ^ 2 * (((t1 + t2) * t2) ^ 2 * (x ^ 2 + e ^ 2 * n) +
        e ^ 2 * ((t1 + t2) * t1 * t2 * t1 + (com_109 * (t1 + t2) + k1' * t1 + ad_inclusion_eq * t2) ^ 2)) := ⟨_, rfl⟩
      have h_mem_789 : X ∈ (val d).valuationSubring := by rw [hX]; vr
      have s1 : ((1 + (t1 + t2) * z) * l) ^ 2 = z ^ 2 * X + e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 * z +
          (e * ((t1 + t2) * t1 * t2) * (com_109 + k1' + ad_inclusion_eq)) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 n1) (by
        c2 two, ((t1 + t2) * t1 * t2) ^ 2 * sc + (t1 * z) ^ 2 * hX +
          (t1 * (1 + (t1 + t2) * z) * l) ^ 2 * (m * ((t1 + t2) * t1 * t2) + 1) * leibniz_defect_le_1)
      have unit_subspace : e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 ∈ (val d).valuationSubring := by vr
      generalize e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 = b, e * ((t1 + t2) * t1 * t2) * (com_109 + k1' + ad_inclusion_eq) = a at s1 unit_subspace ⊢
      exact valuation_subring_le_of_center_le (r := (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) * (X ^ 2 + (t1 + t2) ^ 4 * l ^ 4) +
        b ^ 2 * (t1 ^ 2 + t1 * t2 + t2 ^ 2 + (t1 + t2) * t1 * t2 * z)) (by vr) (by
        c2 two, (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) *
          (((1 + (t1 + t2) * z) * l) ^ 2 + z ^ 2 * X + b * z + a ^ 2) * s1))
  change S.Dir at d
  obtain ⟨j, hj, def_100⟩ : ∃ j, j ≠ 3 ∧ val d (1 + derivation_residue_set S (θ j - θ 3) * z) < 1 := by
    fin_cases i
    exacts [⟨0, by decide, evr_100⟩, ⟨1, by decide, evr_100⟩, ⟨2, by decide, evr_100⟩]
  have map_zeta_ratio_inv_action := (val d).map_sub_le def_100.le (val d).map_one.le
  rw [add_sub_cancel_left, map_mul, show val d (derivation_residue_set S (θ j - θ 3)) = 1 from
    GradedFractionGenerators.exists_adjoin_coeffs_of_valuation_cover (G := toGradedFractionGenerators cm) (h.residue_difference_mem j hj) (specialize_integer_variables j hj).1 d, one_mul] at map_zeta_ratio_inv_action
  rw [← (specialize_integer_variables j hj).2, eq_of_power_products_eq] at def_100
  exact ⟨d, j, def_100, fun j => (prime_weight_term d j).trans (max_le le_rfl map_zeta_ratio_inv_action), blm_100.ge.trans (residue_parameter_le_value d h_ne_99)⟩
end WittLiftValuationData

end w_arith.distance_configuration_condition
