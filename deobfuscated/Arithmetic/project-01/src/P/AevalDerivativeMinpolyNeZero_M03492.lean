module
public import P.ExistsNormalizedGenericPoint_M71067
import P.PolynomialBranchSpec_M44298

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial number_field_polynomial_2 IntegralFieldTower_1

section Class

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

theorem mem_ideal_of_mem_polynomial_relations {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hG : G ∈ 𝒞.defining_polynomials) : G ∈ 𝒞.I := by
  have h := Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h]
  exact Submodule.subset_span hG

omit [NumberField L] [NumberField L'] in
theorem extend_coordinates_scale (Dc : WeightedCoefficientTable 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Dc.exi_109 t y = fun v =>
      algebraMap L L' Dc.s ^ Sum.elim (fun _ => 1) 𝒞.wt v * 𝒞.extend_coordinates t y v := by
  funext v
  rcases v with a | j <;> simp [WeightedCoefficientTable.exi_109, Cone.cone_coordinates, Cone.extend_coordinates]

omit [NumberField L] [NumberField L'] in
theorem normalized_coordinate_scaling (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') (hs : D.s ≠ 0)
    (v : 𝒞.θ ⊕ 𝒞.η) :
    bounded_power_series_subring.exi_109 t y v = algebraMap L L' (bounded_power_series_subring.s / D.s) ^ 𝒞.weighted_norm_mul_le v * D.exi_109 t y v := by
  have hs' : algebraMap L L' D.s ≠ 0 := (map_ne_zero _).mpr hs
  rcases v with a | j <;> simp [WeightedCoefficientTable.exi_109, Cone.cone_coordinates, Cone.weighted_norm_mul_le, div_pow] <;>
    field_simp

theorem aeval_derivative_minpoly_ne_zero {K : Type} [Field K] [NumberField K] (θ : K) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ)) ≠ 0 := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)

variable (ζ : number_field_polynomial_2 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (c : Bool) (Dc : WeightedCoefficientTable 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

theorem branch_polynomial_field_image (hd : Dc.Isw_100 d₀ _ c t y ζ) :
    witt_tower_specialization_hom ζ Dc.extension_field (branch_polynomial_1 c) = algebraMap L L' Dc.exists_rational_intertwiner_of_weight_vanishing :=
  eval_of_integer_power_relation ζ _ _ _ _ _ (fun k => by
    rw [witt_tower_eval_x, normalized_coordinate_eq_div ζ (c := c) (l := indexed_field_polynomial c k)
      (by simp [has_boolean_tag, indexed_field_polynomial])]) hd.2.2.2.1

theorem eval_frame_rank_coordinates (hd : Dc.Isw_100 d₀ _ c t y ζ) (v : 𝒞.θ ⊕ 𝒞.η) :
    witt_tower_specialization_hom ζ Dc.extension_field (frame_rank_coordinates c v) = Dc.exi_109 t y v := by
  rcases v with a | j
  · exact witt_eval_rational_coordinates ζ c _ _ _ _ _ _ (branch_polynomial_field_image ζ c Dc hd) (fun k => by
      rw [witt_tower_eval_x, normalized_coordinate_eq_div ζ (c := c) (l := number_field_coordinate c a k)
        (by simp [has_boolean_tag, number_field_coordinate])]) (hd.2.2.2.2.1 a)
  · exact eval_of_integer_power_relation ζ _ _ _ _ _ (fun k => by
      rw [witt_tower_eval_x, normalized_coordinate_eq_div ζ (c := c) (l := paired_polynomial_variable c j k)
        (by simp [has_boolean_tag, paired_polynomial_variable])]) (hd.2.2.2.2.2.1 j)

theorem map_binary_choice_poly (hd : Dc.Isw_100 d₀ _ c t y ζ) :
    witt_tower_specialization_hom ζ Dc.extension_field (binary_choice_poly c) = Dc.G :=
  eval_of_integer_power_relation ζ _ _ _ _ _ (fun k => by
    rw [witt_tower_eval_x, normalized_coordinate_eq_div ζ (c := c) (l := uniform_relation_term c k)
      (by simp [has_boolean_tag, uniform_relation_term])]) hd.2.2.2.2.2.2.1

theorem eval_monomial_system (hd : Dc.Isw_100 d₀ _ c t y ζ) (f : 𝒞.Φ) :
    witt_tower_specialization_hom ζ Dc.extension_field (extension_polynomial_1 c f) = Dc.A f :=
  eval_of_integer_power_relation ζ _ _ _ _ _ (fun k => by
    rw [witt_tower_eval_x, normalized_coordinate_eq_div ζ (c := c) (l := branch_coordinate_polynomial_1 c f k)
      (by simp [has_boolean_tag, branch_coordinate_polynomial_1])]) (hd.2.2.2.2.2.2.2 f)

theorem coeff_vanishes_of_eval_zero (θ : L')
    (stable_subspace_of_commuting_span : minpoly ℚ θ = rational_auxiliary_polynomial _ (ζ (den c)) (fun k => ζ (block_coordinate_poly c k)))
    (h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ (Module.finrank ℚ L'))) (hh : witt_tower_specialization_hom ζ θ h = 0)
    (k : Fin (Module.finrank ℚ L')) : witt_tower_eval ζ (polynomial_coefficient_vector c h k) = 0 := by
  rw [polynomial_coefficient_vector, map_truncated_coefficient_vector _ (polynomial_branch_spec c), map_branch_polynomial_eq_minpoly ζ c θ stable_subspace_of_commuting_span]
  exact truncated_coeff_eq_zero_of_aeval_eq_zero _ _ hh _

theorem witt_eval_branch_coeff_1 (θ : L') (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (stable_subspace_of_commuting_span : minpoly ℚ θ = rational_auxiliary_polynomial _ (ζ (den c)) (fun k => ζ (block_coordinate_poly c k)))
    (h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ (Module.finrank ℚ L'))) :
    witt_tower_eval ζ (weighted_coeff (branch_polynomial c) (Module.finrank ℚ L') h) =
      Algebra.norm ℚ (witt_tower_specialization_hom ζ θ h) := by
  rw [map_weighted_coeff _ (polynomial_branch_spec c), map_branch_polynomial_eq_minpoly ζ c θ stable_subspace_of_commuting_span, weighted_coeff_eq_norm hθ]
  rfl

theorem minpoly_derivative_evaluation (hd : Dc.Isw_100 d₀ _ c t y ζ) :
    witt_tower_specialization_hom ζ Dc.extension_field ((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).comp (branch_polynomial_1 c)) =
      algebraMap L L' (Polynomial.aeval Dc.exists_rational_intertwiner_of_weight_vanishing (Polynomial.derivative (minpoly ℚ Dc.exists_rational_intertwiner_of_weight_vanishing))) := by
  rw [eval_comp_witt, branch_polynomial_field_image ζ c Dc hd, ← Polynomial.derivative_map,
    map_auxiliary_polynomial_eq_minpoly ζ c Dc.exists_rational_intertwiner_of_weight_vanishing hd.2.2.1, Polynomial.aeval_algebraMap_apply]

theorem witt_eval_block_substitution_eq_zero (g : ℕ) (wed_100 : Dc.parameter_pair_specialization_condition g t y) (hd : Dc.Isw_100 d₀ _ c t y ζ)
    (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0)
    (i : coefficient_extension 𝒞 (Module.finrank ℚ L')) :
    witt_tower_eval ζ (polynomial_block_substitution g c i) = 0 := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings := eval_frame_rank_coordinates ζ c Dc hd
  rcases i with k | ⟨G, k⟩ | k
  · refine coeff_vanishes_of_eval_zero ζ c Dc.extension_field hd.2.1 _ ?_ k
    rw [eval_comp_witt, branch_polynomial_field_image ζ c Dc hd, map_auxiliary_polynomial_eq_minpoly ζ c Dc.exists_rational_intertwiner_of_weight_vanishing hd.2.2.1,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  · refine coeff_vanishes_of_eval_zero ζ c Dc.extension_field hd.2.1 _ ?_ k
    rw [map_aeval_polynomial]
    simp only [exists_ad_nilpotent_eigenvector_of_row_pairings]
    rw [extend_coordinates_scale]
    exact vanishing_of_weighted_components _ _ _ 𝒞.I 𝒞.eventually_filtration_succ_eq hI G.1 (mem_ideal_of_mem_polynomial_relations G.2)
  · refine coeff_vanishes_of_eval_zero ζ c Dc.extension_field hd.2.1 _ ?_ k
    simp only [map_sub, map_sum, map_mul, map_pow, map_aeval_polynomial, exists_ad_nilpotent_eigenvector_of_row_pairings,
      map_binary_choice_poly ζ c Dc hd, eval_monomial_system ζ c Dc hd]
    rw [wed_100.2.2.2.2, sub_self]

theorem witt_eval_weighted_entry (g a : ℕ) (wed_100 : Dc.parameter_pair_specialization_condition g t y) (hd : Dc.Isw_100 d₀ _ c t y ζ) :
    witt_tower_eval ζ (indexed_number_field_extension g a c) = Dc.weighted_coefficient_entry g a := by
  rw [indexed_number_field_extension, witt_eval_branch_coeff_1 ζ c Dc.extension_field wed_100.1 hd.2.1, WeightedCoefficientTable.weighted_coefficient_entry, map_pow,
    map_pow, map_mul, minpoly_derivative_evaluation ζ c Dc hd, map_binary_choice_poly ζ c Dc hd]

theorem witt_eval_branch_coeff (g : ℕ) (wed_100 : Dc.parameter_pair_specialization_condition g t y) (hd : Dc.Isw_100 d₀ _ c t y ζ) :
    witt_tower_eval ζ (weighted_coeff (branch_polynomial c) (Module.finrank ℚ L')
      (Polynomial.derivative (branch_polynomial c))) ≠ 0 ∧
    witt_tower_eval ζ (weighted_coeff (branch_polynomial c) (Module.finrank ℚ L')
      ((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).comp (branch_polynomial_1 c))) ≠ 0 ∧
    witt_tower_eval ζ (weighted_coeff (branch_polynomial c) (Module.finrank ℚ L') (binary_choice_poly c)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [witt_eval_branch_coeff_1 ζ c Dc.extension_field wed_100.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff]
  · rw [tower_eval_eq_aeval, ← Polynomial.derivative_map, map_branch_polynomial_eq_minpoly ζ c Dc.extension_field hd.2.1]
    exact aeval_derivative_minpoly_ne_zero _
  · rw [minpoly_derivative_evaluation ζ c Dc hd]
    exact (map_ne_zero _).mpr (aeval_derivative_minpoly_ne_zero _)
  · rw [map_binary_choice_poly ζ c Dc hd]
    exact wed_100.2.2.2.1

end Class

section Final

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'] (ζ : number_field_polynomial_2 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (D bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

omit [NumberField L] [Algebra L L'] in
theorem polynomial_extension_field_eq (hx : weighted_table_relation d₀ _ D bounded_power_series_subring ζ) :
    witt_tower_specialization_hom ζ D.extension_field extension_polynomial = bounded_power_series_subring.extension_field :=
  eval_of_integer_power_relation ζ _ _ _ _ _ (fun k => by
    rw [witt_tower_eval_x, integral_coordinate_eq_div ζ (l := indexed_coordinate_polynomial k)
      (by simp [is_right_left_right, indexed_coordinate_polynomial])])
    hx.2.1

omit [NumberField L] [Algebra L L'] in
theorem eval_extension_generator (hx : weighted_table_relation d₀ _ D bounded_power_series_subring ζ) :
    witt_tower_specialization_hom ζ bounded_power_series_subring.extension_field extension_polynomial_3 = D.extension_field :=
  eval_of_integer_power_relation ζ _ _ _ _ _ (fun k => by
    rw [witt_tower_eval_x, integral_coordinate_eq_div ζ (l := indexed_relation_polynomial k)
      (by simp [is_right_left_right, indexed_relation_polynomial])]) hx.2.2.1

theorem eval_scale_ratio (hd : D.Isw_100 d₀ _ true t y ζ)
    (hx : weighted_table_relation d₀ _ D bounded_power_series_subring ζ) :
    witt_tower_specialization_hom ζ D.extension_field extension_polynomial_2 = algebraMap L L' (bounded_power_series_subring.s / D.s) :=
  witt_eval_rational_coordinates ζ true _ _ _ _ _ _ (branch_polynomial_field_image ζ true D hd) (fun k => by
    rw [witt_tower_eval_x, integral_coordinate_eq_div ζ (l := base_coordinate_polynomial k)
      (by simp [is_right_left_right, base_coordinate_polynomial])])
    hx.2.2.2

theorem norm_map_period_ratio (g : ℕ) (wed_100 : D.parameter_pair_specialization_condition g t y) (hd : D.Isw_100 d₀ _ true t y ζ)
    (hx : weighted_table_relation d₀ _ D bounded_power_series_subring ζ) :
    witt_tower_eval ζ coefficient_field_extension = Algebra.norm ℚ (algebraMap L L' (bounded_power_series_subring.s / D.s)) := by
  rw [coefficient_field_extension, witt_eval_branch_coeff_1 ζ true D.extension_field wed_100.1 hd.2.1,
    eval_scale_ratio ζ D bounded_power_series_subring hd hx]

theorem witt_tower_relation_eq_zero (g : ℕ) (wed_100 : D.parameter_pair_specialization_condition g t y) (hd : D.Isw_100 d₀ _ true t y ζ)
    (h_mem_842 : bounded_power_series_subring.Isw_100 d₀ _ false t y ζ) (hx : weighted_table_relation d₀ _ D bounded_power_series_subring ζ)
    (i : coefficient_index 𝒞 (Module.finrank ℚ L')) : witt_tower_eval ζ (indexed_coefficient_vector i) = 0 := by
  rcases i with k | k | ⟨v, k⟩
  · refine coeff_vanishes_of_eval_zero ζ true D.extension_field hd.2.1 _ ?_ k
    rw [eval_comp_witt, polynomial_extension_field_eq ζ D bounded_power_series_subring hx, map_branch_polynomial_eq_minpoly ζ false bounded_power_series_subring.extension_field h_mem_842.2.1,
      minpoly.aeval]
  · refine coeff_vanishes_of_eval_zero ζ true D.extension_field hd.2.1 _ ?_ k
    rw [map_sub, eval_comp_witt, polynomial_extension_field_eq ζ D bounded_power_series_subring hx, eval_indeterminate, ← tower_eval_eq_aeval,
      eval_extension_generator ζ D bounded_power_series_subring hx, sub_self]
  · refine coeff_vanishes_of_eval_zero ζ true D.extension_field hd.2.1 _ ?_ k
    rw [map_sub, map_mul, map_pow, eval_comp_witt, polynomial_extension_field_eq ζ D bounded_power_series_subring hx,
      ← tower_eval_eq_aeval, eval_frame_rank_coordinates ζ false bounded_power_series_subring h_mem_842, eval_scale_ratio ζ D bounded_power_series_subring hd hx,
      eval_frame_rank_coordinates ζ true D hd, normalized_coordinate_scaling D bounded_power_series_subring t y wed_100.2.2.1, sub_self]

end Final

public theorem number_field_finset_estimate_1 : cone_vanishing_and_theta_nonvanishing := by
  intro 𝒞 g e d a a' K a₀ α L L' _ _ _ _ _ t y D bounded_power_series_subring S ζ hlo_168 hD h_mem_2232 hd h_mem_842 hx h_loc_5752
  have h₁ : ζ (den true) ≠ 0 := hd.1.ne'
  have h₂ : ζ (den false) ≠ 0 := h_mem_842.1.ne'
  have h₃ : ζ auxiliary_number_field_polynomial ≠ 0 := hx.1.ne'
  have h_loc_20170 : ∀ E, witt_tower_eval ζ E = 0 → eval ζ (transform_polynomial E) = 0 := fun E hE => by
    obtain ⟨u, -, he⟩ := cast_eval_eq_scaled_eval ζ h₁ h₂ h₃ E
    have : ((eval ζ (transform_polynomial E) : ℤ) : ℚ) = 0 := by rw [he]; exact mul_eq_zero_of_right _ hE
    exact_mod_cast this
  have h_ne_zero_852 : ∀ E, witt_tower_eval ζ E ≠ 0 → eval ζ (transform_polynomial E) ≠ 0 := fun E hE h0 => by
    obtain ⟨u, hu, he⟩ := cast_eval_eq_scaled_eval ζ h₁ h₂ h₃ E
    rw [h0, Int.cast_zero] at he
    exact mul_ne_zero hu hE he.symm
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with ⟨c, i⟩ | i | i
    · cases c
      · exact h_loc_20170 _ (witt_eval_block_substitution_eq_zero ζ false bounded_power_series_subring g h_mem_2232 h_mem_842 hlo_168.2.2.1 i)
      · exact h_loc_20170 _ (witt_eval_block_substitution_eq_zero ζ true D g hD hd hlo_168.2.2.1 i)
    · exact h_loc_20170 _ (witt_tower_relation_eq_zero ζ D bounded_power_series_subring g hD hd h_mem_842 hx i)
    · obtain ⟨hB, -, hX, -, hA, h_loc_9115, -, -⟩ := h_loc_5752
      fin_cases i
      · have hnum : witt_tower_eval ζ (extension_coefficient g e a a') = (ζ (den true) : ℚ) ^ a' *
            D.weighted_coefficient_entry g a * Algebra.norm ℚ (algebraMap L L' (bounded_power_series_subring.s / D.s)) ^
              (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat := by
          simp only [extension_coefficient, map_mul, map_pow, witt_tower_eval_x, rational_assignment_den,
            witt_eval_weighted_entry ζ true D g a hD hd, norm_map_period_ratio ζ D bounded_power_series_subring g hD hd hx]
        have hden : witt_tower_eval ζ (auxiliary_field_extension g e a a') = (ζ (den false) : ℚ) ^ a' *
            bounded_power_series_subring.weighted_coefficient_entry g a * Algebra.norm ℚ (algebraMap L L' (bounded_power_series_subring.s / D.s)) ^
              (degree_index_weight (𝒞 := 𝒞) g e a).toNat := by
          simp only [auxiliary_field_extension, map_mul, map_pow, witt_tower_eval_x, rational_assignment_den,
            witt_eval_weighted_entry ζ false bounded_power_series_subring g a h_mem_2232 h_mem_842, norm_map_period_ratio ζ D bounded_power_series_subring g hD hd hx]
        have h_loc_14399 : witt_tower_eval ζ (auxiliary_field_extension g e a a') ≠ 0 := by
          rw [hden]
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h₂)) ?_)
            (pow_ne_zero _ ?_)
          · rw [WeightedCoefficientTable.weighted_coefficient_entry]
            exact pow_ne_zero _ (by
              rw [Ne, Algebra.norm_eq_zero_iff]
              exact mul_ne_zero ((map_ne_zero _).mpr (aeval_derivative_minpoly_ne_zero _))
                h_mem_2232.2.2.2.1)
          · rw [Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
            exact div_ne_zero h_mem_2232.2.2.1 hD.2.2.1
        have h_loc_12721 : (ζ (exists_alg_closed_valuation_extension 0) : ℚ) / ζ (exists_alg_closed_valuation_extension 1) =
            witt_tower_eval ζ (extension_coefficient g e a a') / witt_tower_eval ζ (auxiliary_field_extension g e a a') := by
          rw [hX, hnum, hden, weighted_coefficient_pairing]
        have hB' : (ζ (exists_alg_closed_valuation_extension 1) : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
        rw [div_eq_div_iff hB' h_loc_14399] at h_loc_12721
        have key : ∀ A B k x z : ℚ, A * x = z * B → A * (k * x) - B * (k * z) = 0 :=
          fun A B k x z h => by linear_combination k * h
        have : ((eval ζ (coordinate_minor_polynomial g e a a' 0) : ℤ) : ℚ) = 0 := by
          simp only [coordinate_minor_polynomial, map_sub, map_mul, eval_X, Int.cast_sub, Int.cast_mul]
          rw [denominator_clearing_degree_bound ζ h₁ h₂ h₃, denominator_clearing_degree_bound ζ h₁ h₂ h₃,
            max_comm (degree_in_variables (has_boolean_tag true) (extension_coefficient g e a a')),
            max_comm (degree_in_variables (has_boolean_tag false) (extension_coefficient g e a a')),
            max_comm (degree_in_variables is_right_left_right (extension_coefficient g e a a'))]
          exact key _ _ _ _ _ h_loc_12721
        exact_mod_cast this
      · change eval ζ (coordinate_minor_polynomial g e a a' 1) = 0
        simp only [coordinate_minor_polynomial, map_sub, map_mul, eval_X, hA, sub_self]
      · change eval ζ (coordinate_minor_polynomial g e a a' 2) = 0
        simp only [coordinate_minor_polynomial, map_sub, map_add, map_mul, eval_X, map_one, h_loc_9115, sub_self]
  · have hT := witt_eval_branch_coeff ζ true D g hD hd
    have hF := witt_eval_branch_coeff ζ false bounded_power_series_subring g h_mem_2232 h_mem_842
    have h_loc_2332 : witt_tower_eval ζ (weighted_coeff (branch_polynomial true) (Module.finrank ℚ L')
        (frame_rank_coordinates true (Sum.inl a₀))) ≠ 0 := by
      rw [witt_eval_branch_coeff_1 ζ true D.extension_field hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        eval_frame_rank_coordinates ζ true D hd]
      exact (map_ne_zero _).mpr (mul_ne_zero hD.2.2.1 hlo_168.2.2.2.2.1)
    have hΔ : witt_tower_eval ζ (weighted_coeff (branch_polynomial true) (Module.finrank ℚ L')
        (aeval (frame_rank_coordinates true) (𝒞.Δ α))) ≠ 0 := by
      rw [witt_eval_branch_coeff_1 ζ true D.extension_field hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        map_aeval_polynomial]
      simp only [eval_frame_rank_coordinates ζ true D hd]
      rw [extend_coordinates_scale]
      obtain ⟨m, hm⟩ := 𝒞.polynomial_family_spec α
      rw [weighted_homogeneous_eval_smul _ _ _ _ hm]
      exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hD.2.2.1)) hlo_168.2.2.2.1
    have hR : witt_tower_eval ζ coefficient_field_extension ≠ 0 := by
      rw [norm_map_period_ratio ζ D bounded_power_series_subring g hD hd hx, Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
      exact div_ne_zero h_mem_2232.2.2.1 hD.2.2.1
    simp only [theta_parameter_polynomial, map_mul, Fintype.prod_bool, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (h_ne_zero_852 _ hT.1) (h_ne_zero_852 _ hT.2.1)) (h_ne_zero_852 _ hT.2.2))
        (mul_ne_zero (mul_ne_zero (h_ne_zero_852 _ hF.1) (h_ne_zero_852 _ hF.2.1)) (h_ne_zero_852 _ hF.2.2))))
      (h_ne_zero_852 _ h_loc_2332)) (h_ne_zero_852 _ hΔ)) (h_ne_zero_852 _ hR)

end w_arith.AbelianHeights_1
