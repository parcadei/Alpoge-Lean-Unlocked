import P.CutOutInWeight_M09808
import P.TenVariableDegreeInduction_M67043

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module FinsuppSpan

theorem finsupp_valuation_extension : valued_field_normalization_condition := by
  intro hL hS hB hO k F F' _ _ _ _ _ _ _ X X' g U blo_104 c hc h_loc_18083 h_loc_21473
  obtain ⟨constantH_1, h_arg_2485⟩ := blo_104.prime_matrix_condition_of_siegel_geometry
  have hUf : FiniteDimensional k U := finite_dimensional_of_paired_frame hL blo_104
  have h_loc_18103 : FiniteDimensional k (U ^ 100 : Submodule k (F × F')) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hUf).pow 100)
  have hinj : ∀ V ≤ U, finrank k (V.map (LinearMap.fst k F F')) = finrank k V ∧
      finrank k (V.map (LinearMap.snd k F F')) = finrank k V := by
    intro V hV
    have : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
    have h1 := finrank_map_add_inf_ker_2 (LinearMap.fst k F F') V
    have h2 := finrank_map_add_inf_ker_2 (LinearMap.snd k F F') V
    have e1 : (LinearMap.ker (LinearMap.fst k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact blo_104.inj u (hV hu2) (Or.inl hu1)
    have e2 : (LinearMap.ker (LinearMap.snd k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact blo_104.inj u (hV hu2) (Or.inr hu1)
    rw [e1, finrank_bot] at h1
    rw [e2, finrank_bot] at h2
    omega
  obtain ⟨dedekind_valuation, double_le_scaled_pow⟩ := hinj U le_rfl
  have h_le_3549 : U.map (LinearMap.fst k F F') ≤ X.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (blo_104.le hu).1
  have h_loc_10168 : U.map (LinearMap.snd k F F') ≤ X'.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (blo_104.le hu).2
  obtain ⟨E, hE, h_loc_21110, h_loc_17977⟩ := hB k F X (U.map (LinearMap.fst k F F')) c h_le_3549
    (by rw [constantH_1, dedekind_valuation]; omega) (by rw [constantH_1]; omega)
  obtain ⟨E', hle_121, h_arg_5155, h_arg_12391⟩ := hB k F' X' (U.map (LinearMap.snd k F F')) c h_loc_10168
    (by rw [h_arg_2485, double_le_scaled_pow]; omega) (by rw [h_arg_2485]; omega)
  have h1 := hO k F X (U.map (LinearMap.fst k F F')) (U.map (LinearMap.fst k F F')) c E h_le_3549 le_rfl
    (by rw [constantH_1, dedekind_valuation]; omega) (by rw [constantH_1]; omega) hE (by rw [dedekind_valuation]; omega) h_loc_21110 h_loc_17977
  rw [show U.map (LinearMap.fst k F F') ^ 95 * U.map (LinearMap.fst k F F') ^ 5 =
      (U ^ 100).map (LinearMap.fst k F F') by rw [map_fst_pow, ← pow_add], constantH_1] at h1
  obtain ⟨a, ha⟩ : ∃ a, finrank k U = 2 * g + 1 + a := ⟨finrank k U - (2 * g + 1), by omega⟩
  obtain ⟨V, hVU, E₁, hV, h_loc_9427, h_arg_2800, h_loc_5112⟩ := ten_variable_degree_induction hS a U ((2 : ℤ) • X.K + 0) E' blo_104 ha h_le_3549 hle_121
  have hV2 := (hinj V hVU).2
  have h2 := hO k F' X' (U.map (LinearMap.snd k F F')) (V.map (LinearMap.snd k F F')) c E' h_loc_10168
    (Submodule.map_mono hVU) (by rw [h_arg_2485, double_le_scaled_pow]; omega) (by rw [h_arg_2485]; omega) h_loc_5112
    (by rw [hV2]; omega) h_arg_5155 h_arg_12391
  rw [← map_snd_pow, ← map_snd_pow, ← map_snd_mul, h_arg_2485] at h2
  have hT : (V ^ 95 * U ^ 5 : Submodule k (F × F')) ≤ U ^ 100 := by
    rw [show U ^ 100 = U ^ 95 * U ^ 5 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hVU 95) le_rfl
  have h3 : ((V ^ 95 * U ^ 5 : Submodule k (F × F')).map (LinearMap.fst k F F')) ≤
      galois_double_theta_translate k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0)) := by
    rw [map_fst_mul, map_fst_pow, map_fst_pow]
    refine (mul_le_mul' ?_ ?_).trans (mul_le_divisor_space_add hL _ _)
    · exact (pow_le_pow_left' h_arg_2800 95).trans (pow_le_divisor_space_nsmul hL E₁ 95)
    · exact (pow_le_pow_left' h_le_3549 5).trans (pow_le_divisor_space_nsmul hL _ 5)
  have : FiniteDimensional k (galois_double_theta_translate k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))) :=
    hL.field_algebra_condition_18 k F _
  have h4 := Submodule.finrank_mono h3
  have h5 := finrank_divisor_le_base_change hL (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))
  have abv_100 := finrank_map_add_le_of_le (LinearMap.fst k F F') hT
  have : FiniteDimensional k (V ^ 95 * U ^ 5 : Submodule k (F × F')) :=
    Submodule.finiteDimensional_of_le hT
  have h7 := Submodule.finrank_map_le (LinearMap.snd k F F') (V ^ 95 * U ^ 5 : Submodule k (F × F'))
  have h0 : (0 : CartierDivisor k F).finrank_adjoin_le_card_of_galois_labels = 0 := Finsupp.sum_zero_index
  simp only [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, h0, hL.algebraic_extension_condition_2 k F X, constantH_1, le_max_iff] at h5 h_loc_9427
  push_cast at *
  omega

end w_arith.IntermediateFieldIndependence_2.Pair
