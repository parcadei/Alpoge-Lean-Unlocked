import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

theorem mem_valuation_subring_of_pow_mem {K : Type} [Field K] (P : ValuationSubring K) (a : K) (m : ℕ)
    (hm : m ≠ 0) (ha : a ^ m ∈ P) : a ∈ P := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rwa [map_pow, pow_le_one_iff hm] at ha

theorem valuation_of_two_generators {κ K K' : Type} [Field κ] [Field K] [Field K'] [Algebra κ K]
    [Algebra K K'] [Algebra κ K'] [IsScalarTower κ K K'] (G : κ[X]) (x y f : K) (w : K') (n : ℕ)
    (hn : 0 < n) (hxy : IntermediateField.adjoin κ {x, y} = ⊤) (hy : y ^ 2 = aeval x G)
    (hw : w ^ n = algebraMap K K' f) (hgen : K⟮w⟯ = ⊤) :
    FiniteDimensional κ⟮algebraMap K K' x⟯ K' := by
  set ι : K →ₐ[κ] K' := IsScalarTower.toAlgHom κ K K' with hι
  set φ := algebraMap K K' x with hφ
  set E := κ⟮φ⟯ with hE
  have h_loc_18430 : φ ∈ E := IntermediateField.mem_adjoin_simple_self κ φ
  have h_loc_4304 : ι x = φ := rfl
  have h_loc_90 : ι y = algebraMap K K' y := rfl
  have hyI : IsIntegral E (algebraMap K K' y) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have h1 : algebraMap E K' (aeval (⟨φ, h_loc_18430⟩ : E) G) = aeval φ G := by
      rw [IntermediateField.algebraMap_apply]
      exact (aeval_algHom_apply E.val (⟨φ, h_loc_18430⟩ : E) G).symm
    have h2 : algebraMap K K' y ^ 2 = aeval φ G := by
      rw [← h_loc_90, ← map_pow, hy, ← aeval_algHom_apply, h_loc_4304]
    rw [h2, ← h1]
    exact isIntegral_algebraMap
  have is_unit_of_matrix_base_change : ∀ z : K, algebraMap K K' z ∈ IntermediateField.adjoin κ {φ, algebraMap K K' y} := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ {x, y} := hxy ▸ IntermediateField.mem_top
    have h3 : ι z ∈ (IntermediateField.adjoin κ {x, y}).map ι := ⟨z, hz, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_pair, h_loc_4304, h_loc_90] at h3
  have hfI : IsIntegral E (algebraMap K K' f) := by
    have h_loc_15579 := IntermediateField.adjoin.finiteDimensional hyI
    have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
        (E⟮algebraMap K K' y⟯).restrictScalars κ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨φ, h_loc_18430⟩ : E)
      · exact IntermediateField.mem_adjoin_simple_self E _
    have hm : algebraMap K K' f ∈ E⟮algebraMap K K' y⟯ := hle (is_unit_of_matrix_base_change f)
    have h4 : IsIntegral E (⟨_, hm⟩ : E⟮algebraMap K K' y⟯) := IsIntegral.of_finite E _
    exact IntermediateField.isIntegral_iff.1 h4
  have hwI : IsIntegral E w := IsIntegral.of_pow hn (hw ▸ hfI)
  have hfd : FiniteDimensional E E⟮algebraMap K K' y, w⟯ :=
    IntermediateField.finiteDimensional_adjoin_pair hyI hwI
  have szp_100 : ∀ z : K', z ∈ E⟮algebraMap K K' y, w⟯ := by
    let M : IntermediateField K K' :=
      ((E⟮algebraMap K K' y, w⟯).restrictScalars κ).toSubfield.toIntermediateField (fun z => by
        have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
            (E⟮algebraMap K K' y, w⟯).restrictScalars κ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro u (rfl | rfl)
          · exact IntermediateField.algebraMap_mem _ (⟨φ, h_loc_18430⟩ : E)
          · exact IntermediateField.subset_adjoin E _ (by simp)
        exact hle (is_unit_of_matrix_base_change z))
    have h_mem_1975 : w ∈ M := IntermediateField.subset_adjoin E _ (by simp)
    have hle : K⟮w⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.2 h_mem_1975
    intro z
    have hz : z ∈ M := hle (hgen ▸ IntermediateField.mem_top)
    exact hz
  have htop : E⟮algebraMap K K' y, w⟯ = ⊤ := eq_top_iff.2 fun z _ => szp_100 z
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem number_field_absolute_value_estimate_8 : uniform_place_bound := by
  intro b exists_convex_equivariant_parametrization exists_etale_chart_auxiliary phase_congruence_action dimension_complex_pi κ K K' _ _ _ _ _ _ _ n t x y h_loc_14232 hn hnd hH
  have abv_100 : (6 : κ) ≠ 0 := left_ne_zero_of_mul hnd
  have ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := right_ne_zero_of_mul hnd
  have hK : rational_bivariate_degree_condition κ K 2 := b.radical_valuation_bound κ K 2 (theta_coordinate_products t) x y ((b.radical_extension_eq κ t abv_100).1 ht) hH
  obtain ⟨⟨i, j, height_ratio_le, hoff⟩, q, ⟨s, hs⟩, tan_101, tangent_size_one_of_height_axioms⟩ := dimension_complex_pi κ K t x y hnd hH
  set f := exists_ring_model_of_galois_rat_func (algebraMap κ K t) x y with hf
  have form_nonneg_of_mem : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨hi1, -, -, hif, differentiable_matrix_germ, h_loc_3077, h_arg_4495⟩ := height_ratio_le
    have eq_zero_of_rat_mul_integral : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, HahnSeries.order_zero] at hif
      norm_num at hif
    intro d h hd hdn heq
    have log_height_linear_family : h ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at heq
      exact eq_zero_of_rat_mul_integral (pow_eq_zero_iff (by omega) |>.1 heq.symm)
    have h_loc_11950 : ∀ l : K →ₐ[κ] κ⸨X⸩, (2 * n : ℕ) * (l h).order = (2 * d : ℕ) * (l f).order := by
      intro l
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← HahnSeries.order_pow, ← HahnSeries.order_pow, ← map_pow,
        ← map_pow, heq]
    have h_loc_24482 := h_loc_11950 j
    have h_loc_16264 := h_loc_11950 i
    rw [differentiable_matrix_germ] at h_loc_24482
    rw [hif] at h_loc_16264
    push_cast at h_loc_24482 h_loc_16264
    set lift_variable_index := (j h).order
    set mul_vec_mem_ideal_1 := (i h).order
    have hnz : (0 : ℤ) < n := by exact_mod_cast form_nonneg_of_mem
    have h_lt_573 : (0 : ℤ) < d := by exact_mod_cast hd
    have h_loc_7311 : (d : ℤ) < n := by exact_mod_cast hdn
    have h_loc_6578 : (n : ℤ) * lift_variable_index = -4 * d := by linarith
    have h_loc_24767 : (n : ℤ) * mul_vec_mem_ideal_1 = 4 * d := by linarith
    have hsum : mul_vec_mem_ideal_1 = -lift_variable_index := by
      have : (n : ℤ) * (mul_vec_mem_ideal_1 + lift_variable_index) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · omega
    have hneg : lift_variable_index < 0 := by nlinarith
    have hgt : -4 < lift_variable_index := by nlinarith
    have hPf : ∀ P : ValuationSubring K, (∀ a, algebraMap κ K a ∈ P) → (∃ y ∈ P, (i y).order < 0) →
        (∃ y ∈ P, (j y).order < 0) → h ∈ P ∧ h⁻¹ ∈ P := by
      intro P hP hPi h_loc_21592
      refine ⟨mem_valuation_subring_of_pow_mem P h (2 * n) (by omega) ?_,
        mem_valuation_subring_of_pow_mem P h⁻¹ (2 * n) (by omega) ?_⟩
      · rw [heq]; exact P.pow_mem (h_loc_3077 P hP hPi h_loc_21592) _
      · rw [inv_pow, heq, ← inv_pow]; exact P.pow_mem (h_arg_4495 P hP hPi h_loc_21592) _
    have hPL := (b.absolute_value_extension_laws κ K 2 i hK hi1).2
    have h_loc_16984 : regular_at_laurent_place j h := by
      intro P hP h_loc_21592
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact (hPf P hP hPi h_loc_21592).1
      · push Not at hPi
        exact hPL P hP hPi h (by omega)
    obtain ⟨h1, h2⟩ := hoff h h_loc_16984
    have h3 : lift_variable_index = -3 := by omega
    have hg : regular_at_laurent_place j (f * h⁻¹) := by
      intro P hP h_loc_21592
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact mul_mem (h_loc_3077 P hP hPi h_loc_21592) (hPf P hP hPi h_loc_21592).2
      · push Not at hPi
        refine hPL P hP hPi _ ?_
        have := HahnSeries.order_mul ((map_ne_zero i).2 (mul_ne_zero eq_zero_of_rat_mul_integral (inv_ne_zero log_height_linear_family)))
          ((map_ne_zero i).2 log_height_linear_family)
        rw [← map_mul, inv_mul_cancel_right₀ log_height_linear_family, hif] at this
        push_cast at this
        omega
    have := HahnSeries.order_mul ((map_ne_zero j).2 (mul_ne_zero eq_zero_of_rat_mul_integral (inv_ne_zero log_height_linear_family)))
      ((map_ne_zero j).2 log_height_linear_family)
    rw [← map_mul, inv_mul_cancel_right₀ log_height_linear_family, differentiable_matrix_germ] at this
    push_cast at this
    exact (hoff _ hg).1 (by omega)
  · obtain ⟨j', h_arg_13838, -, -⟩ := exists_etale_chart_auxiliary κ K K' n f w q 1 hn hw one_ne_zero tan_101 (by rw [tangent_size_one_of_height_axioms, one_pow])
    have hunif : ∃ s', (j' s').order = 1 := ⟨algebraMap K K' s, by rw [h_arg_13838, hs]⟩
    have hfd := valuation_of_two_generators (theta_coordinate_products t) x y f w n form_nonneg_of_mem hH.2.2 hH.2.1 hw.1 hw.2.1
    obtain ⟨g', hg'⟩ := exists_convex_equivariant_parametrization κ K' (algebraMap K K' x) j' hfd hunif
    have he := phase_congruence_action κ K K' 2 g' n 4 f w i j h_loc_14232 hn hK height_ratio_le hw hg'
    have e : 2 * n + 1 - n.gcd 4 = g' := by omega
    rwa [e]

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
