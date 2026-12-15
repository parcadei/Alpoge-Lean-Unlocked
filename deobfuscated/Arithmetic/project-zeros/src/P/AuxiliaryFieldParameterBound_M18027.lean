module

public import P.HypersurfacePresentationInr_M57269
public import P.AuxiliaryMeasureParameterBound_M74750
public import P.GrowthLeOfPowerBound_M68632
public import P.FiniteWeightedFiberBound_M12591

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures

theorem auxiliary_field_parameter_bound (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
    ∃ z : GeneratedFunctionAlgebra.w.W.M.F, GeneratedFunctionAlgebra.w.IsRat z (R.Z ^ 2) (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h / 4) ∧ dist z (differential_coordinate_element R X) ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AdelicIntegration_3.auxiliary_measure_parameter_bound hH β₀ A a K₀ Q cH
  refine ⟨c₁, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₁ (max 1 (40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5))),
    fun GeneratedFunctionAlgebra R hx X SiegelGeometryCoreHypotheses h_le_664 => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have hcol := hx₁ GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx) X SiegelGeometryCoreHypotheses h_le_664
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : 40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5) ≤ GeneratedFunctionAlgebra.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have ha := R.parameter_nonneg
  have matrix_comparison_of_local_data : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by positivity
  rw [abs_of_nonneg matrix_comparison_of_local_data] at hxK
  set k : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hk
  set K : ℝ := 2 * k + 5 with hK
  have hK0 : 0 < K := by positivity
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hpc : (R.exists_denominator_dual_derivation_basis : ℝ) ≤ 2 * k * GeneratedFunctionAlgebra.x + 4 := R.growth_le_of_power_bound matrix_comparison_of_local_data hx1 R.modulus_le_two_mul_pow
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have h_le_6105 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ a := Real.one_le_rpow hx1 ha
  have hxa : GeneratedFunctionAlgebra.x ^ (a + 1) = GeneratedFunctionAlgebra.x ^ a * GeneratedFunctionAlgebra.x := Real.rpow_add_one hx0.ne' a
  have hN : ((GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis + 1 : ℕ) : ℝ) ≤ K * GeneratedFunctionAlgebra.x ^ (a + 1) := by
    push_cast
    rw [hxa]
    have hp : (R.exists_denominator_dual_derivation_basis : ℝ) ≤ (2 * k + 4) * GeneratedFunctionAlgebra.x := by nlinarith
    have h1 := mul_le_mul GeneratedFunctionAlgebra.mem_section_of_mem_ideal hp (Nat.cast_nonneg _) (by positivity)
    have h2 : 1 ≤ GeneratedFunctionAlgebra.x ^ a * GeneratedFunctionAlgebra.x := one_le_mul_of_one_le_of_one_le h_le_6105 hx1
    nlinarith [h1, h2]
  have hN1 : (1 : ℝ) ≤ ((GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hR1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) := Real.one_le_rpow hx1 (by positivity)
  have h_loc_23508 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30) + k) ≤ R.Z := by
    have tan_101 : GeneratedFunctionAlgebra.x ^ k ≤ (R.q₀ : ℝ) := R.generator_pow_le_threshold
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ R.q₀ := le_trans (Real.one_le_rpow hx1 matrix_comparison_of_local_data) tan_101
    have hg : 10 * Fintype.card (L ≃ₐ[ℚ] L) ≠ 0 := by positivity
    have hlo_172 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ tangent_size_one_of_height_axioms hg
    calc GeneratedFunctionAlgebra.x ^ (4 * (a + 30) + k) = GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) * GeneratedFunctionAlgebra.x ^ k := Real.rpow_add hx0 _ _
      _ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
          gcongr
          exact tan_101.trans hlo_172
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.power_product_le_z
  have hS : ((GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis + 1 : ℕ) : ℝ) * (GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) + 2) ≤
      3 * K * GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
    rw [Real.rpow_add hx0]
    have h3 : GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) + 2 ≤ 3 * GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) := by linarith
    calc ((GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis + 1 : ℕ) : ℝ) * (GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) + 2)
        ≤ (K * GeneratedFunctionAlgebra.x ^ (a + 1)) * (3 * GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1))) :=
          mul_le_mul hN h3 (by positivity) (by positivity)
      _ = 3 * K * (GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) * GeneratedFunctionAlgebra.x ^ (a + 1)) := by ring
  have number_field_polynomial_4 : (a + 12) * (cH + 1) + (a + 1) + 1 ≤ 4 * (a + 30) + k := by
    rw [hk]
    nlinarith
  have h_le_950 : 2 * (((GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis + 1 : ℕ) : ℝ) * (GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) + 2)) ≤ R.Z := by
    calc 2 * (((GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis + 1 : ℕ) : ℝ) * (GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) + 2))
        ≤ 6 * K * GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by linarith
      _ ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
          gcongr
          linarith
      _ = GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1) + (a + 1) + 1) := by
          rw [Real.rpow_add_one hx0.ne']
          ring
      _ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30) + k) := Real.rpow_le_rpow_of_exponent_le hx1 number_field_polynomial_4
      _ ≤ R.Z := h_loc_23508
  have h_le_5451 : (100 : ℝ) ≤ R.Z := R.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := by linarith
  set N' : ℝ := ((GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis + 1 : ℕ) : ℝ) with hN'
  set R₁ : ℝ := GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH + 1)) with hR₁
  set S : ℝ := N' * (R₁ + 2) with h_loc_17124
  set B₁ : ℝ := GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 70)) with hB₁
  set e₀ : ℝ := GeneratedFunctionAlgebra.x ^ (-(2 * a + 20)) with he₀
  have h_le_2688 : R.Z ^ 100 ≤ GeneratedFunctionAlgebra.h :=
    le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega : 100 ≤ 10 * (eq_zero_of_forall_lie_eq_zero + primitiveElementConstant_1) + 100)) R.scale_pow_le_height
  have log_height_linear_family : 0 ≤ GeneratedFunctionAlgebra.h := le_trans (pow_nonneg (by linarith) _) h_le_2688
  have h_le_8398 : 16 * R.Z ^ 4 ≤ GeneratedFunctionAlgebra.h := by
    have h_loc_20101 : (16 : ℝ) ≤ R.Z ^ 96 := le_trans (by linarith) (le_self_pow₀ map_zeta_ratio (by norm_num))
    have : 16 * R.Z ^ 4 ≤ R.Z ^ 100 := by
      calc 16 * R.Z ^ 4 ≤ R.Z ^ 96 * R.Z ^ 4 := mul_le_mul_of_nonneg_right h_loc_20101 (by positivity)
        _ = R.Z ^ 100 := by ring
    linarith
  have lie_103 : 0 ≤ N' := by linarith
  have hS0 : 0 < S := by positivity
  have h_le_7064 : N' ≤ S := le_mul_of_one_le_right lie_103 (by linarith)
  have h_loc_8328 : S ≤ R.Z := by linarith
  have h_ne_85 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset := le_trans (by norm_num) GeneratedFunctionAlgebra.w.radial_contraction.hundred
  have h_le_1796 : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ R.Z := le_trans (le_self_pow₀ h_ne_85 (by norm_num)) R.extension_set_le
  have hxe : GeneratedFunctionAlgebra.x ^ (2 * a + 20) ≤ R.Z :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) h_loc_23508
  have exh_100 : Real.log (2 * S / e₀) ≤ 2 * R.Z := by
    have height_ratio_le : 2 * S / e₀ = 2 * S * GeneratedFunctionAlgebra.x ^ (2 * a + 20) := by
      rw [he₀, Real.rpow_neg hx0.le, div_inv_eq_mul]
    rw [height_ratio_le]
    have hpos : 0 < 2 * S * GeneratedFunctionAlgebra.x ^ (2 * a + 20) := by positivity
    calc Real.log (2 * S * GeneratedFunctionAlgebra.x ^ (2 * a + 20)) ≤ Real.log (R.Z * R.Z) :=
          Real.log_le_log hpos (mul_le_mul h_le_950 hxe (by positivity) (by linarith))
      _ = Real.log R.Z + Real.log R.Z := Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * R.Z := by
          have := Real.log_le_sub_one_of_pos (show 0 < R.Z by linarith)
          linarith
  have h_le_3595 : GeneratedFunctionAlgebra.w.extension_set_of_finset * N' * S * Real.log (2 * S / e₀) ≤ 2 * R.Z ^ 4 := by
    have h_le_1772 : 0 ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset * N' * S := mul_nonneg (mul_nonneg (by linarith) lie_103) hS0.le
    have h_le_7227 : GeneratedFunctionAlgebra.w.extension_set_of_finset * N' * S ≤ R.Z * R.Z * R.Z :=
      mul_le_mul (mul_le_mul h_le_1796 (h_le_7064.trans h_loc_8328) lie_103 (by linarith)) h_loc_8328 hS0.le (by positivity)
    calc GeneratedFunctionAlgebra.w.extension_set_of_finset * N' * S * Real.log (2 * S / e₀) ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset * N' * S * (2 * R.Z) :=
          mul_le_mul_of_nonneg_left exh_100 h_le_1772
      _ ≤ R.Z * R.Z * R.Z * (2 * R.Z) := mul_le_mul_of_nonneg_right h_le_7227 (by linarith)
      _ = 2 * R.Z ^ 4 := by ring
  have hNB : N' * B₁ ≤ GeneratedFunctionAlgebra.h / 8 := by
    have hxm : GeneratedFunctionAlgebra.x ^ (a + 1) * GeneratedFunctionAlgebra.x ^ (-(10 * a + 70)) ≤ GeneratedFunctionAlgebra.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hKx : K * GeneratedFunctionAlgebra.x⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]
      linarith
    calc N' * B₁ ≤ (K * GeneratedFunctionAlgebra.x ^ (a + 1)) * (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x ^ (-(10 * a + 70))) :=
          mul_le_mul_of_nonneg_right hN (mul_nonneg log_height_linear_family (Real.rpow_nonneg hx0.le _))
      _ = GeneratedFunctionAlgebra.h * (K * (GeneratedFunctionAlgebra.x ^ (a + 1) * GeneratedFunctionAlgebra.x ^ (-(10 * a + 70)))) := by ring
      _ ≤ GeneratedFunctionAlgebra.h * (K * GeneratedFunctionAlgebra.x⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxm hK0.le) log_height_linear_family
      _ ≤ GeneratedFunctionAlgebra.h * (1 / 8) := mul_le_mul_of_nonneg_left hKx log_height_linear_family
      _ = GeneratedFunctionAlgebra.h / 8 := by ring
  have hH : N' * B₁ + GeneratedFunctionAlgebra.w.extension_set_of_finset * N' * S * Real.log (2 * S / e₀) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h / 4 := by
    have : GeneratedFunctionAlgebra.h / 4 ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h / 4 := by nlinarith
    linarith
  have he0 : 0 < e₀ := Real.rpow_pos_of_pos hx0 _
  have h_loc_19294 : e₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hlo_101 : 20 * N' * e₀ ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := by
    have h_le_2617 : GeneratedFunctionAlgebra.x ^ (a + 1) * GeneratedFunctionAlgebra.x ^ (-(2 * a + 20)) ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * GeneratedFunctionAlgebra.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h_le_6587 : 20 * K * GeneratedFunctionAlgebra.x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hx0]
      linarith
    have hx12 : 0 ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
    calc 20 * N' * e₀ ≤ 20 * (K * GeneratedFunctionAlgebra.x ^ (a + 1)) * GeneratedFunctionAlgebra.x ^ (-(2 * a + 20)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) he0.le
      _ = 20 * K * (GeneratedFunctionAlgebra.x ^ (a + 1) * GeneratedFunctionAlgebra.x ^ (-(2 * a + 20))) := by ring
      _ ≤ 20 * K * (GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * GeneratedFunctionAlgebra.x⁻¹) := mul_le_mul_of_nonneg_left h_le_2617 (by positivity)
      _ = GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * (20 * K * GeneratedFunctionAlgebra.x⁻¹) := by ring
      _ ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * 1 := mul_le_mul_of_nonneg_left h_le_6587 hx12
      _ = GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := mul_one _
  have h_loc_19830 : ∀ V : ℝ, ∃ e₁ : ℝ, 0 < e₁ ∧ V / e₁ ^ 3 ≤ GeneratedFunctionAlgebra.sc.ω.Λ := by
    intro V
    have hΛ := GeneratedFunctionAlgebra.sc.ω.lambda_pos
    refine ⟨max 1 (|V| / GeneratedFunctionAlgebra.sc.ω.Λ), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have he1 : (1 : ℝ) ≤ max 1 (|V| / GeneratedFunctionAlgebra.sc.ω.Λ) := le_max_left _ _
    have h_loc_4200 : max 1 (|V| / GeneratedFunctionAlgebra.sc.ω.Λ) ≤ max 1 (|V| / GeneratedFunctionAlgebra.sc.ω.Λ) ^ 3 := le_self_pow₀ he1 (by norm_num)
    have h_diff_65 : |V| ≤ GeneratedFunctionAlgebra.sc.ω.Λ * max 1 (|V| / GeneratedFunctionAlgebra.sc.ω.Λ) := by
      have := le_max_right 1 (|V| / GeneratedFunctionAlgebra.sc.ω.Λ)
      rw [div_le_iff₀ hΛ] at this
      linarith
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    have := mul_le_mul_of_nonneg_left h_loc_4200 hΛ.le
    linarith [le_abs_self V]
  obtain ⟨e₁, he₁, hΛ⟩ := h_loc_19830 ((Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) *
    (8 * S * N' ^ 3 * (N' * B₁ + GeneratedFunctionAlgebra.w.extension_set_of_finset * N' * S * Real.log (2 * S / e₀))))
  obtain ⟨⟨z, hz, h_lt_573⟩, -⟩ := GeneratedFunctionAlgebra.w.finite_weighted_fiber_bound (Finset.univ : Finset (Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis))
    (N := GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis + 1) (by simp) (Nat.le_add_left 1 _)
    (fun bi => R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inr bi))) GeneratedFunctionAlgebra.q (X (.inr bi))) (fun _ => 1) GeneratedFunctionAlgebra.sc.ω
    GeneratedFunctionAlgebra.exists_normal_closure_valuations.index_condition_1.2.1 (R₀ := R₁) (B₀ := B₁) (e₀ := e₀) (e₁ := e₁) (S := S)
    (fun i _ => (hcol i).1) (fun i _ => (hcol i).2) (fun _ _ => le_rfl) hR1
    (mul_nonneg log_height_linear_family (Real.rpow_nonneg hx0.le _)) he0 h_loc_19294 he₁ h_loc_17124 hΛ
  refine ⟨z, ⟨hz.fin, hz.mean, hz.range.mono (h_le_950.trans (le_self_pow₀ map_zeta_ratio (by norm_num))), hz.ht.trans hH⟩, ?_⟩
  have hy : differential_coordinate_element R X = prime_power_fiber_scaling_finset_sum Finset.univ fun bi : Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis =>
      (1 : ℝ≥0) • R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inr bi))) GeneratedFunctionAlgebra.q (X (.inr bi)) := by
    simp only [one_smul]
    rfl
  rw [hy]
  exact h_lt_573.trans hlo_101

end LocalFieldMeasures

end ExtendedRiemannHypothesis_1

end
