module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAbsoluteValue

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem absolute_value_extension_estimate : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c : ℕ) (B : ℝ)
    (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ →
      (R.L' p).preserves_product_and_polynomial * (R.L' p).g.η + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * (R.L' p).g.η) ≤
        8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have exi_115 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp exi_115
  refine ⟨x₀, ?_⟩
  intro eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B GeneratedFunctionAlgebra R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ GeneratedFunctionAlgebra.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have hxpos : 0 < GeneratedFunctionAlgebra.x := by linarith
  have h_loc_23286 : 2 ≤ Real.log GeneratedFunctionAlgebra.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.parameter_nonneg
  have h_mem_1800 : (1 : ℝ) ≤ cH := by exact_mod_cast R.one_le_height_constant
  set CartierOperator : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with h_le_745
  set ReductionBounds : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have h_le_4953 : 1 ≤ CartierOperator := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    linarith
  have h_le_3633 : 0 ≤ |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_le_5703 : 0 ≤ |CartierOperator| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_le_588 : 3 * (|CartierOperator| * Real.log GeneratedFunctionAlgebra.x) + |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x + 3 ≤ GeneratedFunctionAlgebra.x := by
    have e : (3 * |CartierOperator| + |ReductionBounds|) * Real.log GeneratedFunctionAlgebra.x = 3 * (|CartierOperator| * Real.log GeneratedFunctionAlgebra.x) + |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x := by ring
    linarith
  have h_le_6808 : GeneratedFunctionAlgebra.x ≤ R.q₀ := by
    have h1 : GeneratedFunctionAlgebra.x ^ (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ CartierOperator := Real.rpow_le_rpow_of_exponent_le hx1 h_le_4953
    rw [Real.rpow_one] at h1
    exact h1.trans R.generator_pow_le_threshold
  have h_loc_14375 : (0 : ℝ) < R.q₀ := by linarith
  have h_loc_3603 : 2 ≤ Real.log R.q₀ := h_loc_23286.trans (Real.log_le_log hxpos h_le_6808)
  intro p hP
  have h_loc_7020 : (R.L' p).N₁ = ⌈GeneratedFunctionAlgebra.x ^ (2 * (a + 30))⌉₊ := R.local_parameter_eq_ceil_pow p.1 p.2
  have h_loc_2344 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * GeneratedFunctionAlgebra.x ^ (a + 30)⌉₊ := R.prime_scale_eq_ceil p.1 p.2
  rw [hP] at h_loc_2344
  have h_loc_2841 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log R.q₀ := by
    rw [← hP]; exact (R.L' p).relation_term_weight
  have h_loc_5 : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).preserves_product_and_polynomial := (R.L' p).canonical_order_change_frame
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).exp_le_pow_mul_exp
  have h_loc_20 : (R.L' p).arithmetic_measure_constant = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have h_le_2848 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).two_le_threshold
  have h_loc_6556 : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).one_le_initial_index
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set valuation_specialization_of_integral_generator : ℝ := ((R.L' p).preserves_product_and_polynomial : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with h_arg_14563
  set t : ℝ := GeneratedFunctionAlgebra.x ^ (a + 30) with ht
  have h_lt_11 : 0 < Real.log R.q₀ := by linarith
  have h_lt_154 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_loc_2841 ▸ h_lt_11
    exact pos_of_mul_pos_right h0 (by positivity)
  have h_le_674 : Real.log R.q₀ * t ≤ m1 := by rw [hm1, h_loc_2344]; exact Nat.le_ceil _
  have h_le_2087 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h_le_674 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log R.q₀ * t) = n1 * η * t * Real.log R.q₀ := by ring
    have e2 : n1 * η * m1 = 1 * Real.log R.q₀ := by rw [← h_loc_2841]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h h_lt_11
  have h_loc_16117 : GeneratedFunctionAlgebra.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : GeneratedFunctionAlgebra.x ^ ((60 : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, h_loc_7020]
    exact h1.trans (Nat.le_ceil _)
  have h_loc_12435 : valuation_specialization_of_integral_generator * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * valuation_specialization_of_integral_generator := by rw [h_loc_5]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) parabolic_lie_automorphism_exp_of_nilpotent_ad
    rw [Real.log_exp, hK] at h
    linarith
  have h_lt_305 : 0 < R.Z := by linarith [R.number_field_measure_eq]
  have h_loc_24871 : Real.log R.Z ≤ |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x := by
    have h := Real.log_le_log h_lt_305 R.generated_space_le_of_mem
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have h_loc_7164 : (0 : ℝ) < GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by positivity
  have h_lt_1056 : 0 < n1 := by linarith
  have ten_101 : GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ GeneratedFunctionAlgebra.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : valuation_specialization_of_integral_generator * η * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : valuation_specialization_of_integral_generator * η * n1 ≤ GeneratedFunctionAlgebra.x := by linarith
    have h2 : valuation_specialization_of_integral_generator * η * n1 * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 h_loc_7164.le]
    have h3 : valuation_specialization_of_integral_generator * η * GeneratedFunctionAlgebra.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 h_lt_1056
  have hu1 : 1 ≤ GeneratedFunctionAlgebra.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have blo_104 : (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (a + 3))
    linarith
  have hut : GeneratedFunctionAlgebra.x ^ (a + 3) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).arithmetic_measure_constant + 2 * η ≤ 2 * (n1 * η) := by
    rw [h_loc_20]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left h_lt_154.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * η) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ 4 := by
    have hlo_200 : 0 ≤ (R.L' p).arithmetic_measure_constant + 2 * η := by
      rw [h_loc_20]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) h_lt_154.le
      linarith
    calc (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * η) * GeneratedFunctionAlgebra.x ^ (27 : ℕ)
        ≤ (2 * GeneratedFunctionAlgebra.x ^ (a + 3)) * (2 * (n1 * η)) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (GeneratedFunctionAlgebra.x ^ (a + 3) * GeneratedFunctionAlgebra.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) = 8 / GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ h_loc_7164]
  have e : (valuation_specialization_of_integral_generator * η + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * η)) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) =
      valuation_specialization_of_integral_generator * η * GeneratedFunctionAlgebra.x ^ (27 : ℕ) + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * η) * GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith

end ExtendedRiemannHypothesis_1.GaloisAbsoluteValue
