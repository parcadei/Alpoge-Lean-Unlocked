module
public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAsymptotics.GaloisMetricCone

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem eventually_preserves_polynomials : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c : ℕ) (B : ℝ)
    (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p : R.supp,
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
  have h_le_3633 : 0 ≤ |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_le_5703 : 0 ≤ |CartierOperator| * Real.log GeneratedFunctionAlgebra.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_le_588 : 3 * (|CartierOperator| * Real.log GeneratedFunctionAlgebra.x) + |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x + 3 ≤ GeneratedFunctionAlgebra.x := by
    have e : (3 * |CartierOperator| + |ReductionBounds|) * Real.log GeneratedFunctionAlgebra.x = 3 * (|CartierOperator| * Real.log GeneratedFunctionAlgebra.x) + |ReductionBounds| * Real.log GeneratedFunctionAlgebra.x := by ring
    linarith
  intro p
  have h_loc_7020 : (R.L' p).N₁ = ⌈GeneratedFunctionAlgebra.x ^ (2 * (a + 30))⌉₊ := R.local_parameter_eq_ceil_pow p.1 p.2
  have h_loc_2344 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * GeneratedFunctionAlgebra.x ^ (a + 30)⌉₊ := R.prime_scale_eq_ceil p.1 p.2
  have h_loc_2841 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).relation_term_weight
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
  have h_lt_11 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_lt_154 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_loc_2841 ▸ h_lt_11
    exact pos_of_mul_pos_right h0 (by positivity)
  have h_le_674 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, h_loc_2344]; exact Nat.le_ceil _
  have h_le_2087 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h_le_674 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← h_loc_2841]; ring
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


theorem height_le_of_sum_bounds {x G exists_preimage_of_mem_degree_zero I P exists_integral_commutator_expansion r n : ℝ} (hx : 1 ≤ x) (hne_106 : 0 ≤ G) (hG : 320 * G ≤ x) (h_ne_zero_861 : 0 ≤ exists_preimage_of_mem_degree_zero)
    (hI : 1 ≤ I) (hP0 : 0 < P) (hP : P ≤ 2 * I * x) (h_lt_888 : 0 ≤ exists_integral_commutator_expansion) (h_loc_19016 : exists_integral_commutator_expansion ≤ 10 * x ^ (-27 : ℝ))
    (hr0 : 0 ≤ r) (hr : r ≤ 2 * x ^ 2) (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ 2 * x) :
    G * (r * n * exists_preimage_of_mem_degree_zero * exists_integral_commutator_expansion) ≤ I * exists_preimage_of_mem_degree_zero * x ^ (-8 : ℝ) / (4 * P) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x ^ (-27 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_loc_9582 : x ^ (-8 : ℝ) = x ^ (-27 : ℝ) * x ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  have hx2 : 0 ≤ 2 * x ^ 2 := by positivity
  have h1 : r * n ≤ (2 * x ^ 2) * (2 * x) := mul_le_mul hr hn form_nonneg_of_mem hx2
  have h2 : r * n * exists_preimage_of_mem_degree_zero ≤ (2 * x ^ 2) * (2 * x) * exists_preimage_of_mem_degree_zero := mul_le_mul_of_nonneg_right h1 h_ne_zero_861
  have h3 : r * n * exists_preimage_of_mem_degree_zero * exists_integral_commutator_expansion ≤ (2 * x ^ 2) * (2 * x) * exists_preimage_of_mem_degree_zero * (10 * x ^ (-27 : ℝ)) :=
    mul_le_mul h2 h_loc_19016 h_lt_888 (mul_nonneg (mul_nonneg hx2 (by linarith)) h_ne_zero_861)
  have h4 : G * (r * n * exists_preimage_of_mem_degree_zero * exists_integral_commutator_expansion) ≤ G * ((2 * x ^ 2) * (2 * x) * exists_preimage_of_mem_degree_zero * (10 * x ^ (-27 : ℝ))) :=
    mul_le_mul_of_nonneg_left h3 hne_106
  have hI0 : 0 < I := by linarith
  have hnum : 0 ≤ I * exists_preimage_of_mem_degree_zero * x ^ (-8 : ℝ) := by
    rw [h_loc_9582]; exact mul_nonneg (mul_nonneg hI0.le h_ne_zero_861) (mul_nonneg hu0.le (pow_nonneg hx0.le _))
  have h5 : I * exists_preimage_of_mem_degree_zero * x ^ (-8 : ℝ) / (8 * I * x) ≤ I * exists_preimage_of_mem_degree_zero * x ^ (-8 : ℝ) / (4 * P) :=
    div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
  have abv_100 : I * exists_preimage_of_mem_degree_zero * x ^ (-8 : ℝ) / (8 * I * x) = exists_preimage_of_mem_degree_zero * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    rw [h_loc_9582]
    field_simp
  have h7 : 320 * G * x ^ 3 ≤ x ^ 18 := by
    have h_le_2650 : x ≤ x ^ 15 := le_self_pow₀ hx (by norm_num)
    calc 320 * G * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ x ^ 15 * x ^ 3 := mul_le_mul_of_nonneg_right h_le_2650 (by positivity)
      _ = x ^ 18 := by ring
  have h_loc_504 : 0 ≤ exists_preimage_of_mem_degree_zero * x ^ (-27 : ℝ) := mul_nonneg h_ne_zero_861 hu0.le
  have h_loc_102 := mul_le_mul_of_nonneg_left h7 h_loc_504
  have hlo_156 : G * ((2 * x ^ 2) * (2 * x) * exists_preimage_of_mem_degree_zero * (10 * x ^ (-27 : ℝ))) ≤ exists_preimage_of_mem_degree_zero * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    nlinarith [h_loc_102]
  linarith

end ExtendedRiemannHypothesis_1.GaloisAsymptotics.GaloisMetricCone

namespace ExtendedRiemannHypothesis_1.GaloisAsymptotics

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_uniform_auxiliary_threshold :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p ∈ R.selected_support,
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((R.r' : ℝ) * GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.a₀ *
          (2 * ((R.L' p).N₁ * (R.L' p).g.η) * Real.log GeneratedFunctionAlgebra.x + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).arithmetic_measure_constant +
            (R.L' p).preserves_product_and_polynomial * (R.L' p).g.η)) ≤
        GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨x₁, hx₁⟩ := GaloisMetricCone.eventually_preserves_polynomials (L := L) β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have hlo : (fun x : ℝ => 3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have exi_115 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧ 320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ x ∧
      3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2),
      Filter.eventually_ge_atTop (320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))] with x hx hx2 h_loc_22605
    refine ⟨hx2, h_loc_22605, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp exi_115
  refine ⟨max x₁ x₂, ?_⟩
  intro GeneratedFunctionAlgebra R hx p hp
  obtain ⟨hxe, h_loc_22605, hxl⟩ := hx₂ _ (le_trans (le_max_right _ _) hx)
  have hb := hx₁ eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx) p
  have hx3 : 3 ≤ GeneratedFunctionAlgebra.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := by linarith
  have hxpos : 0 < GeneratedFunctionAlgebra.x := by linarith
  have h_le_1420 : 2 ≤ Real.log GeneratedFunctionAlgebra.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have h_le_3364 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have ha := R.parameter_nonneg
  have h_mem_1800 : (1 : ℝ) ≤ cH := by exact_mod_cast R.one_le_height_constant
  have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
  have h_loc_2344 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * GeneratedFunctionAlgebra.x ^ (a + 30)⌉₊ := R.prime_scale_eq_ceil p.1 p.2
  have h_loc_2841 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).relation_term_weight
  have h_le_2848 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).two_le_threshold
  have h_lt_11 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_lt_154 : 0 < (R.L' p).g.η := (R.L' p).g.inv_sq_pos
  have h_le_2087 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * GeneratedFunctionAlgebra.x ^ (a + 30) ≤ 1 := by
    have h_le_674 : Real.log ((p.1.1.P : ℕ) : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [h_loc_2344]; exact Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left h_le_674
      (by positivity : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η)
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((p.1.1.P : ℕ) : ℝ) * GeneratedFunctionAlgebra.x ^ (a + 30)) =
        ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * GeneratedFunctionAlgebra.x ^ (a + 30) * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by
      rw [← h_loc_2841]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h h_lt_11
  have homogeneous_pred : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
    have h_loc_7164 : (0 : ℝ) < GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by positivity
    have h_loc_20446 : GeneratedFunctionAlgebra.x ^ (28 : ℕ) ≤ GeneratedFunctionAlgebra.x ^ (a + 30) := by
      have h1 : GeneratedFunctionAlgebra.x ^ ((28 : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (a + 30) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
      rwa [Real.rpow_natCast] at h1
    have h_loc_13935 : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η := by positivity
    have hk : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℕ) ≤ 1 := by
      have e : GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℕ) = GeneratedFunctionAlgebra.x ^ (28 : ℕ) := by ring
      calc ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℕ)
          ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (27 : ℕ) := by gcongr
        _ = ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * GeneratedFunctionAlgebra.x ^ (28 : ℕ) := by rw [mul_assoc _ GeneratedFunctionAlgebra.x, e]
        _ ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * GeneratedFunctionAlgebra.x ^ (a + 30) := mul_le_mul_of_nonneg_left h_loc_20446 h_loc_13935
        _ ≤ 1 := h_le_2087
    have h_loc_314 : GeneratedFunctionAlgebra.x ^ (-27 : ℝ) = (GeneratedFunctionAlgebra.x ^ (27 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; norm_num
    rw [h_loc_314, ← one_div, le_div_iff₀ h_loc_7164]
    exact hk
  have h_loc_16021 : (0 : ℝ) ≤ (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hlen0 : 0 ≤ (R.L' p).arithmetic_measure_constant := by
    have e : (R.L' p).arithmetic_measure_constant = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
    rw [e]; exact mul_nonneg (by linarith) h_lt_154.le
  have h_lt_888 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log GeneratedFunctionAlgebra.x +
      (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).arithmetic_measure_constant + ((R.L' p).preserves_product_and_polynomial : ℝ) * (R.L' p).g.η := by
    have h1 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log GeneratedFunctionAlgebra.x := by positivity
    have h2 : 0 ≤ (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).arithmetic_measure_constant := mul_nonneg h_loc_16021 hlen0
    have h3 : 0 ≤ ((R.L' p).preserves_product_and_polynomial : ℝ) * (R.L' p).g.η := by positivity
    linarith
  have h_loc_19016 : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log GeneratedFunctionAlgebra.x +
      (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).arithmetic_measure_constant + ((R.L' p).preserves_product_and_polynomial : ℝ) * (R.L' p).g.η ≤
      10 * GeneratedFunctionAlgebra.x ^ (-27 : ℝ) := by
    have h_le_5635 : 0 ≤ (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := mul_nonneg h_loc_16021 (by linarith)
    have e : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log GeneratedFunctionAlgebra.x =
        2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log GeneratedFunctionAlgebra.x) := by ring
    have e2 : (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).arithmetic_measure_constant + 2 * (R.L' p).g.η) =
        (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).arithmetic_measure_constant + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := by ring
    rw [e2] at hb
    rw [e]
    linarith
  have pol_110 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := by linarith [GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power]
  have h_le_3732 : 1 ≤ GeneratedFunctionAlgebra.h := le_trans (one_le_pow₀ pol_110) GeneratedFunctionAlgebra.exists_normal_closure_valuations.scale_pow_le_2
  have h_ne_zero_861 : 0 ≤ GeneratedFunctionAlgebra.a₀ := by unfold ArithmeticEstimateData.a₀; positivity
  have hr : (R.r' : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 := by
    have h_loc_16353 : 1 ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
    have h_le_1780 : 1 ≤ GeneratedFunctionAlgebra.sc.lo := le_trans (one_le_pow₀ h_loc_16353) GeneratedFunctionAlgebra.exists_normal_closure_valuations.lower_scale_ge
    have tan_101 : (1 : ℝ) ≤ (R.q₀ : ℝ) := by exact_mod_cast R.base_prime.one_lt.le
    have h_loc_13823 : (5 : ℝ) ≤ Q := by exact_mod_cast R.five_le_q
    have h_lt_1225 : (Q : ℝ) ^ R.r' ≤ GeneratedFunctionAlgebra.q := by
      have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ tan_101) (one_le_pow₀ h_le_1780)
      have h2 : (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [← mul_assoc] at h2
      exact h2.trans R.scale_product_le
    have h_loc_2990 : 1 ≤ Real.log Q := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h_lt_421 : (0 : ℝ) < Q := by linarith
    have h3 := Real.log_le_log (by positivity) h_lt_1225
    rw [Real.log_pow] at h3
    have h4 : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) h_loc_2990
    linarith [GeneratedFunctionAlgebra.log_modulus_le]
  have hn : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x := by
    rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hcard : Fintype.card R.FinitePadicDifferentialData = GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis := by
    simp [AuxiliaryParameterBounds.FinitePadicDifferentialData, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h_le_6503 : (GeneratedFunctionAlgebra.N : ℝ) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin GeneratedFunctionAlgebra.N)))
      (t := (Finset.univ : Finset (Fin GeneratedFunctionAlgebra.I))) (f := GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul) (fun _ _ => Finset.mem_univ _)
    have e : (GeneratedFunctionAlgebra.N : ℝ) = ((Finset.univ : Finset (Fin GeneratedFunctionAlgebra.N)).card : ℝ) := by simp
    rw [e, h]
    push_cast
    calc ∑ b : Fin GeneratedFunctionAlgebra.I, ((Finset.univ.filter fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b).card : ℝ)
        ≤ ∑ _b : Fin GeneratedFunctionAlgebra.I, GeneratedFunctionAlgebra.x := Finset.sum_le_sum fun b _ => GeneratedFunctionAlgebra.fiber_card_le_1 b
      _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := by simp
  have h_lt_577 : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) GeneratedFunctionAlgebra.log_bound_6
  have h_loc_3537 : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.initial_bound_pos_1
  have h_lt_1042 : 0 < R.exists_integral_tuple_of_valuation_bound := by unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound; exact div_pos h_lt_577 (by linarith)
  have h_le_2373 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 10 := by
    unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
    have := div_le_self h_lt_577.le h_loc_3537
    linarith [GeneratedFunctionAlgebra.scale_eq_4]
  have number_field_polynomial_4 : (1 : ℝ) ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have h_loc_23657 := R.generator_pow_le_threshold
  have h_le_7927 := R.modulus_le_two_mul_pow
  have hxE : 0 < GeneratedFunctionAlgebra.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := Real.rpow_pos_of_pos hxpos _
  have h_le_3520 : 2 ≤ R.section_induced_morphism := by
    unfold AuxiliaryParameterBounds.section_induced_morphism
    have h := Real.log_le_log hxE h_loc_23657
    rw [Real.log_rpow hxpos] at h
    nlinarith
  have h_le_2081 : R.section_induced_morphism ≤ Real.log 2 + |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log GeneratedFunctionAlgebra.x := by
    unfold AuxiliaryParameterBounds.section_induced_morphism
    have h_lt_1326 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
    have h := Real.log_le_log h_lt_1326 h_le_7927
    rw [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hxpos] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self ((a + 12) * (cH : ℝ) + 10 * (a + 8))) (by linarith : (0 : ℝ) ≤ Real.log GeneratedFunctionAlgebra.x)
    linarith
  have hpc : (R.exists_denominator_dual_derivation_basis : ℝ) ≤ 3 * R.section_induced_morphism := by
    unfold AuxiliaryParameterBounds.exists_denominator_dual_derivation_basis
    exact integrable_scale_le_three_mul h_lt_1042 h_le_2373 h_le_3520
  have h_le_8730 : 1 ≤ R.exists_denominator_dual_derivation_basis := by unfold AuxiliaryParameterBounds.exists_denominator_dual_derivation_basis log_interval_count; omega
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have hP0 : (0 : ℝ) < (Fintype.card R.FinitePadicDifferentialData : ℝ) := by
    rw [hcard]
    have : 1 ≤ GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := R.I_pos; omega) (by omega))
    exact_mod_cast (by omega : 0 < GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis)
  have hP : (Fintype.card R.FinitePadicDifferentialData : ℝ) ≤ 2 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := by
    rw [hcard]
    push_cast
    have h3 : 3 * R.section_induced_morphism ≤ GeneratedFunctionAlgebra.x := by linarith
    have : (GeneratedFunctionAlgebra.I : ℝ) * R.exists_denominator_dual_derivation_basis ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := mul_le_mul_of_nonneg_left (hpc.trans h3) (Nat.cast_nonneg _)
    linarith
  exact GaloisMetricCone.height_le_of_sum_bounds hx1 (Nat.cast_nonneg _) h_loc_22605 h_ne_zero_861 hI1 hP0 hP h_lt_888 h_loc_19016 (Nat.cast_nonneg _) hr
    (Nat.cast_nonneg _) hn

end ExtendedRiemannHypothesis_1.GaloisAsymptotics

end
