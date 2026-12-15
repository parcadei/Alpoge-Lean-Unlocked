import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace local_factor_prime_condition
variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}
structure RankLevelSizeBounds (L : ArithmeticScaleData A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.ThetaAdditionLaw ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤ Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  analytic_component_size : 2 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.local_log_height ∧ L.h ≤ L.top ∧ (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.local_log_height + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * prime_measure_bound L.S.c₀ (K + 2) L.ρ (K + 2) + (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * prime_field_constant A.F ≤ L.h ∧
    k * L.top + prime_counting_scale L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.auxiliary_matrix_minor ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  prime_density_constant : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η + ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.prime_density_constant ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  polynomial_and_ideal_conditions : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤ k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧ r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε

set_option maxHeartbeats 1000000 in
theorem deg_101 (h : L.ScaleSeparationBounds) : RankLevelSizeBounds L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, scaled_observable_preserves_invariant_tensors, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩, ⟨sz, -, H1, x⟩, ⟨-, dl, auxiliary_matrix_minor, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have dedekind_valuation_condition_1 : (1 : ℝ) ≤ L.U := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ dedekind_valuation_condition_1 hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ dedekind_valuation_condition_1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have prime_bound_of_valuation_reduction : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have analytic_compatibility : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (analytic_compatibility.trans (pow_le_pow_right₀ dedekind_valuation_condition_1 hi))
  have exists_add_hom_ne_zero_on_family : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lam_fst : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have h_le_8477 : L.x ≤ L.J := le_trans (le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have complex_sequence_estimate : 1 ≤ L.J := by linarith
  have weierstrass_invariants_and_torsion_mem : m * L.ρ ≤ L.S.ThetaAdditionLaw := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have h_loc_7769 : (m : ℝ) * L.ρ ≤ L.S.ThetaAdditionLaw := by exact_mod_cast weierstrass_invariants_and_torsion_mem
  have exi_138 : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    le_trans (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 9 by norm_num)]) (le_mul_of_one_le_right (by positivity) lam_fst)
  have h_loc_8961 : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have rho_eq_of_mem_level_two : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have maximal_valuation_difference : (1 : ℝ) ≤ L.S.ThetaAdditionLaw := by exact_mod_cast L.S.one_le
  have c0 := L.S.exists_bihomogeneous_coordinates.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ThetaAdditionLaw : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_7769 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ThetaAdditionLaw → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have first_variable_not_mem_ideal : 0 ≤ L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3 := by positivity
  have eta_100 : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have h_loc_17681 : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have blo_104 : L.J ≤ L.h := by
    rw [ArithmeticScaleData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ dedekind_valuation_condition_1 (show 3 ≤ 30 by norm_num)).trans lam).trans
      (le_self_pow₀ lam_fst two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [ArithmeticScaleData.top, ArithmeticScaleData.h]; field_simp
  have local_log_height : L.local_log_height = (L.U : ℝ) ^ 2 * L.h := by rw [ArithmeticScaleData.local_log_height, ArithmeticScaleData.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have adjoint_relation_of_local_coordinates : 0 ≤ L.top := h0.trans hT
  have h_loc_22736 : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ complex_sequence_estimate two_ne_zero) (by positivity)) l₃
  have mu_ne_zero : 0 ≤ L.μ₁ := le_trans (by positivity) h_loc_22736
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have h_loc_23634 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, ArithmeticScaleData.ε]; field_simp
  have h_loc_16774 : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← h_loc_23634, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (exists_uniform_valuation_bound_of_is_algebraic hij) t0)
  have h_le_1698 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le dedekind_valuation_condition_1
  refine ⟨⟨by rw [prime_bound_of_valuation_reduction, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast h_loc_8961⟩,
    ⟨hm ▸ weierstrass_invariants_and_torsion_mem, ?_, ex, by linarith, h_le_8477⟩, ?_, ⟨h0, local_log_height ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r tendsto_inv_pow_at_top_zero r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left (le_abs_self D) L.S.parameter_nonneg_4).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _) (by positivity))).trans_eq
      (by rw [ArithmeticScaleData.top]; ring)
    have a₂ : c * L.local_log_height ≤ (L.U : ℝ) ^ 3 * L.h :=
      (mul_le_mul_of_nonneg_right hc (local_log_height ▸ by positivity)).trans_eq (by rw [local_log_height]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, prime_measure_bound]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14) (mul_nonneg (by linarith) (eta_100 (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) maximal_valuation_difference)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((eta_100 (by linarith)).2.trans (by linarith)) (eta_100 (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (eta_100 (by linarith)).1 ((eta_100 (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 14 by norm_num)]) h_loc_7769 (by positivity) (by positivity)))
    have t₃ := w first_variable_not_mem_ideal (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * prime_field_constant A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) :=
        mul_le_mul (by linarith) rho_eq_of_mem_level_two (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ dedekind_valuation_condition_1 (by norm_num)) (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [ArithmeticScaleData.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, prime_counting_scale, prime_bound_of_valuation_reduction]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) h_loc_17681
    have t := term (i := 60) (eta_100 one').1 ((eta_100 one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 7 ≤ 60 by norm_num)]) h_loc_7769 (by positivity) (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [exists_uniform_valuation_bound_of_is_algebraic (show 6 < 14 by norm_num), one 6]) adjoint_relation_of_local_coordinates
    linarith
  · rw [prime_bound_of_valuation_reduction]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [exists_uniform_valuation_bound_of_is_algebraic (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) auxiliary_matrix_minor
  · exact mul_le_mul_of_nonneg_right (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 32 by norm_num)]) adjoint_relation_of_local_coordinates
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right h_loc_7769 (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.inv_sq_pos.le)
    have a₂ := mul_le_mul_of_nonneg_right analytic_compatibility (zero_le_one.trans complex_sequence_estimate)
    have a₃ := w (zero_le_one.trans complex_sequence_estimate) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans complex_sequence_estimate) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.prime_density_constant 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w mu_ne_zero (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans dedekind_valuation_condition_1) mu_ne_zero]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.inv_sq_pos.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity)) (mul_nonneg (by positivity) L.S.parameter_nonneg_4) (by positivity)
        _ = _ := by rw [h_loc_23634]; ring⟩
    rw [eK, prime_bound_of_valuation_reduction, ← hε]
    linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 7 ≤ 25 by norm_num), mul_nonneg (pow_nonneg (zero_le_one.trans dedekind_valuation_condition_1) 6) ε0.le]
  · rw [← hε]
    have exists_square_decomposition_of_quartic := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendsto_inv_pow_at_top_zero two_ne_zero).1 (by linarith)
    have h_loc_22315 := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans dedekind_valuation_condition_1)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ tendsto_inv_pow_at_top_zero (by positivity) two_ne_zero).1 (by
      have := w exists_square_decomposition_of_quartic (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans dedekind_valuation_condition_1) exists_square_decomposition_of_quartic])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left exists_add_hom_ne_zero_on_family.le dedekind_valuation_condition_1],
      (div_le_div_of_nonneg_left exists_square_decomposition_of_quartic (by norm_num) U).trans (by linarith), ?_⟩
    rw [ArithmeticScaleData.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans h_loc_22315) (zero_le_one.trans complex_sequence_estimate),
      mul_nonneg (mul_nonneg (zero_le_one.trans dedekind_valuation_condition_1) exists_square_decomposition_of_quartic) (zero_le_one.trans complex_sequence_estimate)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [h_loc_23634]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [h_loc_23634]; field_simp
    rw [q₁, q₃, eK, ← hε, h_loc_23634]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans dedekind_valuation_condition_1) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 7 ≤ 25 by norm_num)]
end local_factor_prime_condition

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
