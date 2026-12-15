import P.ModelLiftingPrinciples_M89658
import P.ScaleSeparationBounds_M44360

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100 w_arith.AllDegreesForm_1.NumberFieldPrimeSets.local_factor_prime_norm_bound
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

set_option maxHeartbeats 1000000 in
theorem scale_separation_pow_bound {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n} (h : L.ScaleSeparationBounds) :
    local_factor_prime_norm_bound.ScaleSeparationBounds L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, number_field_pair_height⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, scaled_observable_preserves_invariant_tensors, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, residue_polynomial_1, -, -⟩,
      ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have dedekind_valuation_condition_1 : (1 : ℝ) ≤ L.U := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ dedekind_valuation_condition_1 hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ dedekind_valuation_condition_1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have linear_independence_eq : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (linear_independence_eq.trans (pow_le_pow_right₀ dedekind_valuation_condition_1 hi))
  have exists_add_hom_ne_zero_on_family : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lam_fst : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans
      (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have complex_sequence_estimate : 1 ≤ L.J := (one 36).trans J
  have weierstrass_invariants_and_torsion_mem : m * L.ρ ≤ L.S.ThetaAdditionLaw := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have h_loc_7769 : (m : ℝ) * L.ρ ≤ L.S.ThetaAdditionLaw := by exact_mod_cast weierstrass_invariants_and_torsion_mem
  have h_loc_8961 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have maximal_valuation_difference : (1 : ℝ) ≤ L.S.ThetaAdditionLaw := by exact_mod_cast L.S.one_le
  have c0 := L.S.exists_bihomogeneous_coordinates.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ThetaAdditionLaw : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_7769 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ThetaAdditionLaw →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have first_variable_not_mem_ideal : 0 ≤ L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3 := by positivity
  have eta_100 : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have h_loc_17681 : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have blo_104 : L.J ≤ L.h := by
    rw [ArithmeticScaleData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 3 ≤ 30 by norm_num)])
        (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [ArithmeticScaleData.top, ArithmeticScaleData.h]; field_simp
  have mu_ne_zero : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have h_loc_23634 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, ArithmeticScaleData.ε]; field_simp
  have h_loc_16774 : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← h_loc_23634, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ weierstrass_invariants_and_torsion_mem, ?_, ?_, by exact_mod_cast h_loc_8961⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, mu_ne_zero⟩,
      ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [exists_uniform_valuation_bound_of_is_algebraic (show 6 < 7 by norm_num), exists_uniform_valuation_bound_of_is_algebraic (show 7 < 8 by norm_num), exists_uniform_valuation_bound_of_is_algebraic (show 8 < 9 by norm_num),
        exists_uniform_valuation_bound_of_is_algebraic (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _))
          (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) residue_polynomial_1]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [exists_uniform_valuation_bound_of_is_algebraic (show 1 < 4 by norm_num)]
  · rw [← hm, prime_measure_bound]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12)
        (mul_nonneg (by linarith) (eta_100 (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) maximal_valuation_difference)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((eta_100 (by linarith)).2.trans (by linarith)) (eta_100 (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (eta_100 (by linarith)).1
        ((eta_100 (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 0 < 12 by norm_num)]) h_loc_7769 (by positivity)
          (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (exists_uniform_valuation_bound_of_is_algebraic (show 18 < 60 by norm_num)) first_variable_not_mem_ideal
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, prime_counting_scale, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) h_loc_17681
    have t := term (i := 60) (eta_100 one').1 ((eta_100 one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 6 ≤ 60 by norm_num)]) h_loc_7769 (by positivity)
          (by positivity)))
    have hT : L.J ≤ L.top := blo_104.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [exists_uniform_valuation_bound_of_is_algebraic (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have adjoint_relation_of_local_coordinates : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.inv_sq_pos.le
    have a₁ := mul_le_mul_of_nonneg_right h_loc_7769 adjoint_relation_of_local_coordinates
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith)
          (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) mu_ne_zero) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.inv_sq_pos.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨exists_add_hom_ne_zero_on_family.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ dedekind_valuation_condition_1 (show 6 ≤ 30 by norm_num)]
  · intro r e tendsto_inv_pow_at_top_zero e0 he r₁ r₂
    rw [eK, ArithmeticScaleData.κ₁, ← hε] at *
    have h_le_2170 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendsto_inv_pow_at_top_zero two_ne_zero).1
        (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ tendsto_inv_pow_at_top_zero (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.parameter_nonneg_4 (by positivity)) (by positivity)
        _ = _ := by rw [h_loc_23634]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [h_loc_23634]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [h_loc_23634]; ring
    have h_le_1698 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le dedekind_valuation_condition_1
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 5 < 25 by norm_num), one 5])
          (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) exists_add_hom_ne_zero_on_family.le).trans_eq
          (by rw [h_loc_23634]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 :=
        fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (exists_uniform_valuation_bound_of_is_algebraic hij) (sq_nonneg ε))
    have h_loc_4014 := w (show 6 < 9 by norm_num)
    have h_loc_3473 := w (show 7 < 9 by norm_num)
    have h_loc_412 := w (show 8 < 9 by norm_num)
    have h_loc_15769 := w (show 9 < 10 by norm_num)
    have h_le_7258 : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (exists_uniform_valuation_bound_of_is_algebraic (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨exists_add_hom_ne_zero_on_family, lo, by linarith, by linarith, by linarith⟩

theorem core_hypothesis_holds_7 : prime_norm_bound_of_decomposition := by
  intro field_condition_of_adjoint_spectrum house point move homogeneous_elimination_bound normalization_condition_3 mat_110 finish A n L hN 𝒜 _ _ z z' w j u D c ok field_tower_derivation_property_of_uniformity u0 hu
      lift Z finite_index_condition_3
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.Pol_101) = energy_gap_le_perturbed_norm_sq w 0 := by
    funext b l
    cases b <;> cases l <;> simp [energy_gap_le_perturbed_norm_sq]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, scaled_pair_sum, hD⟩, rep⟩ := lift Z finite_index_condition_3
  obtain ⟨K, un⟩ : ∃ K, local_factor_prime_norm_bound.ScaleSeparationBounds L K := ⟨_, scale_separation_pow_bound hN⟩
  have M := field_condition_of_adjoint_spectrum L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have h_loc_11205 : (c : ℝ) ≤ L.U := by exact_mod_cast ok.lie_102
  have h_loc_21154 := hN.analytic_component_size.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have pro_100 : L.S.Inv_100 Z L.π := fun P hP => ((homogeneous_elimination_bound Z _ L.x finite_index_condition_3).1 L.S ok.exi_138 P hP).imp fun E h =>
      ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.analytic_component_size.1)⟩
  obtain ⟨N, h_loc_15339⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [h_loc_15339]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), h_loc_15339]
    omega
  have mat_109 : ∀ v, ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((homogeneous_elimination_bound Z _ L.x finite_index_condition_3).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h =>
        le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.analytic_component_size.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [field_tower_derivation_property_of_uniformity α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using mat_109
  have compact_product_measure_estimate : ∀ v : Fin (K + 2), ∃ y', A.ProbabilityAction L.ρ (equivariant_prime_family_bound v * A.D y) y' ∧ dist y' (equivariant_prime_family_bound v • y) ≤
      2 := fun v => by
    unfold equivariant_prime_family_bound
    split_ifs
    · exact ⟨y, ⟨fin, scaled_pair_sum, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, mab_100⟩ := A.exists_scaled_filtration_approximation_1 fin scaled_pair_sum.exists_computable_growth_exponent 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, mab_100⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj mab_100 using compact_product_measure_estimate
  obtain ⟨C⟩ := L.S.exists_bihomogeneous_coordinates.has_100.exists_of_small_exception (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [h_loc_15339, h_loc_15339] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.aeval_preserves_congruence _, RealScaleEstimates.bounded_filtration_permute (obj v).2.1 _⟩
  have h_le_7400 : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.degree_invariant_of_weight_parity (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, sum_min_shift_div_pow]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.Pol_101) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have h_loc_20073 : translated_modular_norm.lie_hom_of_commutator (u : A.Pol_101) ≤ L.J := by
    have := (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right h_loc_11205 un.height.1
  have red := normalization_condition_3 L.S C u _ (2 * L.J) ne un.range.2.1
      (le_trans (add_le_add (h_le_7400.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2)
        (by linarith [un.prime_density_constant.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁)
      (by rw [Nat.cast_succ c]; linarith [un.prime_density_constant.1]) fun _ _ h => h
  have filtration_pair_component : ∀ P ∈ L.S.W, L.S.weighted_realization_estimate P Z (energy_gap_le_perturbed_norm_sq w 0) (signed_coordinate_weight_1 j) y (c * L.ε)
      (100 * L.π) → ∀ E,
      modular_observable_condition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.map_105 P (g v • y)) (L.S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.map_105 P (g v • p v)) (equivariant_prime_family_bound v • A.map_105 P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ finite_index_condition_3.1 (off v)
        (augmented_weight_shift w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← MaskedCoefficientBounds.map_to_residue_field_smul_2, show (equivariant_prime_family_bound v • g v • y : A.M.F) =
          g v • equivariant_prime_family_bound v • y from (A.toNormalizedMeasureAction.permutation_smul _ _ _).symm]
      refine ((MaskedCoefficientBounds.dist_map_to_residue_field_le P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact mab_100 v⟩
  have frames : ∀ P ∈ L.S.W, projective_direction_relation P (energy_gap_le_perturbed_norm_sq w 0) → ∀ t, projective_direction_relation P (energy_gap_le_perturbed_norm_sq w t) :=
      fun P hP f t => by
    obtain ⟨E, hE⟩ := pro_100 P hP
    have := ((point L.S P _ E hP f hE.1).finite_polynomial_system_estimate (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show weighted_incidence_operator (fun _ : Unit => false) (fun _ => true) (fun _ => t) (energy_gap_le_perturbed_norm_sq w 0) = energy_gap_le_perturbed_norm_sq w t by
      funext b l; cases b <;> cases l <;> simp [energy_gap_le_perturbed_norm_sq, weighted_incidence_operator]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), equivariant_prime_family_bound v := ⟨_, rfl⟩
  have prime_bound_of_valuation_reduction : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, sum_min_shift_div_pow]
  have polynomial_and_ideal_conditions : ∀ P ∈ L.S.W, L.S.weighted_realization_estimate P Z (energy_gap_le_perturbed_norm_sq w 0) (signed_coordinate_weight_1 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : witt_vector_ring P.1))) ∧
          dist (A.map_105 P (C.exi_113 u))
        (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (g v • p v))
                 (witt_to_projective_point (P.2 u))) ≤ 1 → ∀ E, modular_observable_condition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.map_105 P (C.exi_113 u)) (k • L.S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w u) (signed_coordinate_weight_1 j) P E) ≤
          k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := signed_weight_error_bound (x := A.map_105 P (C.exi_113 u)) (s := (u : A.Pol_101)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (filtration_pair_component P hP h.1 E hE).1 (filtration_pair_component P hP h.1 E hE).2 h.2.2.2
      rw [prime_bound_of_valuation_reduction, hk]
      linarith [un.polynomial_and_ideal_conditions.2.2]
  have height : A.D (C.exi_113 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.exists_of_small_exception good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.prime_density_constant.2.2.2)
          un.prime_density_constant.2.2.1)
    obtain ⟨E, h_loc_16118⟩ := pro_100 P hP
    have hE : modular_observable_condition ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨h_loc_16118.1, h_loc_16118.2.trans (by linarith)⟩
    have hx := hx.trans un.polynomial_and_ideal_conditions.2.1
    have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.polynomial_and_ideal_conditions.1.le
    have absolute_value_extension_estimate := signed_weight_sq_le j L.S
    obtain ⟨exists_add_hom_ne_zero_on_family, lo, small, G₁, G₂⟩ := un.local_exponent_sum_sub_correction (g_of_lefschetz_and_symmetric_operators L.S (signed_coordinate_weight_1 j) 0) _ (Real.sqrt_nonneg _) e0
        (mul_le_mul_of_nonneg_right h_loc_11205 un.polynomial_and_ideal_conditions.1.le)
      absolute_value_extension_estimate.1 (absolute_value_extension_estimate.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.parameter_nonneg_4)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (signed_coordinate_weight_1 j)
        (signed_coordinate_weight_1 j)).2
    have exists_full_root_presentation : ∀ (a : configuration_permutation_subgroup) (x : A.M.F), isi_100 (a • x) = isi_100 x := fun a x =>
      (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1
          (by rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq]; exact A.toNormalizedMeasureAction.pairing_permutation_invariant a x x)
    have tendsto_inv_pow_at_top_zero := (half_pos exists_add_hom_ne_zero_on_family).trans_le lo
    have low := metric_radius_bound hP hE.1 h.1 inj unit (filtration_pair_component P hP h E hE).1
        (filtration_pair_component P hP h E hE).2 hx mat_110 tendsto_inv_pow_at_top_zero small
      (fun v => (MaskedCoefficientBounds.integrality_test_map_residue P _).trans (exists_full_root_presentation _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have sta_101 : isi_100 (A.map_105 P (C.exi_113 u)).exists_maximal_ideal_of_valuation = isi_100 (C.exi_113 u).exists_maximal_ideal_of_valuation := by
      rw [Mri_100.exists_maximal_ideal_of_valuation, MaskedCoefficientBounds.residue_map_preserves_invariants, ← MaskedCoefficientBounds.residue_map_commutes_with_scaling, MaskedCoefficientBounds.integrality_test_map_residue, Mri_100.exists_maximal_ideal_of_valuation]
    have up : isi_100 (C.exi_113 u).exists_maximal_ideal_of_valuation ≤ k * (g_of_lefschetz_and_symmetric_operators L.S (signed_coordinate_weight_1 j) 0 + (c * L.ε + L.ε / 2)) := by
      have exi_200 : isi_100 (A.map_105 P (C.exi_113 u)) ≤ _ + MetricCone.isi_100
          (k • L.S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w u) (signed_coordinate_weight_1 j) P E) :=
        dist_triangle (A.map_105 P (C.exi_113 u)) (k • L.S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w u) (signed_coordinate_weight_1 j) P E) 0
      rw [MaskedCoefficientBounds.integrality_test_map_residue, gauss_valuation_smul, (hr u).1] at exi_200
      linarith [Mri_100.size_le_of_bounded_filtration hm (C.exi_113 u), polynomial_and_ideal_conditions P hP ⟨h, inj, unit, hx⟩ E hE]
    have norm_weighted_power_sum_le : ∑ v, isi_100 (g v • p v).exists_maximal_ideal_of_valuation ≤ (2 + K / 2) * isi_100 y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (equivariant_prime_family_bound v : ℝ) * isi_100 y + 2) fun v _ =>
          ?_).trans_eq ?_
      · have exi_200 : isi_100 (p v) ≤ _ + MetricCone.isi_100 (equivariant_prime_family_bound v • y) := dist_triangle (p v) (equivariant_prime_family_bound v • y) 0
        rw [gauss_valuation_smul] at exi_200
        linarith [Mri_100.size_le_of_bounded_filtration hm (g v • p v), exists_full_root_presentation (g v) (p v), mab_100 v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_min_shift_div_pow]
        simp
        ring
    rw [sta_101] at low
    have com_109 := L.S.parameter_nonneg_4
    have local_exponent_sum_sub_correction := quadratic_estimate_of_gap (S := ∑ v, isi_100 (g v • p v).exists_maximal_ideal_of_valuation) (matrix_norm_nonneg _) k.coe_nonneg
        (by linarith [un.polynomial_and_ideal_conditions.1]) exists_add_hom_ne_zero_on_family lo up
      (by linarith [mul_le_mul_of_nonneg_right norm_weighted_power_sum_le tendsto_inv_pow_at_top_zero.le]) (by positivity) G₁ G₂
    have law := L.S.exists_bihomogeneous_coordinates.has_100.local_exponent_sum_sub_correction C u u0 neg
    have := mul_le_mul_of_nonneg_left local_exponent_sum_sub_correction (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [prime_bound_of_valuation_reduction] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', sum_coeff_smul_monomial_eq_aeval⟩ := finish L hN Z Z id (energy_gap_le_perturbed_norm_sq w u) (energy_gap_le_perturbed_norm_sq w u) (signed_coordinate_weight_1 j)
      (C.exi_113 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, prime_bound_of_valuation_reduction]; positivity) (L.S.exists_bihomogeneous_coordinates.has_100.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, (L.S.cont P hP).exists_nonsingular_derivative_matrix.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact polynomial_and_ideal_conditions P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.polynomial_and_ideal_conditions.2.1⟩ E hE⟩) pro_100 finite_index_condition_3.1
    (le_trans (show thi_100 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeLocalAnalysis.thi_100]) h_loc_21154.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at sum_coeff_smul_monomial_eq_aeval

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
