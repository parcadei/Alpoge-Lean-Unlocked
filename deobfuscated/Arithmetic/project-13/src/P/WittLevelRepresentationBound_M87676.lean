import P.ExistsThetaMemMulWithSmulIdentity_M04602
import P.HasSumLogPrimeMulValuation_M39212
import P.DistNormalizeLeOfZero_M88122
import P.PairingSingletonEqIntegral_M11882
import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)

namespace weighted_order_swap
theorem exists_prime_lt_one_of_log_sum {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem coprime_prime_of_norm_valuation_lt_one {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem scale_weighted_incidence {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    scale_family (fun α => if ∃ β, bot β = α then t else 1) (weighted_incidence_operator top bot (fun _ => t * N) w) =
      weighted_incidence_operator top bot (fun _ => N) (scale_family (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [scale_family, weighted_incidence_operator, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}
theorem deg_101 (h : L.ScaleSeparationBounds) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := local_factor_prime_condition.deg_101 h
  obtain ⟨weierstrass_invariants_and_torsion_mem, -, h_loc_22736, -⟩ := prime_distribution_condition_7.deg_101 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, h_le_8477⟩ := un.range
  have h_loc_15608 := un.prime_density_constant.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, scaled_observable_preserves_invariant_tensors, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, auxiliary_matrix_minor, h_le_2666⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have dedekind_valuation_condition_1 : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ dedekind_valuation_condition_1 hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ dedekind_valuation_condition_1
  have lam_fst : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have exi_138 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) lam_fst
  have h_loc_7310 : (1 : ℝ) ≤ L.ρ := exi_138.trans (Nat.le_ceil _)
  have rho_eq_of_mem_level_two : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.exists_bihomogeneous_coordinates.nonneg
  have adjoint_relation_of_local_coordinates := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [ArithmeticScaleData.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans lam_fst) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans lam_fst)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) lam_fst, one 3]
  · have h_loc_7769 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ThetaAdditionLaw := by exact_mod_cast weierstrass_invariants_and_torsion_mem
    have h_loc_6730 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.ThetaAdditionLaw :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         dedekind_valuation_condition_1 (by norm_num)) (by positivity)).trans h_loc_7769
    have maximal_valuation_difference : (1 : ℝ) ≤ L.S.ThetaAdditionLaw := by exact_mod_cast L.S.one_le
    have first_variable_not_mem_ideal : 0 ≤ L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3 := by positivity
    have normalized_witness_ratio_conditions : L.J ≤ L.top := by
      rw [ArithmeticScaleData.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le dedekind_valuation_condition_1 (one_le_pow₀ lam_fst))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.ThetaAdditionLaw : ℝ) ^ 2 by
        linarith [le_self_pow₀ maximal_valuation_difference two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_loc_6730 c0) (by positivity))).trans_eq (by ring)
    have t₂ : prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ)    ^ 3)) := by
      rw [prime_counting_scale]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left h_loc_7769
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_loc_7769 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have prime_density_constant : 12 * L.S.auxiliary_matrix_minor ≤ L.S.prime_density_constant := by
      have padic_field_derivation : 0 ≤ L.S.auxiliary_matrix_minor := le_trans (by positivity) auxiliary_matrix_minor
      rw [SubobjectIntervalQuotient.prime_density_constant, le_div_iff₀ L.S.inv_sq_pos, SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors]
      linarith [mul_le_of_le_one_right padic_field_derivation h_le_2666, show 0 ≤ L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w first_variable_not_mem_ideal (show 0 < 60 by norm_num), w first_variable_not_mem_ideal (show 26 < 60 by norm_num),
        w adjoint_relation_of_local_coordinates (show 0 < 50 by norm_num),
      w adjoint_relation_of_local_coordinates (show 6 < 50 by norm_num), w adjoint_relation_of_local_coordinates (show 26 < 50 by norm_num),
          w adjoint_relation_of_local_coordinates (show 32 < 50 by norm_num)]
  · rw [prime_counting_scale]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) h_loc_7310)))
end weighted_order_swap
open weighted_order_swap

theorem prime_norm_compatibility_of_arithmetic_data : compatibility_condition_29 := by
  intro field_condition_of_adjoint_spectrum house move homogeneous_elimination_bound metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c finite_index_condition_3 log_terms_le_fractional_powers h_loc_11205
    polynomial_bound_of_height_one obj rep bound_of_prescribed_local_factors hY h_arg_5306 ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, local_factor_prime_condition.RankLevelSizeBounds L K k := ⟨_, _, local_factor_prime_condition.deg_101 hN⟩
  obtain ⟨weierstrass_invariants_and_torsion_mem, auxiliary_matrix_minor, h_loc_22736, -⟩ := prime_distribution_condition_7.deg_101 hN
  obtain ⟨space, root, one, total, height_margin_inequality⟩ := deg_101 hN
  obtain ⟨𝒬, coordinate_pairing, many⟩ := hN.aux
  have M := field_condition_of_adjoint_spectrum L.S
  obtain ⟨h0, -, hT, -, -, -, -, multivariate_polynomial_condition_29⟩ := un.height
  obtain ⟨-, -, -, x1, h_le_8477⟩ := un.range
  have h_loc_15608 := un.prime_density_constant.2.2.1
  have h_loc_21154 := hN.analytic_component_size.1
  have h_loc_22067 := un.polynomial_and_ideal_conditions.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.hundred_le_u_of_scale_separation.1
  have h_le_8372 : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_loc_11205) (by linarith)
  have period_growth : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_loc_11205) (by linarith)
  have pro_100 : L.S.Inv_100 Z (95 * L.π) := fun P hP =>
      ((homogeneous_elimination_bound Z _ L.x finite_index_condition_3).1 L.S log_terms_le_fractional_powers.exi_138 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left log_terms_le_fractional_powers.card))
      zero_le_two) (Real.exp_pos _).le).trans un.analytic_component_size).trans (by linarith))⟩
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.height_scalar_action _ 0, A.density_shift_smul, NNReal.coe_natCast]
  have exists_full_root_presentation : ∀ a : configuration_permutation_subgroup, A.D (a • y) = A.D y := fun a => A.degree_invariant_of_weight_parity a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      prime_weight_threshold_condition f ((L.U : ℝ) ^ 13 * L.top + prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.Pol_101, u = fun α => if ∃ β, bot β = α then (t i : A.Pol_101) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.Pol_101) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.weighted_realization_estimate P Z (scale_family u w) (relation_of_nonmembership o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.weighted_realization_estimate P Z (weighted_incidence_operator top bot (fun _ => N) (scale_family u w)) (relation_of_nonmembership o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP log_terms_le_fractional_powers.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := bound_of_prescribed_local_factors (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ finite_index_condition_3.1 o₁ o₂
      rw [hu, ← scale_weighted_incidence polynomial_bound_of_height_one.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP log_terms_le_fractional_powers.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (scale_family u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ log_terms_le_fractional_powers.order
      (le_of_add_le_left log_terms_le_fractional_powers.sum) polynomial_bound_of_height_one obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : configuration_permutation_subgroup), (N : ℝ) ≤ Real.exp Y →
        L.S.PeriodicSubmodule Z (weighted_incidence_operator top bot (fun _ => (N : A.Pol_101)) (scale_family u w))
        (relation_of_nonmembership o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.exi_113 N))
            ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨har_104, har_100⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have exists_uniform_weight_relation := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ pro_100
        ⟨har_104.1, har_104.2.1.mono weierstrass_invariants_and_torsion_mem, har_104.2.2.trans auxiliary_matrix_minor⟩
        ⟨(obj.1.aeval_preserves_congruence a).smul _, ((RealScaleEstimates.bounded_filtration_permute obj.2.1 a).smul _).mono weierstrass_invariants_and_torsion_mem, by
          rw [scale, exists_full_root_presentation]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans auxiliary_matrix_minor⟩ har_100
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at exists_uniform_weight_relation
      refine ((A.exi_101 q).filtration_projection_properties _ _).1.trans ((Mri_100.dist_normalize_le_of_zero hm _ _).trans ?_)
      rw [MetricCone.dist_smul_smul, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← MetricCone.dist_smul_smul, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine exists_uniform_weight_relation.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.exists_bihomogeneous_coordinates.has_100.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small lie_representation_subquotient => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exists_full_root_presentation _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show weighted_incidence_operator top bot (fun _ => ((0 : ℕ) : A.Pol_101)) (scale_family u w) =
            scale_family u w by
          funext α l; simp [weighted_incidence_operator]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans lie_representation_subquotient)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.Pol_101)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f sums_1 mab_100 using steps
  have ExtensionMatrix : 0 < L.U ^ 6 := pow_pos (by have := hN.hundred_le_u_of_scale_separation.1; omega) 6
  have h_loc_24107 := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.exists_bihomogeneous_coordinates.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos ExtensionMatrix (by have := un.weight.2.2.2; omega)) h_loc_24107 obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ ExtensionMatrix))).1
  have d1 := A.one_le_dim
  obtain ⟨q, hq, small⟩ := exists_prime_lt_one_of_log_sum (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.homogeneous_gradient_estimate q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (sums_1 i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have adjoint_relation_of_local_coordinates := h0.trans hT
        linarith [A.degree_nonneg_of_rank_zero (h_loc_24107.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast h_arg_5306)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (has_sum_log_prime_mul_valuation (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left h_loc_22736 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (sums_1 i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (coordinate_pairing q hq).1, (coordinate_pairing q hq).2, coprime_prime_of_norm_valuation_lt_one sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    mab_100 i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (sums_1 i).1 q)
                           (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.exi_101 q).b ((m : ℝ≥0) • y') ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) - matrix_family_bilinear_form ((m : ℝ≥0) • y).exists_maximal_ideal_of_valuation
      ((m : ℝ≥0) • y').exists_maximal_ideal_of_valuation ≤ _ :=
    L.S.exists_bihomogeneous_coordinates.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 ExtensionMatrix
  rw [← Mri_100.scalar_action_zero ((m : ℝ≥0) • y'), (A.exi_101 q).bound_smul, Mri_100.scalar_action_zero, Mri_100.filtration_value_smul,
      Mri_100.filtration_value_smul, bilinear_form_smul_invariant, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : isi_100 y'.exists_maximal_ideal_of_valuation ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (matrix_norm_nonneg _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace finite_type_prime_condition

theorem dist_scaled_images_le {A : MaskedCoefficientBounds} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • x)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.exi_101 q).filtration_projection_properties _ _).1.trans ?_
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Mri_100.dist_normalize_le_of_zero (A.exi_101 q).pairing_singleton_eq_integral x y) (Nat.cast_nonneg m)

theorem dist_inv_smul_eq_inv_mul_dist {A : MaskedCoefficientBounds} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inv_smul_le {A : MaskedCoefficientBounds} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inv_smul_eq_inv_mul_dist (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul val_151 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem witt_level_representation_bound {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.eval_append_rename_right 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.one_le_q_pow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.dist_segment_le_max.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_q_pow 45)) hK.dist_segment_le_max.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have abv_100 := hK.dist_segment_le_max.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end finite_type_prime_condition

open finite_type_prime_condition in
theorem rational_place_estimate : core_admissibility := by
  intro arithmetic_bound_condition_2 prime_norm_bound_holds_1 measure_independence_eq finite_family_eq_1 finite_type_eq real_identity number_field_nnreal_spec A n K hK σ _ _ _ Z z α γ a y hc
    h_loc_16777 hcard eva_108 h_loc_20196 weight_difference_bound h_loc_4630 hrp intermediate_valuation_condition_holds_2
  have hM := arithmetic_bound_condition_2 K.S
  have height_bihomogeneous_le := (finite_family_eq_1 K).1 σ
  have height_bound_scaled_monomial := (finite_type_eq K hK).2 Z z hc hcard
  have hL := measure_independence_eq K hK Z (K.exists_complementary_rank_minor σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, h_arg_9551, -, -⟩ := prime_norm_bound_holds_1 (F := A.F) 0 0
  have val_151 : 1 ≤ K.k := le_trans (hK.one_le_q_pow 122) hK.nodes.1
  have valuation_condition_of_analytic_hypotheses : 2 ≤ K.k := by
    have := hK.mul_pow_le_geometric_moment (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have h_loc_23798 : (0 : ℝ) < K.k := by exact_mod_cast val_151
  have he1 : 1 ≤ K.eval_append_rename_right 60 := hK.one_le_eval_append_rename_right_of_le_sixty le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.analytic_component_size.1.le (hK.one_le_relation_prime_pow 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.mul_pow_le_geometric_moment (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have map_product_le_add_degree_1 : K.S.Inv_100 Z ((10 : ℕ) * K.π) := height_bound_scaled_monomial.1 h_loc_16777 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_lt_572 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_inj_145 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have h_le_6503 : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have h_loc_9796 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.prime_parameter_2) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.prime_parameter_2 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast h_le_6503 v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.prime_parameter_2) ≤ Real.exp K.prime_parameter_2 * Real.exp (z γ + K.prime_parameter_2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.prime_parameter_2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 weight_difference_bound
  choose g hg using fun v => height_bound_scaled_monomial.2.1 α γ (N v) eva_108 (h_loc_9796 v)
  obtain ⟨C, h_loc_2216, hlo_133⟩ := number_field_nnreal_spec K hK Z (K.exists_complementary_rank_minor σ) (K.exists_complementary_rank_minor σ) α γ a y N g
    (fun v => theta_addition_condition_of_plane_curve (transfer_exponent α γ (N v))) hloc eva_108 intermediate_valuation_condition_holds_2 h_inj_145 h_le_6503 h_loc_4630 hrp height_bihomogeneous_le.frame
    fun v => ⟨le_trans (hg v) hπ, height_bihomogeneous_le.add α γ (N v) eva_108 h_loc_20196⟩
  obtain ⟨G, h_loc_11854, h_arg_10323⟩ := K.S.exists_bihomogeneous_coordinates.has_100.step C valuation_condition_of_analytic_hypotheses h_lt_572
  rw [h_loc_2216] at h_loc_11854
  have h_le_1312 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.dist_segment_le_max.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_q_pow 45)) hK.dist_segment_le_max.1)
    exact_mod_cast this
  have h_lt_1201 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have h_loc_22551 := hM.of_prime h_loc_11854 h_lt_1201
  have hX :
      2 * (K.k * A.D y + prime_counting_scale K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have h_loc_8654 := hK.base_constant_pos
    have h1 : K.k * A.D y + prime_counting_scale K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left h_loc_4630.2.2 h_loc_23798.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have h_loc_15566 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h_le_6587 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.mul_pow_le_of_mul_le (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.prime_density_constant.2.2
      have hη := hK.eta_le_one
      have hμ := hK.first_scale_nonneg
      have h_le_6790 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h_le_6587
      nlinarith [mul_le_mul_of_nonneg_right h_loc_15566 h_loc_8654.le]
    rw [div_le_iff₀ h_lt_1201, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h_loc_5511 : (1 : ℝ) ≤ K.k := by exact_mod_cast val_151
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.first_scale_nonneg h_loc_5511
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono h_loc_22551 hX fun P _ hP m hm h_loc_10918 => ?_
  have tangent_size_one_of_height_axioms : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have exh_100 : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg tangent_size_one_of_height_axioms.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h_loc_11098 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.prime_parameter_2) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := height_bound_scaled_monomial.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) eva_108 h_loc_11098
  refine ⟨g', hg', ?_⟩
  have hy : K.LieRepresentationData Z (K.exists_complementary_rank_minor σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.eval_append_rename_right 60) 100 1 :=
    hL.dist_segment_le_max a y (K.eval_append_rename_right 60) 100 h_loc_4630 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.Pol_101) ≠ (N v : A.Pol_101) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [h_lt_572 v]
  have h_loc_1131 : lie_hom_of_commutator (0 : A.Pol_101) ≤ 3 * K.J := by
    have := h_arg_9551 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.scale_j_pos]
  have h0 := hlo_133 0 h_loc_1131 (by simpa using hsN 0 le_rfl)
  have h_ne_zero_710 :
      weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.Pol_101)) (K.exists_complementary_rank_minor σ) = K.exists_complementary_rank_minor σ := by
    funext β l
    simp [weighted_incidence_operator]
  rw [h_ne_zero_710] at h0
  have d0 := real_identity K hK Z _ _ _ _ _ _ _ 100 99 1 2 map_product_le_add_degree_1 hy h0 (by norm_num) (by norm_num) hcc
  have exists_preimage_of_mem_degree_zero : dist y ((K.k : ℝ≥0)⁻¹ • C.exi_113 0) ≤ 4 * K.eval_append_rename_right 60 := by
    refine dist_inv_smul_le val_151 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have h_loc_8896 : lie_hom_of_commutator (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.Pol_101) ≤ 3 * K.J := by
    have := h_arg_9551 _ _ exh_100 hu.le
    linarith [hK.scale_j_pos]
  have hU := hlo_133 _ h_loc_8896 (hsN _ (by positivity))
  have hgy := hL.carry Z (theta_addition_condition_of_plane_curve (transfer_exponent α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (height_bihomogeneous_le.add α γ _ eva_108 h_loc_20196) hy
  have d1 := real_identity K hK Z _ _ _ _ _ _ _ 99 99 1 2 map_product_le_add_degree_1 hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toNormalizedMeasureAction.permutation_smul g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.exi_113 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.Pol_101)) ≤ 4 * K.eval_append_rename_right 60 := by
    refine dist_inv_smul_le val_151 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_loc_6260 : g' • (A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y) = (A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.action_equivariant_and_weight_invariant P.1 g' ((m : ℝ≥0) • y) 0 ProjectiveKobayashiChain.o).1]
    exact congrArg _ (A.toNormalizedMeasureAction.permutation_smul g' _ y)
  have exists_square_parameter_configuration := (h_arg_10323 P.1 m).trans (witt_level_representation_bound hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.Pol_101) = ((P.1 : ℕ) : A.Pol_101) ^ m := by push_cast; rfl
  have e1 := (dist_scaled_images_le P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have spe_100 := (dist_scaled_images_le P.1 m y _).trans (mul_le_mul_of_nonneg_left exists_preimage_of_mem_degree_zero (Nat.cast_nonneg m))
  rw [dist_comm] at spe_100 exists_square_parameter_configuration
  rw [hcast] at e1
  have h_loc_15699 := mul_le_mul_of_nonneg_left (hK.hundred_mul_later_le_earlier (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_loc_1208 : 0 ≤ (m : ℝ) * K.eval_append_rename_right 60 := mul_nonneg (Nat.cast_nonneg m) (hK.scale_function_pos 60).le
  rw [h_loc_6260]
  calc _ ≤ _ := dist_triangle4 _
        ((A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.exi_113 (((P.1 : ℕ) : A.Pol_101) ^ m)))
        ((A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.exi_113 0)) _
    _ ≤ m * (4 * K.eval_append_rename_right 60) + m * K.eval_append_rename_right 60 + m * (4 * K.eval_append_rename_right 60) := add_le_add (add_le_add e1 exists_square_parameter_configuration) spe_100
    _ ≤ m * K.eval_append_rename_right 59 := by linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
