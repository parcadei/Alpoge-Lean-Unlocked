import P.SharpPairingEstimates_M18619

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

namespace prime_sum_reduction

theorem prime_not_dvd_norm_of_coprime {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have eva_108 : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ eva_108)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by
          rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

theorem log_le_of_three_cases {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ}
    {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

theorem log_residue_norm_sub_bounds {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ log_residue_norm (s - (c : 𝓞 F)) ∧ log_residue_norm (s - (c : 𝓞 F)) ≤
        Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F,
      w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => log_le_of_three_cases w h1 h2 hs
  have ten_101 : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← ten_101]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤
      (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← ten_101]
    gcongr with w
    linarith [(hb w).2]
  unfold log_residue_norm w_arith.derivation_finset_prod
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity)
        (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith

theorem exists_uniform_weight_power_bound {A : MaskedCoefficientBounds} {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) : isi_100 y ≤ R :=
  (scale_radius_one_iff.2 hy).exists_computable_growth_exponent.exists_uniform_weight_power_bound R.cast_nonneg A.paired_integrals_eq_diagonal.le

theorem size_le_of_bounded_filtration {A : MaskedCoefficientBounds} {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) : isi_100 y.exists_maximal_ideal_of_valuation ≤ R :=
  (Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.paired_integrals_eq_diagonal y).trans (exists_uniform_weight_power_bound hy)

theorem abs_projection_le_of_bounded {A : MaskedCoefficientBounds} {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ R :=
  (Mri_100.abs_coordinate_le_norm (L := A.M.Sub Unit) A.paired_integrals_eq_diagonal y).trans (exists_uniform_weight_power_bound hy)

theorem neg_sum_mul_le_of_uniform_bounds {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L)
    (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem sum_log_bounds_le (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), indexed_number_field_real_constant F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K),
        indexed_number_field_real_constant F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * scaled_observable_preserves_invariant_tensors (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with h_arg_66
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have exists_homogeneous_specialization : 0 ≤ scaled_observable_preserves_invariant_tensors (4 * K + 1) := by
    unfold scaled_observable_preserves_invariant_tensors
    exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), indexed_number_field_real_constant F (j + 2) 1 + indexed_number_field_real_constant F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * scaled_observable_preserves_invariant_tensors (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have h_loc_17870 : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := integral_bound_mono_1 (show j + 2 ≤ 4 * K + 1 by omega)
    have dot_product_singleton_words := integral_bound_mono_1 (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold indexed_number_field_real_constant number_field_height_constant
    push_cast
    rw [← h_arg_66]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left h_loc_17870 (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have le_one_sub_inv_mul := mul_le_mul_of_nonneg_left h_loc_17870 (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem reciprocal_estimate_log_bound (K : ℕ) : (K : ℝ) * scaled_observable_preserves_invariant_tensors (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : scaled_observable_preserves_invariant_tensors (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [scaled_observable_preserves_invariant_tensors, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

theorem coprime_after_subtraction {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ}
    (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (h_mem_1800 : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have eventually_distance_bound_of_rationality : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at h_mem_1800; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (eventually_distance_bound_of_rationality.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem local_image_bot (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] :
    A.B.disjoint_average_norm_dist_bounds ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (polynomial_matrix_compatibility.principal_basis_unique polynomial_matrix_compatibility.bot_basis_and_rank (A.B.prime_congruence_1 ℓ ⊥).1 bot_le
    (by rw [(A.B.prime_congruence_1 ℓ ⊥).2, polynomial_matrix_compatibility.minor_rank_bot, Fin_101.bottom_weight_eq_zero])).symm

end prime_sum_reduction

open prime_sum_reduction in
theorem reduce_prime_sum : prime_sum_reduction := by
  intro h_loc_2605 h_loc_3106 hDiv h_loc_24243 polynomial_support_condition_holds_4 h_loc_24266 h_loc_9872 A hA
  refine ⟨fun C s Q hs hQ => ⟨(polynomial_support_condition_holds_4 A C s Q hs hQ).1, (polynomial_support_condition_holds_4 A C s Q hs hQ).2.1⟩, ?_, fun C =>
      h_loc_9872 A C⟩
  intro k R H N z C q m R' s y hy hyR h_le_2500 hN hcop h_loc_2879
  set Q : ℕ := (q : ℕ) ^ m with h_loc_22225
  set n := (A.exi_101 q).exists_fixed_tripotent_of_idempotent y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have h_loc_16921 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have one_sub_commutes_ad : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [h_loc_22225]
  have form_nonneg_of_mem : (A.exi_101 q).compact_chart_density_gluing n = 0 := ((A.exi_101 q).filtration_projection_properties y y).2.1
  have hst : A.B.ValuationPatchCover q n := hA.1.nu q y hy
  have log_height_linear_family := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.Pol_101) * (Q : A.Pol_101) : A.Pol_101) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_loc_16921] at h1
    rw [← one_sub_commutes_ad] at h_loc_2879
    nlinarith
  have h_loc_7505 : IsCoprime s (Q : A.Pol_101) := by simpa [h_loc_22225] using hcop
  have linear_forms_height_1 : house (s : A.F) ≤ Q := by rw [one_sub_commutes_ad]; linarith
  have h_loc_15247 : ∀ e, A.B.toNormalizedMeasureAction.GeneratedSublattice (C.E.map_111 e) :=
      fun e => (C.E.generated_polynomial_filtrations (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, scaled_pair_sum, mean, steps, h_arg_9244⟩ := polynomial_support_condition_holds_4 A C s Q hs hQ
  obtain ⟨𝔓, x, h_prime_20, hx, tor⟩ := h_loc_24266 A C s Q hA hs hQ h_loc_7505
  have h_loc_15171 : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, wed_100⟩ := h_prime_20 q hq
    have hu : s - (N v : A.Pol_101) * (Q : A.Pol_101) ≠ 0 := sub_ne_zero.2 (hs v)
    refine prime_not_dvd_norm_of_coprime q.2 hu ?_ wed_100
    exact coprime_after_subtraction q.2 h_le_2500 (hN v) (C.le v) hcop h_loc_2879
  have hsum := h_loc_2605 A q n (projective_interpolant C s Q) (k * R) form_nonneg_of_mem fin scaled_pair_sum
  have h_loc_2874 := h_loc_3106 A C.E q n form_nonneg_of_mem
  have ev := fun j => h_loc_24243 A q n s Q j (C.E.map_111 (j + 1)) 𝔓 hA hst hQ h_loc_7505 linear_forms_height_1 (h_loc_15247 _) h_loc_15171
  have exists_monic_division_degree_bound := fun j => hDiv A q n s Q j (C.E.map_111 j) hA hst hQ h_loc_7505 linear_forms_height_1 (h_loc_15247 _)
  have step : ∀ j : ℕ, -masked_submodule_weight A q n ((projective_interpolant C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      masked_submodule_weight A q n (C.E.map_111 j) - masked_submodule_weight A q n (C.E.map_111 (j + 1)) -
      Real.log Q * (Fin_101.eta_100 (C.E.map_111 j) - j * Fin_101.eta_100
          ((projective_interpolant C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.local_matrix_mass ℓ (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))
          (C.E.map_111 (j + 1))).toReal +
      (indexed_number_field_real_constant A.F (j + 2) 1 + indexed_number_field_real_constant A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := exists_monic_division_degree_bound j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at A1
  have valuation_sub_le_of_successive_bounds : ∑ j ∈ Finset.range (2 * (k * R)), masked_submodule_weight A q n (C.E.map_111 j) -
      ∑ j ∈ Finset.range (2 * (k * R)), masked_submodule_weight A q n (C.E.map_111 (j + 1)) =
      masked_submodule_weight A q n (C.E.map_111 0) - masked_submodule_weight A q n (C.E.map_111 (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at h_arg_9244
  rw [← hsum, valuation_sub_le_of_successive_bounds, h_arg_9244] at A1
  have h_loc_4634 : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  rw [h_loc_4634, C.bounded_weight_decomposition] at h_loc_2874
  simp only [C.scaled_pair_sum, Finset.sum_neg_distrib] at h_loc_2874
  have recursive_weight_eq_zero : masked_submodule_weight A q n (C.E.map_111 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (h_loc_15247 0)
    have exi_122 : A.B.local_subspace_mass q (C.E.map_111 0) n = 0 := by
      rw [int_102.Sub.sub_eq_of_is_empty (C.E.map_111 0) ⊥, PrimeLocalModels.local_subspace_mass, local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]
    unfold masked_submodule_weight
    rw [exi_122, mul_zero, add_zero]
    exact d0
  have analytic_exp_bound := sum_log_bounds_le A.F (k * R)
  have h_loc_2603 := reciprocal_estimate_log_bound (k * R)
  set f := projective_interpolant C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with h_loc_21268
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at h_loc_2874 analytic_exp_bound h_loc_2603
  have h_loc_16594 : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R := fun v => by
    have := C.E.int v
    rwa [C.scaled_pair_sum, C.range] at this
  have hmf := abs_projection_le_of_bounded scaled_pair_sum
  have exists_bounded_lattice_generators_1 := size_le_of_bounded_filtration scaled_pair_sum
  rw [hK] at hmf exists_bounded_lattice_generators_1
  have h_lt_325 : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_loc_11417 : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have h_loc_15339 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have h_loc_1383 : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have exists_square_decomposition_of_quartic : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_loc_16921]
      exact le_mul_of_one_le_left h_loc_16921.le h_loc_15339
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos h_loc_16921]
      exact mul_le_mul_of_nonneg_right h_loc_1383 h_loc_16921.le
    obtain ⟨lo, hi⟩ := log_residue_norm_sub_bounds (s := s) hQ h1 h2 (by rw [one_sub_commutes_ad]; exact h_loc_2879)
    have cast : s - ((N v * Q : ℤ) : A.Pol_101) = s - (N v : A.Pol_101) * (Q : A.Pol_101) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, deformed_anticommutator⟩ := hx v
    have := mul_nonneg matrix_comparison_of_local_data h_lt_325
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.mul_volume_ball_le_lintegral_of_circle_average) * (R - (z v).mul_volume_ball_le_lintegral_of_circle_average) - isi_100 f.exists_maximal_ideal_of_valuation * isi_100 (z v).exists_maximal_ideal_of_valuation| ≤
      5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * (k * R) :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * R :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hlo_118]; linarith [abs_projection_le_of_bounded (h_loc_16594 v)])
    have a3 := size_le_of_bounded_filtration (h_loc_16594 v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul exists_bounded_lattice_generators_1 a3 (matrix_norm_nonneg _) (by positivity)
    have projection_eq_of_bracket_eq_zero := mul_nonneg (matrix_norm_nonneg f.exists_maximal_ideal_of_valuation) (matrix_norm_nonneg (z v).exists_maximal_ideal_of_valuation)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg projection_eq_of_bracket_eq_zero]
    linarith
  have key := neg_sum_mul_le_of_uniform_bounds t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.mul_volume_ball_le_lintegral_of_circle_average) * (R - (z v).mul_volume_ball_le_lintegral_of_circle_average) - isi_100 f.exists_maximal_ideal_of_valuation * isi_100 (z v).exists_maximal_ideal_of_valuation) h_loc_11417 hM
  have matrix_eq_sum_conjugate_projections : ∑ v, ((k * R + f.mul_volume_ball_le_lintegral_of_circle_average) * (R - (z v).mul_volume_ball_le_lintegral_of_circle_average) - isi_100 f.exists_maximal_ideal_of_valuation * isi_100 (z v).exists_maximal_ideal_of_valuation) =
      (k * R + f.mul_volume_ball_le_lintegral_of_circle_average) * (k * R - f.mul_volume_ball_le_lintegral_of_circle_average) - isi_100 f.exists_maximal_ideal_of_valuation * ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [matrix_eq_sum_conjugate_projections] at key
  have h_loc_6445 := Mri_100.centered_norm_sq (L := A.M.Sub Unit) A.paired_integrals_eq_diagonal f
  have alg : -t * (isi_100 f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.mul_volume_ball_le_lintegral_of_circle_average) * (k * R - f.mul_volume_ball_le_lintegral_of_circle_average) -
      isi_100 f.exists_maximal_ideal_of_valuation * ∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation) = t * (isi_100 f.exists_maximal_ideal_of_valuation * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 f.exists_maximal_ideal_of_valuation)) := by
    rw [show isi_100 f ^ 2 = isi_100 f.exists_maximal_ideal_of_valuation ^ 2 + f.mul_volume_ball_le_lintegral_of_circle_average ^ 2 by linarith]
    ring
  have h_loc_2990 : t = m * Real.log (q : ℕ) := by rw [ht, one_sub_commutes_ad, Real.log_pow]
  have valuation_condition_of_analytic_hypotheses : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 valuation_condition_of_analytic_hypotheses) (mul_nonneg (sq_nonneg (R : ℝ)) h_lt_325)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) =
        5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have h_le_1499 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) h_lt_325
      rw [this]
      linarith
    · have val_151 : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, val_151⟩)).trans (C.le ⟨0, val_151⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [h_loc_21268, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) :=
          Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left valuation_condition_of_analytic_hypotheses (mul_nonneg (sq_nonneg (R : ℝ)) h_lt_325)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have hlo_101 : 0 ≤ prime_measure_bound 2000 k R H := by unfold prime_measure_bound; positivity
  have h_le_4214 : prime_measure_bound 2000 k R H ≤ (k + 1) * prime_measure_bound 2000 k R H :=
      le_mul_of_one_le_left hlo_101 (by linarith)
  have h_loc_14487 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * prime_field_constant A.F := by unfold prime_field_constant; positivity
  have h_loc_19256 : prime_measure_bound 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 *
      (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold prime_measure_bound; ring
  have h_loc_21337 : ((k : ℝ) * R) ^ 2 * prime_field_constant A.F =
      100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold prime_field_constant; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at h_loc_2603
  rw [← h_loc_2990]
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
