module
public import P.LocalProfilesLeOne_M36059
public import P.RatFuncDerivationReciprocal_M57812

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [Mie_100 k L] {z t : L}

theorem valuation_derivation_le_of_integral (hz : valuation_tuple_condition k z) {P : PadicComplexValuation k L} {f : L} (hf : P.1 f ≤ 1) :
    P.1 (rat_func_derivation k z f) ≤ WithZero.exp (relative_derivation_at k z P) := by
  rw [rat_func_derivation_chain_rule hz (padic_complex_valuation_bound P) f, map_mul, valuation_deriv_uniformizer hz P]
  exact mul_le_of_le_one_right' (valuation_derivation_le_one P hf)

private theorem exists_chart_denominator_outside_prime (hz : valuation_tuple_condition k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ galois_double_theta_translate (relative_derivation_at k z)) {P : PadicComplexValuation k L} (hP : P.1 t ≤ 1) :
    ∃ a ∈ valuation_subalgebra k t, P.1 a = 1 ∧ ∃ c ∈ valuation_subalgebra k t, ∃ b ∈ valuation_subalgebra k t,
      a * h = c * rat_func_derivation k z b := by
  classical
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨1, one_mem _, map_one _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  obtain ⟨m₀, hm₀⟩ := exists_prescribed_valuation_exponents ht hP
  obtain ⟨b, hbL, -, hb1, -⟩ := hm₀ m₀ le_rfl ∅
  have h_loc_5200 : b ∈ valuation_subalgebra k t := ((mem_pole_space_iff t0 m₀).1 hbL).1
  obtain ⟨h_arg_11033, -⟩ := order_deriv_eq_neg_relative hz hb1
  have hdb := (order_deriv_eq_neg_relative hz hb1).2
  obtain ⟨w, h_loc_7383⟩ : ∃ w, w * rat_func_derivation k z b = h := ⟨_, div_mul_cancel₀ h h_arg_11033⟩
  have wei_121 : w ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← h_loc_7383, zero_mul])
  have hwP : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le w := by
    have h1 := (mem_divisor_space_iff_2 h0).1 hh P
    rw [← h_loc_7383, P.valuation_exponent_mul wei_121 h_arg_11033, hdb] at h1
    omega
  have hH : 0 < ((exists_monic_division_degree_bound k t)⁻).degree := degree_pole_pos_of_transcendental ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) + ((exists_monic_division_degree_bound k w)⁻).degree ≤ m :=
    ⟨2 * prime_matrix_condition_of_siegel_geometry k L + ((exists_monic_division_degree_bound k w)⁻).degree.toNat, by
      have := Int.self_le_toNat ((exists_monic_division_degree_bound k w)⁻).degree
      push_cast
      linarith⟩
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) ≤ (m • (exists_monic_division_degree_bound k t)⁻ - (exists_monic_division_degree_bound k w)⁻).degree := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have h1 : (m : ℤ) * 1 ≤ m * ((exists_monic_division_degree_bound k t)⁻).degree :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg m)
    linarith
  obtain ⟨a, h_ne_zero_72, a0, h_loc_18871⟩ := exists_prescribed_valuations_1 exists_weighted_homogeneous_monic_relation {P}
  have h_loc_4319 := h_loc_18871 P (Finset.mem_singleton_self P)
  have h_loc_5202 : (exists_monic_division_degree_bound k w)⁻ P = 0 := by rw [negative_divisor_apply, max_eq_right (by omega)]
  rw [Finsupp.sub_apply, Finsupp.smul_apply, negative_part_eq_zero_iff_valuation_le_one.2 hP, h_loc_5202, smul_zero,
    sub_zero, neg_zero] at h_loc_4319
  have h_mem_881 : a ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻) := theta_translate_mono (sub_le_self _ (negPart_nonneg _)) h_ne_zero_72
  have h_mem_688 : a * w ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻) := by
    refine (mem_divisor_space_iff_2 (mul_ne_zero a0 wei_121)).2 fun Q => ?_
    have h1 := (mem_divisor_space_iff_2 a0).1 h_ne_zero_72 Q
    rw [Finsupp.sub_apply, negative_divisor_apply] at h1
    rw [Q.valuation_exponent_mul a0 wei_121]
    have h2 := le_max_left (-Q.valuation_pow_degree_le_of_total_degree_le w) 0
    omega
  refine ⟨a, ((mem_pole_space_iff t0 m).1 h_mem_881).1, by rw [P.valuation_eq_exp_neg_valuation_exponent a0, h_loc_4319, neg_zero,
    WithZero.exp_zero], a * w, ((mem_pole_space_iff t0 m).1 h_mem_688).1, b, h_loc_5200, ?_⟩
  rw [mul_assoc, h_loc_7383]
theorem exists_sum_mul_derivation (hz : valuation_tuple_condition k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ galois_double_theta_translate (relative_derivation_at k z)) : ∃ (n : ℕ) (a b : Fin n → L), (∀ i, a i ∈ valuation_subalgebra k t) ∧
      (∀ i, b i ∈ valuation_subalgebra k t) ∧ h = ∑ i, a i * rat_func_derivation k z (b i) := by
  classical
  let A := valuation_subalgebra k t
  let N : Submodule A L := Submodule.span A (rat_func_derivation k z '' (A : Set L))
  let I : Ideal A := N.comap (LinearMap.toSpanSingleton A L h)
  have key (P : PadicComplexValuation k L) (hP : P.1 t ≤ 1) : ∃ a ∈ I, P.1 (a : L) = 1 := by
    obtain ⟨a, ha, harnack_imaginary_part, c, hc, b, hb, e⟩ := exists_chart_denominator_outside_prime hz ht hh hP
    refine ⟨⟨a, ha⟩, ?_, harnack_imaginary_part⟩
    change (⟨a, ha⟩ : A) • h ∈ N
    have e' : (⟨a, ha⟩ : A) • h = (⟨c, hc⟩ : A) • rat_func_derivation k z b := e
    rw [e']
    exact N.smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have htA : t ∈ A := fun _ hP => hP
  have hI : I = ⊤ := by
    by_contra eva_108
    obtain ⟨P₀, hP₀⟩ := specialization_comparison ht (0 : k)
    obtain ⟨a₀, ha₀, h_le_4811⟩ := key P₀ (by simpa using hP₀.le)
    have hbot : I ≠ ⊥ := fun e => by
      rw [e, Submodule.mem_bot] at ha₀
      rw [ha₀] at h_le_4811
      simp at h_le_4811
    obtain ⟨P, h_loc_6093, h_mem_2304⟩ := exists_valuation_centered_at_ideal A I hbot eva_108
    obtain ⟨a, ha, harnack_imaginary_part⟩ := key P (h_loc_6093 t htA)
    exact (h_mem_2304 a ha).ne harnack_imaginary_part
  have h1 : h ∈ N := by
    have h2 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h2
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 h1
  choose b hb hbg using fun i => (g i).2
  refine ⟨n, fun i => f i, b, fun i => (f i).2, hb, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbg i]
  rfl

end w_arith.scalar_extension_condition_1
