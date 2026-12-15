module
public import P.RatFuncDerivation_M77348
public import P.LocalFactorCongruence_M41472

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable (k) in
def valuation_subalgebra (t : L) : Subalgebra k L where
  carrier := {f | ∀ P : PadicComplexValuation k L, P.1 t ≤ 1 → P.1 f ≤ 1}
  add_mem' hf hg P hP := Valuation.map_add_le _ (hf P hP) (hg P hP)
  mul_mem' hf hg P hP := by rw [map_mul]; exact mul_le_one' (hf P hP) (hg P hP)
  algebraMap_mem' a P _ := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact (P.2.2 a h).le

theorem local_profiles_le_one {t f : L} : f ∈ valuation_subalgebra k t ↔ ∀ P : PadicComplexValuation k L, P.1 t ≤ 1 → P.1 f ≤ 1 := Iff.rfl

variable [IsAlgClosed k] [Mie_100 k L]

theorem negative_divisor_apply (t : L) (P : PadicComplexValuation k L) : (exists_monic_division_degree_bound k t)⁻ P = max (-P.valuation_pow_degree_le_of_total_degree_le t) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, local_order_eq_valuation_exponent]
  rfl

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem valuation_exponent_inv_3 {t : L} (P : PadicComplexValuation k L) : P.valuation_pow_degree_le_of_total_degree_le t⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le t := by
  rw [← zpow_neg_one, P.valuation_exponent_zpow_1]
  ring

private theorem neg_mul_max_le_iff (m : ℕ) (a b : ℤ) :
    -(m * max (-a) 0) ≤ b ↔ (0 ≤ a → 0 ≤ b) ∧ (0 ≤ -a → 0 ≤ b - m * a) := by
  have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_right (by omega)]
    constructor
    · intro H
      refine ⟨fun _ => by linarith, fun h' => ?_⟩
      obtain rfl : a = 0 := by omega
      linarith
    · intro H
      have := H.1 h
      linarith
  · rw [max_eq_left (by omega)]
    constructor
    · intro H
      exact ⟨fun h' => absurd h' (by omega), fun _ => by linarith⟩
    · intro H
      have := H.2 (by omega)
      linarith

theorem exists_prescribed_valuations_1 {D : Isr_100 k L} (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) ≤ D.degree) (S : Finset (PadicComplexValuation k L)) :
    ∃ f ∈ galois_double_theta_translate D, f ≠ 0 ∧ ∀ P ∈ S, P.valuation_pow_degree_le_of_total_degree_le f = -D P := by
  classical
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (PadicComplexValuation k L))
  have h_loc_14014 (P : PadicComplexValuation k L) : ¬galois_double_theta_translate D ≤ galois_double_theta_translate (D - field_range_le_of_ratios_generate P) := fun hle => by
    have e := riemann_roch_identity (D := D) (by omega)
    have e' := riemann_roch_identity (D := D - field_range_le_of_ratios_generate P) (by rw [map_sub, Finsupp.degree_single]; omega)
    have hm : lie_residual_commutes D ≤ lie_residual_commutes (D - field_range_le_of_ratios_generate P) := Submodule.finrank_mono hle
    rw [map_sub, Finsupp.degree_single] at e'
    omega
  obtain ⟨f, hf, hS⟩ := exists_simultaneous_exact_valuations le_rfl (insert P₀ S) fun P _ => h_loc_14014 P
  refine ⟨f, hf, fun h => ?_, fun P hP => order_eq_neg_exponent (hS P (Finset.mem_insert_of_mem hP))⟩
  have := hS P₀ (Finset.mem_insert_self _ _)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem degree_pole_pos_of_transcendental {t : L} (ht : Transcendental k t) : 0 < (exists_monic_division_degree_bound k t)⁻.degree := by
  have := finite_dimensional_adjoin_transcendental ht
  rw [degree_eq_finrank ht]
  exact_mod_cast Module.finrank_pos

theorem negative_part_eq_zero_iff_valuation_le_one {t : L} {P : PadicComplexValuation k L} : (exists_monic_division_degree_bound k t)⁻ P = 0 ↔ P.1 t ≤ 1 := by
  rw [negative_divisor_apply, max_eq_right_iff, neg_nonpos, P.valuation_exponent_nonneg]

theorem mem_theta_space_of_pole_divisor (t : L) : t ∈ galois_double_theta_translate (exists_monic_division_degree_bound k t)⁻ := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact zero_mem _
  refine (mem_divisor_space_iff_1 t0).2 ?_
  rw [← eq_add_of_sub_eq (posPart_sub_negPart (exists_monic_division_degree_bound k t))]
  exact posPart_nonneg _

theorem eventually_mem_multiple_pole_space {t f : L} :
    f ∈ valuation_subalgebra k t ↔ ∃ m₀ : ℕ, ∀ m ≥ m₀, f ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻) := by
  constructor
  · intro hf
    rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
    · exact ⟨0, fun _ _ => zero_mem _⟩
    refine ⟨∑ P ∈ (exists_monic_division_degree_bound k t)⁻.support, (-P.valuation_pow_degree_le_of_total_degree_le f).toNat, fun m hm => (mem_divisor_space_iff_2 pair_eq_code_of_equality).2 fun P => ?_⟩
    rw [Finsupp.smul_apply, nsmul_eq_mul, negative_divisor_apply]
    by_cases hP : P.1 t ≤ 1
    · have h1 := (P.valuation_exponent_nonneg f).2 (hf P hP)
      have h2 := (P.valuation_exponent_nonneg t).2 hP
      rw [max_eq_right (by omega), mul_zero, neg_zero]
      exact h1
    · have hs : P ∈ (exists_monic_division_degree_bound k t)⁻.support := by
        rw [Finsupp.mem_support_iff, Ne, negative_part_eq_zero_iff_valuation_le_one]
        exact hP
      have h1 := Finset.single_le_sum (f := fun P : PadicComplexValuation k L => (-P.valuation_pow_degree_le_of_total_degree_le f).toNat)
        (fun _ _ => Nat.zero_le _) hs
      have h2 : P.valuation_pow_degree_le_of_total_degree_le t < 0 := not_le.1 fun h => hP ((P.valuation_exponent_nonneg t).1 h)
      have h3 : ((-P.valuation_pow_degree_le_of_total_degree_le f).toNat : ℤ) ≤ m := by exact_mod_cast h1.trans hm
      have h4 := Int.self_le_toNat (-P.valuation_pow_degree_le_of_total_degree_le f)
      rw [max_eq_left (by omega)]
      nlinarith
  · rintro ⟨m₀, h⟩ P hP
    have := mem_divisor_space_iff.1 (h m₀ le_rfl) P
    rwa [Finsupp.smul_apply, negative_part_eq_zero_iff_valuation_le_one.2 hP, smul_zero, WithZero.exp_zero] at this

theorem mem_pole_space_iff {t f : L} (ht : t ≠ 0) (m : ℕ) :
    f ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻) ↔ f ∈ valuation_subalgebra k t ∧ f * t⁻¹ ^ m ∈ valuation_subalgebra k t⁻¹ := by
  rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
  · simp only [zero_mem, zero_mul, and_self]
  have hu : t⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  have h_loc_11950 (P : PadicComplexValuation k L) : P.valuation_pow_degree_le_of_total_degree_le (f * t⁻¹ ^ m) = P.valuation_pow_degree_le_of_total_degree_le f - m * P.valuation_pow_degree_le_of_total_degree_le t := by
    rw [P.valuation_exponent_mul pair_eq_code_of_equality hu, inv_pow, ← zpow_natCast, ← zpow_neg, P.valuation_exponent_zpow_1]
    ring
  simp only [mem_divisor_space_iff_2 pair_eq_code_of_equality, local_profiles_le_one, ← PadicComplexValuation.valuation_exponent_nonneg, valuation_exponent_inv_3, h_loc_11950, Finsupp.smul_apply,
    nsmul_eq_mul, negative_divisor_apply, ← forall_and]
  exact forall_congr' fun P => neg_mul_max_le_iff m _ _

theorem exists_prescribed_valuation_exponents {t : L} (ht : Transcendental k t) {Q : PadicComplexValuation k L} (hQ : Q.1 t ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (PadicComplexValuation k L), ∃ b ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻), b ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le b = 1 ∧
      ∀ Q' ∈ S, Q' ≠ Q → Q'.valuation_pow_degree_le_of_total_degree_le b = -(m • (exists_monic_division_degree_bound k t)⁻) Q' := by
  classical
  refine ⟨2 * prime_matrix_condition_of_siegel_geometry k L + 1, fun m hm S => ?_⟩
  have hH : 0 < (exists_monic_division_degree_bound k t)⁻.degree := degree_pole_pos_of_transcendental ht
  have h_ne_zero_368 : (exists_monic_division_degree_bound k t)⁻ Q = 0 := negative_part_eq_zero_iff_valuation_le_one.2 hQ
  have hm' : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) + 1 ≤ m := by exact_mod_cast hm
  obtain ⟨f, hf, pair_eq_code_of_equality, hS⟩ := exists_prescribed_valuations_1 (D := m • (exists_monic_division_degree_bound k t)⁻ - field_range_le_of_ratios_generate Q)
    (by rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; nlinarith) (insert Q S)
  refine ⟨f, theta_translate_mono (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hf, pair_eq_code_of_equality, ?_,
    fun Q' hQ' eva_108 => ?_⟩
  · rw [hS Q (Finset.mem_insert_self _ _), Finsupp.sub_apply, Finsupp.smul_apply, h_ne_zero_368, smul_zero,
      Finsupp.single_eq_same]
    norm_num
  · rw [hS Q' (Finset.mem_insert_of_mem hQ'), Finsupp.sub_apply, Finsupp.single_eq_of_ne eva_108,
      sub_zero]

end w_arith.scalar_extension_condition_1
