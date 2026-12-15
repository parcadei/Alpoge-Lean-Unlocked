import P.AffineRelationSystem_M56484

namespace ExplicitBounds_1

open w_arith (derivation_finset_prod)

private theorem arithmetic_product_nonneg (x : ℤ) : 0 ≤ derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)

private theorem integer_product_bound_mono {x y : ℤ} (h : |x| ≤ |y|) : derivation_finset_prod x ≤ derivation_finset_prod y := by
  unfold w_arith.derivation_finset_prod
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast h))

private theorem integer_height_mul_le (x y : ℤ) : derivation_finset_prod (x * y) ≤ derivation_finset_prod x + derivation_finset_prod y := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem log_int_cast_nat {n : ℕ} (hn : 1 ≤ n) : derivation_finset_prod (n : ℤ) = Real.log n := by
  unfold w_arith.derivation_finset_prod
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hn)]

private theorem abs_le_abs_of_dvd {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

private theorem integer_size_le_of_dvd {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : derivation_finset_prod x ≤ derivation_finset_prod y :=
  integer_product_bound_mono (abs_le_abs_of_dvd h hy)

private theorem finite_support_and_sum_factorization_log (n : ℕ) :
    (Function.support fun q : Nat.Primes =>
        (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ))
      ⊆ ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ))
        Subtype.val_injective.injOn) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    exact hq (by simp [h0])
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

private def integer_coefficient_1 (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

private def integer_coefficient_2 (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

private theorem integer_division_bounds {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    integer_coefficient_1 m n * m + integer_coefficient_2 m n * n = 1 ∧ 0 ≤ integer_coefficient_1 m n ∧
      integer_coefficient_1 m n < n ∧ |integer_coefficient_2 m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    rw [Int.emod_def]
    ring
  have hlo_200 : 0 ≤ integer_coefficient_1 m n := Int.emod_nonneg _ hn'.ne'
  have level_ne_one : integer_coefficient_1 m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : integer_coefficient_1 m n * m + integer_coefficient_2 m n * n = 1 := by
    unfold integer_coefficient_1 integer_coefficient_2
    linear_combination m * h2 - h1
  refine ⟨hsum, hlo_200, level_ne_one, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have par_101 := neg_abs_le m
  have p1 : 0 ≤ integer_coefficient_1 m n * (|m| + m) := mul_nonneg hlo_200 (by linarith)
  have p2 : 0 ≤ integer_coefficient_1 m n * (|m| - m) := mul_nonneg hlo_200 (by linarith)
  have projection_eq_of_bracket_eq_zero : 0 ≤ ((n : ℤ) - 1 - integer_coefficient_1 m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra! hc
    have transpose_mul_form_eq_form_mul : 0 ≤ (-|m| - 1 - integer_coefficient_2 m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra! hc
    have transpose_mul_form_eq_form_mul : 0 ≤ (integer_coefficient_2 m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

section h_arg_10001

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

open Classical in
private noncomputable def prime_exponent_vector_1 : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter
    fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

private noncomputable def matrix_weight_vector : ℕ := (prime_exponent_vector_1 cls a b f).prod (· ^ ·)

private noncomputable def prime_weight_shift : ℤ := a f / (matrix_weight_vector cls a b f : ℤ)

private noncomputable def prime_exponent_bound_2 : ℕ := Int.gcd (prime_weight_shift cls a b f) b

private noncomputable def left_integer_coefficient : ℤ := prime_weight_shift cls a b f / (prime_exponent_bound_2 cls a b f : ℤ)

private noncomputable def right_integer_coefficient : ℤ := b / (prime_exponent_bound_2 cls a b f : ℤ)

variable {cls a b f}

private theorem prime_class_of_mem_support {p : ℕ} (hp : p ∈ (prime_exponent_vector_1 cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold prime_exponent_vector_1 at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

private theorem factorization_matrix_weight :
    (matrix_weight_vector cls a b f).factorization = prime_exponent_vector_1 cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (prime_class_of_mem_support hp).1

private theorem matrix_weight_pos : 0 < matrix_weight_vector cls a b f := by
  unfold matrix_weight_vector Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (prime_class_of_mem_support hp).1.pos _

private theorem prime_exponent_eq_factorization_sub (q : Nat.Primes) :
    prime_exponent_vector_1 cls a b (cls q) q =
      (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  classical
  unfold prime_exponent_vector_1
  rw [Finsupp.filter_apply_pos _ _ ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

private theorem class_factor_dvd (ha : a f ≠ 0) : matrix_weight_vector cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (matrix_weight_pos cls a b f).ne'
    (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [factorization_matrix_weight, Finsupp.le_def]
  intro p
  unfold prime_exponent_vector_1
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

private theorem factorization_matrix_weight_apply {p : ℕ} (hp : p.Prime) (h : p ∣ matrix_weight_vector cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (matrix_weight_vector cls a b f).factorization p =
        (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (matrix_weight_pos cls a b f).ne' h
  rw [factorization_matrix_weight] at h1 ⊢
  obtain ⟨_, hc⟩ := prime_class_of_mem_support (Finsupp.mem_support_iff.mpr h1.ne')
  classical
  unfold prime_exponent_vector_1 at h1 ⊢
  rw [Finsupp.filter_apply_pos _ _ ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

private theorem coprime_class_factors {f f' : φ} (h : f ≠ f') :
    IsCoprime (matrix_weight_vector cls a b f : ℤ) (matrix_weight_vector cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun _ hp h1 h2 =>
    h ((factorization_matrix_weight_apply hp h1).1.symm.trans (factorization_matrix_weight_apply hp h2).1))

private theorem class_factor_of_prime_avoidance (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (transformed_vector_eigenvalue : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    let u := matrix_weight_vector cls a b f
    let B := right_integer_coefficient cls a b f
    0 < (u : ℤ) ∧ left_integer_coefficient cls a b f * u * b = B * a f ∧
      integer_coefficient_1 (B * d f) u * B * d f + integer_coefficient_2 (B * d f) u * u = 1 ∧
      derivation_finset_prod u ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (left_integer_coefficient cls a b f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod B ≤ derivation_finset_prod b ∧
      derivation_finset_prod (integer_coefficient_1 (B * d f) u) ≤ derivation_finset_prod (a f) ∧
      derivation_finset_prod (integer_coefficient_2 (B * d f) u) ≤ derivation_finset_prod b + derivation_finset_prod (d f) + 1 := by
  intro u B
  have hu : 0 < u := matrix_weight_pos cls a b f
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hua : (u : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (class_factor_dvd ha)
  have h_loc_11972 : prime_weight_shift cls a b f * u = a f := Int.ediv_mul_cancel hua
  have hg : 0 < prime_exponent_bound_2 cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hA : left_integer_coefficient cls a b f * prime_exponent_bound_2 cls a b f = prime_weight_shift cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : B * prime_exponent_bound_2 cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h_ne_zero_798 : prime_weight_shift cls a b f ≠ 0 := by
    rintro h0
    exact ha (by rw [← h_loc_11972, h0, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro h0
    exact hb (by rw [← hB, h0, zero_mul])
  have h_loc_7283 : B ∣ b := ⟨_, hB.symm⟩
  have hcop : IsCoprime (B * d f) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu projection_intertwines_matrix => ?_)
    obtain ⟨hc, hlt, shear_error_le_max⟩ := factorization_matrix_weight_apply hp hpu
    change u.factorization p = _ at shear_error_le_max
    rw [Int.natAbs_mul] at projection_intertwines_matrix
    rcases (Nat.Prime.dvd_mul hp).mp projection_intertwines_matrix with h_monic_25 | hpd
    · have e1 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h_ne_zero_798) hu.ne')
      have e2 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0) hg.ne')
      have spe_100 := congrArg (· p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h_ne_zero_798)
        (Int.natAbs_ne_zero.mpr hb))
      have h_loc_18995 : (prime_weight_shift cls a b f).natAbs * u = (a f).natAbs := by
        rw [← h_loc_11972, Int.natAbs_mul, Int.natAbs_natCast]
      have h_le_952 : B.natAbs * prime_exponent_bound_2 cls a b f = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hB
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 spe_100
      rw [h_loc_18995] at e1
      rw [h_le_952] at e2
      have finite_prime_condition_of_max_valuation_diff := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) h_monic_25
      have integral_polynomial_hypothesis_of_aux_conditions : min ((prime_weight_shift cls a b f).natAbs.factorization p)
          (b.natAbs.factorization p) = (prime_exponent_bound_2 cls a b f).factorization p := spe_100.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, hlo_200, level_ne_one, h_loc_24055⟩ := integer_division_bounds (mul_ne_zero hB0 transformed_vector_eigenvalue) hu hcop
  have h_loc_2743 : (u : ℤ) ≤ |a f| := (abs_of_pos hu').symm ▸ abs_le_abs_of_dvd hua ha
  refine ⟨hu', ?_, by linear_combination hbz, integer_size_le_of_dvd hua ha,
    integer_size_le_of_dvd ⟨prime_exponent_bound_2 cls a b f * u, by linear_combination -h_loc_11972 - (u : ℤ) * hA⟩ ha,
    integer_size_le_of_dvd h_loc_7283 hb, integer_product_bound_mono (by rw [abs_of_nonneg hlo_200]; linarith), ?_⟩
  · apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    linear_combination ((u : ℤ) * b) * hA - a f * hB + b * h_loc_11972
  · calc derivation_finset_prod (integer_coefficient_2 (B * d f) u) ≤ derivation_finset_prod (B * d f) := integer_product_bound_mono h_loc_24055
      _ ≤ derivation_finset_prod B + derivation_finset_prod (d f) := integer_height_mul_le _ _
      _ ≤ derivation_finset_prod b + derivation_finset_prod (d f) + 1 := by linarith [integer_size_le_of_dvd h_loc_7283 hb]

private theorem prime_log_le_sum_factorizations [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0)
    (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((matrix_weight_vector cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  have := Fact.mk q.prop
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have wed_100 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb),
      padicValRat.of_int, padicValRat.of_int, Nat.factorization_def _ q.prop,
      Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [wed_100]; push_cast; ring
    _ ≤ ((matrix_weight_vector cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        gcongr
        rw [factorization_matrix_weight, prime_exponent_eq_factorization_sub]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((matrix_weight_vector cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((matrix_weight_vector cls a b f).factorization q : ℝ) *
          Real.log (q : ℕ)) (fun f _ => mul_nonneg (Nat.cast_nonneg _) exh_100) (Finset.mem_univ _)

private theorem prime_log_le_sum_class_heights [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, derivation_finset_prod (matrix_weight_vector cls a b f : ℤ) := by
  have hfin f := (finite_support_and_sum_factorization_log (matrix_weight_vector cls a b f)).1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((matrix_weight_vector cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f,
            ((matrix_weight_vector cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (prime_log_le_sum_factorizations hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes,
            ((matrix_weight_vector cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, derivation_finset_prod (matrix_weight_vector cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(finite_support_and_sum_factorization_log _).2,
            log_int_cast_nat (matrix_weight_pos cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => arithmetic_product_nonneg _

end h_arg_10001

theorem exists_positive_bezout_data {φ : Type} [Fintype φ] (cls : Nat.Primes → φ) {a d : φ → ℤ} {b : ℤ}
    (hb : b ≠ 0) (eventually_det_norm_controls_sum : ∀ f, a f ≠ 0 ∧ d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
        lam f * B f * d f + mu f * u f = 1 ∧ derivation_finset_prod (u f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (A f) ≤ derivation_finset_prod (a f) ∧
        derivation_finset_prod (B f) ≤ derivation_finset_prod b ∧ derivation_finset_prod (lam f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (mu f) ≤ derivation_finset_prod b + derivation_finset_prod (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, derivation_finset_prod (u f) :=
  ⟨fun f => matrix_weight_vector cls a b f, left_integer_coefficient cls a b, right_integer_coefficient cls a b,
    fun f => integer_coefficient_1 (right_integer_coefficient cls a b f * d f) (matrix_weight_vector cls a b f),
    fun f => integer_coefficient_2 (right_integer_coefficient cls a b f * d f) (matrix_weight_vector cls a b f),
    fun f => class_factor_of_prime_avoidance d hb (eventually_det_norm_controls_sum f).1 (eventually_det_norm_controls_sum f).2 hd, fun _ _ h => coprime_class_factors h,
    prime_log_le_sum_class_heights hb fun f => (eventually_det_norm_controls_sum f).1⟩

end ExplicitBounds_1
