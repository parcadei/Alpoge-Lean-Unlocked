module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

open scoped BigOperators
noncomputable section

namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.PrimeExponent

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

theorem arithmetic_product_nonneg (x : ℤ) : 0 ≤ derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)

theorem integer_product_bound_mono {x y : ℤ} (h : |x| ≤ |y|) : derivation_finset_prod x ≤ derivation_finset_prod y := by
  unfold derivation_finset_prod
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem integer_height_mul_le (x y : ℤ) : derivation_finset_prod (x * y) ≤ derivation_finset_prod x + derivation_finset_prod y := by
  unfold derivation_finset_prod
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by linarith))

theorem log_int_cast_nat {n : ℕ} (hn : 1 ≤ n) : derivation_finset_prod (n : ℤ) = Real.log n := by
  unfold derivation_finset_prod
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right h]

theorem abs_le_abs_of_dvd {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

theorem finite_support_and_sum_factorization_log {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)) ⊆
      ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ)) (Function.Injective.injOn (f := fun q : Nat.Primes => (q : ℕ)) fun _ _ h => Subtype.ext h)) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    apply hq
    simp [h0]
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

def integer_coefficient_1 (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

def integer_coefficient_2 (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

theorem integer_division_bounds {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    integer_coefficient_1 m n * m + integer_coefficient_2 m n * n = 1 ∧ 0 ≤ integer_coefficient_1 m n ∧ integer_coefficient_1 m n < n ∧
      |integer_coefficient_2 m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    first
      | exact Int.emod_add_mul_ediv _ _
      | exact Int.h_arg_11427 _ _
      | (rw [Int.emod_def]; ring)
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
  · by_contra hc
    push_neg at hc
    have transpose_mul_form_eq_form_mul : 0 ≤ (-|m| - 1 - integer_coefficient_2 m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have transpose_mul_form_eq_form_mul : 0 ≤ (integer_coefficient_2 m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

open Classical in
def exists_valuation_pow_eq_inv : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

def weighted_sum_on_count_fibre : ℕ := (exists_valuation_pow_eq_inv cls a b f).prod (· ^ ·)

def polynomial_list_entry : ℤ := a f / (weighted_sum_on_count_fibre cls a b f : ℤ)

def exists_common_field_of_same_relations : ℕ := Int.gcd (polynomial_list_entry cls a b f) b

def auxiliary_variable_polynomial_transform : ℤ := polynomial_list_entry cls a b f / (exists_common_field_of_same_relations cls a b f : ℤ)

def exists_common_polynomial_denominator : ℤ := b / (exists_common_field_of_same_relations cls a b f : ℤ)

variable {cls a b f}

theorem prime_class_of_mem_support {p : ℕ} (hp : p ∈ (exists_valuation_pow_eq_inv cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold exists_valuation_pow_eq_inv at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

theorem factorization_weighted_fibre : (weighted_sum_on_count_fibre cls a b f).factorization = exists_valuation_pow_eq_inv cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (prime_class_of_mem_support hp).1

theorem count_fiber_sum_pos : 0 < weighted_sum_on_count_fibre cls a b f := by
  unfold weighted_sum_on_count_fibre Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (prime_class_of_mem_support hp).1.pos _

theorem prime_fibre_factorization_eq_sub (q : Nat.Primes) :
    exists_valuation_pow_eq_inv cls a b (cls q) q = (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  unfold exists_valuation_pow_eq_inv
  rw [Finsupp.filter_apply, if_pos ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

theorem fiber_weight_dvd (ha : a f ≠ 0) : weighted_sum_on_count_fibre cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (count_fiber_sum_pos cls a b f).ne' (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [factorization_weighted_fibre, Finsupp.le_def]
  intro p
  unfold exists_valuation_pow_eq_inv
  rw [Finsupp.filter_apply]
  split_ifs
  · rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem factorization_weighted_fibre_apply {p : ℕ} (hp : p.Prime) (h : p ∣ weighted_sum_on_count_fibre cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (weighted_sum_on_count_fibre cls a b f).factorization p = (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (count_fiber_sum_pos cls a b f).ne' h
  rw [factorization_weighted_fibre] at h1 ⊢
  obtain ⟨_, hc⟩ := prime_class_of_mem_support (Finsupp.mem_support_iff.mpr h1.ne')
  unfold exists_valuation_pow_eq_inv at h1 ⊢
  rw [Finsupp.filter_apply, if_pos ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

theorem spec (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (transformed_vector_eigenvalue : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    0 < (weighted_sum_on_count_fibre cls a b f : ℤ) ∧
      auxiliary_variable_polynomial_transform cls a b f * weighted_sum_on_count_fibre cls a b f * b = exists_common_polynomial_denominator cls a b f * a f ∧
      integer_coefficient_1 (exists_common_polynomial_denominator cls a b f * d f) (weighted_sum_on_count_fibre cls a b f) * exists_common_polynomial_denominator cls a b f * d f +
          integer_coefficient_2 (exists_common_polynomial_denominator cls a b f * d f) (weighted_sum_on_count_fibre cls a b f) * weighted_sum_on_count_fibre cls a b f = 1 ∧
      derivation_finset_prod (weighted_sum_on_count_fibre cls a b f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (auxiliary_variable_polynomial_transform cls a b f) ≤ derivation_finset_prod (a f) ∧
      derivation_finset_prod (exists_common_polynomial_denominator cls a b f) ≤ derivation_finset_prod b ∧
      derivation_finset_prod (integer_coefficient_1 (exists_common_polynomial_denominator cls a b f * d f) (weighted_sum_on_count_fibre cls a b f)) ≤ derivation_finset_prod (a f) ∧
      derivation_finset_prod (integer_coefficient_2 (exists_common_polynomial_denominator cls a b f * d f) (weighted_sum_on_count_fibre cls a b f)) ≤ derivation_finset_prod b + derivation_finset_prod (d f) + 1 := by
  have hu := count_fiber_sum_pos cls a b f
  have hu' : (0 : ℤ) < weighted_sum_on_count_fibre cls a b f := by exact_mod_cast hu
  have h_loc_18910 : (weighted_sum_on_count_fibre cls a b f : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (fiber_weight_dvd ha)
  have h_loc_11972 : polynomial_list_entry cls a b f * weighted_sum_on_count_fibre cls a b f = a f := Int.ediv_mul_cancel h_loc_18910
  have hg : 0 < exists_common_field_of_same_relations cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hg' : ((exists_common_field_of_same_relations cls a b f : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hA : auxiliary_variable_polynomial_transform cls a b f * exists_common_field_of_same_relations cls a b f = polynomial_list_entry cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : exists_common_polynomial_denominator cls a b f * exists_common_field_of_same_relations cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h_ne_zero_798 : polynomial_list_entry cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h_loc_11972
    exact ha h_loc_11972.symm
  have hB0 : exists_common_polynomial_denominator cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hB
    exact hb hB.symm
  have heq : auxiliary_variable_polynomial_transform cls a b f * weighted_sum_on_count_fibre cls a b f * b = exists_common_polynomial_denominator cls a b f * a f := by
    apply mul_right_cancel₀ hg'
    linear_combination ((weighted_sum_on_count_fibre cls a b f : ℤ) * b) * hA - a f * hB + b * h_loc_11972
  have hcop : IsCoprime (exists_common_polynomial_denominator cls a b f * d f) (weighted_sum_on_count_fibre cls a b f : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu projection_intertwines_matrix => ?_)
    obtain ⟨hc, hlt, shear_error_le_max⟩ := factorization_weighted_fibre_apply hp hpu
    rw [Int.natAbs_mul] at projection_intertwines_matrix
    rcases (Nat.Prime.dvd_mul hp).mp projection_intertwines_matrix with h_monic_25 | hpd
    ·
      have e1 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h_ne_zero_798)
        (count_fiber_sum_pos cls a b f).ne')
      have e2 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0)
        hg.ne')
      have spe_100 := congrArg (fun F => F p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h_ne_zero_798)
        (Int.natAbs_ne_zero.mpr hb))
      have h_loc_18995 : (polynomial_list_entry cls a b f).natAbs * weighted_sum_on_count_fibre cls a b f = (a f).natAbs := by
        rw [← h_loc_11972, Int.natAbs_mul, Int.natAbs_natCast]
      have h_le_952 : (exists_common_polynomial_denominator cls a b f).natAbs * exists_common_field_of_same_relations cls a b f = b.natAbs := by
        have h := congrArg Int.natAbs hB
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hgn : exists_common_field_of_same_relations cls a b f = Nat.gcd (polynomial_list_entry cls a b f).natAbs b.natAbs := rfl
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 spe_100
      rw [h_loc_18995] at e1
      rw [h_le_952] at e2
      rw [← hgn] at spe_100
      have finite_prime_condition_of_max_valuation_diff := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) h_monic_25
      have integral_polynomial_hypothesis_of_aux_conditions : min ((polynomial_list_entry cls a b f).natAbs.factorization p) (b.natAbs.factorization p) =
          (exists_common_field_of_same_relations cls a b f).factorization p := spe_100.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, hlo_200, level_ne_one, h_loc_24055⟩ := integer_division_bounds (mul_ne_zero hB0 transformed_vector_eigenvalue) hu hcop
  have hua : |(weighted_sum_on_count_fibre cls a b f : ℤ)| ≤ |a f| := abs_le_abs_of_dvd h_loc_18910 ha
  rw [abs_of_pos hu'] at hua
  refine ⟨hu', heq, by linear_combination hbz, integer_product_bound_mono (by rw [abs_of_pos hu']; exact hua),
    integer_product_bound_mono (abs_le_abs_of_dvd ⟨exists_common_field_of_same_relations cls a b f * weighted_sum_on_count_fibre cls a b f, by linear_combination -h_loc_11972 - (weighted_sum_on_count_fibre cls a b f : ℤ) * hA⟩ ha),
    integer_product_bound_mono (abs_le_abs_of_dvd ⟨exists_common_field_of_same_relations cls a b f, hB.symm⟩ hb),
    integer_product_bound_mono (by rw [abs_of_nonneg hlo_200]; linarith), ?_⟩
  calc derivation_finset_prod (integer_coefficient_2 (exists_common_polynomial_denominator cls a b f * d f) (weighted_sum_on_count_fibre cls a b f))
      ≤ derivation_finset_prod (exists_common_polynomial_denominator cls a b f * d f) := integer_product_bound_mono h_loc_24055
    _ ≤ derivation_finset_prod (exists_common_polynomial_denominator cls a b f) + derivation_finset_prod (d f) := integer_height_mul_le _ _
    _ ≤ derivation_finset_prod b + derivation_finset_prod (d f) + 1 := by
        have := integer_product_bound_mono (abs_le_abs_of_dvd ⟨exists_common_field_of_same_relations cls a b f, hB.symm⟩ hb)
        linarith

theorem integral_mul_shift_bound [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((weighted_sum_on_count_fibre cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  haveI := Fact.mk q.prop
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have wed_100 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb), padicValRat.of_int,
      padicValRat.of_int, Nat.factorization_def _ q.prop, Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [wed_100]; push_cast; ring
    _ ≤ ((weighted_sum_on_count_fibre cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ exh_100
        rw [factorization_weighted_fibre, prime_fibre_factorization_eq_sub]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((weighted_sum_on_count_fibre cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((weighted_sum_on_count_fibre cls a b f).factorization q : ℝ) * Real.log (q : ℕ))
          (fun f _ => mul_nonneg (Nat.cast_nonneg _) exh_100) (Finset.mem_univ _)

theorem sum_padic_log_le_fibre_sum [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, derivation_finset_prod (weighted_sum_on_count_fibre cls a b f : ℤ) := by
  have hfin : ∀ f, (Function.support fun q : Nat.Primes =>
      ((weighted_sum_on_count_fibre cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite :=
    fun f => (finite_support_and_sum_factorization_log (count_fiber_sum_pos cls a b f).ne').1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((weighted_sum_on_count_fibre cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f, ((weighted_sum_on_count_fibre cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (integral_mul_shift_bound hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes, ((weighted_sum_on_count_fibre cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, derivation_finset_prod (weighted_sum_on_count_fibre cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(finite_support_and_sum_factorization_log (count_fiber_sum_pos cls a b f).ne').2, log_int_cast_nat (count_fiber_sum_pos cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => arithmetic_product_nonneg _

theorem coprime_distinct_fibres {f f' : φ} (h : f ≠ f') :
    IsCoprime (weighted_sum_on_count_fibre cls a b f : ℤ) (weighted_sum_on_count_fibre cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun p hp h1 h2 =>
    h ((factorization_weighted_fibre_apply hp h1).1.symm.trans (factorization_weighted_fibre_apply hp h2).1))

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.PrimeExponent

open w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.PrimeExponent in
theorem w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.commuting_nilpotent_derivation_reduction : w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.ParameterFamilyControl := by
  intro φ _ cls a d b hb eventually_det_norm_controls_sum hd
  refine ⟨fun f => (weighted_sum_on_count_fibre cls a b f : ℤ), auxiliary_variable_polynomial_transform cls a b, exists_common_polynomial_denominator cls a b,
    fun f => integer_coefficient_1 (exists_common_polynomial_denominator cls a b f * d f) (weighted_sum_on_count_fibre cls a b f),
    fun f => integer_coefficient_2 (exists_common_polynomial_denominator cls a b f * d f) (weighted_sum_on_count_fibre cls a b f),
    fun f => spec d hb (eventually_det_norm_controls_sum f).1 (eventually_det_norm_controls_sum f).2 hd, fun f f' h => coprime_distinct_fibres h,
    sum_padic_log_le_fibre_sum hb fun f => (eventually_det_norm_controls_sum f).1⟩
