module
public import P.ScalarSubobjectTransform_M21319
public import P.ExistsPrimePowerSeparator_M82668

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102

variable {L : Type} [Field L] [NumberField L] {P : Nat.Primes}

theorem prime_int_cast (P : Nat.Primes) : Prime ((P : ℕ) : ℤ) :=
  Nat.prime_iff_prime_int.mp P.2

instance prime_span_is_maximal_1 (P : Nat.Primes) : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (prime_int_cast P).irreducible

theorem lies_over_span_prime_iff_mem (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (prime_int_cast P)]
  simp

theorem ramification_index_eq_one (hP : Num_100 L P) (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.ramificationIdx ℤ = 1 := by
  haveI : Algebra.IsUnramifiedAt ℤ 𝔔 :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (prime_int_cast P)).mp hP 𝔔 inferInstance
      (by simpa using h)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

theorem span_prime_eq_prod_primes_over (hP : Num_100 L P) :
    Ideal.span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
  have eva_108 : Ideal.span {((P : ℕ) : ℤ)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (prime_int_cast P).ne_zero
  have is_unit_of_matrix_base_change := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) eva_108
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at is_unit_of_matrix_base_change
  rw [is_unit_of_matrix_base_change]
  refine Finset.prod_congr rfl fun 𝔔 h_arg_12172 => ?_
  have h_mem_2239 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_arg_12172
  haveI := h_mem_2239.1
  haveI := h_mem_2239.2
  rw [ramification_index_eq_one hP 𝔔 ((lies_over_span_prime_iff_mem 𝔔).mp h_mem_2239.2), pow_one]

theorem maximal_of_contains_prime (𝔔 : Ideal (𝓞 L)) [h_arg_12172 : 𝔔.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.IsMaximal :=
  h_arg_12172.isMaximal fun hb => Nat.cast_ne_zero.mpr P.2.ne_zero (Ideal.mem_bot.mp (hb ▸ h))

theorem prime_not_mem_prime_ideal_sq (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_prime_20 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by
  intro h2
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (lies_over_span_prime_iff_mem 𝔓).mpr h_prime_20
  have eva_108 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simpa using (prime_int_cast P).ne_zero
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {((P : ℕ) : ℤ)}) (q := 𝔓) eva_108
  rw [ramification_index_eq_one hP 𝔓 h_prime_20] at he
  have is_unit_of_matrix_base_change : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((P : ℕ) : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 := by
    rw [is_unit_of_matrix_base_change, Ideal.span_le, Set.singleton_subset_iff]
    exact h_prime_20
  have h_loc_10168 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 ^ 2 := by
    rw [is_unit_of_matrix_base_change, Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  exact (Ideal.ramificationIdx'_ne_one_iff hle).mpr h_loc_10168 he

theorem mem_span_pow_of_mem_prime_powers (hP : Num_100 L P) (N : ℕ) (a : 𝓞 L)
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  rw [← Ideal.span_singleton_pow, span_prime_eq_prod_primes_over hP, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf]
    intro 𝔔 h_arg_12172
    have h_mem_2239 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_arg_12172
    haveI := h_mem_2239.1
    exact ha 𝔔 h_mem_2239.1 ((lies_over_span_prime_iff_mem 𝔔).mp h_mem_2239.2)
  · intro 𝔔 h_arg_12172 h_arg_549 h_mem_2239 eva_108
    have h1 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_arg_12172
    have h2 : h_arg_549 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using h_mem_2239
    haveI := h1.1
    haveI := h2.1
    haveI := maximal_of_contains_prime 𝔔 ((lies_over_span_prime_iff_mem 𝔔).mp h1.2)
    haveI := maximal_of_contains_prime h_arg_549 ((lies_over_span_prime_iff_mem h_arg_549).mp h2.2)
    exact (Ideal.isCoprime_of_isMaximal eva_108).pow

theorem exists_prime_power_separators (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_prime_20 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, adic_sequence_condition P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  choose ε congruent_one_pow hε0 using fun N => exists_prime_power_separator (L := L) P.2 𝔓 h_prime_20 N
  refine ⟨ε, fun N => ⟨?_, ?_⟩, congruent_one_pow, hε0⟩
  · refine mem_span_pow_of_mem_prime_powers hP N _ fun 𝔔 h_arg_12172 h_arg_5070 => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | eva_108
    · rw [show ε N * ε N - ε N = (ε N - 1) * ε N by ring]
      exact Ideal.mul_mem_right _ _ (congruent_one_pow N)
    · rw [show ε N * ε N - ε N = ε N * (ε N - 1) by ring]
      exact Ideal.mul_mem_right _ _ (hε0 N 𝔔 h_arg_12172 h_arg_5070 eva_108)
  · refine mem_span_pow_of_mem_prime_powers hP N _ fun 𝔔 h_arg_12172 h_arg_5070 => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | eva_108
    · rw [show ε (N + 1) - ε N = (ε (N + 1) - 1) - (ε N - 1) by ring]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (congruent_one_pow (N + 1))) (congruent_one_pow N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 (N + 1) 𝔔 h_arg_12172 h_arg_5070 eva_108))
        (hε0 N 𝔔 h_arg_12172 h_arg_5070 eva_108)

theorem exists_eval_encoding (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_prime_20 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ val : 𝓞 L → ℕ, (∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) ∧ val ((P : ℕ) : 𝓞 L) = 1 := by
  classical
  have hex : ∀ a : 𝓞 L, a ≠ 0 → ∃ n, a ∉ 𝔓 ^ (n + 1) := by
    intro a ha
    by_contra szp_100
    push_neg at szp_100
    apply ha
    have hmem : a ∈ ⨅ i : ℕ, 𝔓 ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ n => exact szp_100 n
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := 𝔓) ‹𝔓.IsPrime›.ne_top
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  have key : ∀ (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ), a ∈ 𝔓 ^ n ↔ n ≤ Nat.find (hex a ha) := by
    intro a ha n
    constructor
    · intro hn
      by_contra hlt
      push_neg at hlt
      exact Nat.find_spec (hex a ha) (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hn)
    · intro hn
      cases n with
      | zero => simp
      | succ m => exact not_not.mp (Nat.find_min (hex a ha) (show m < Nat.find (hex a ha) by omega))
  have hP0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  refine ⟨fun a => if ha : a ≠ 0 then Nat.find (hex a ha) else 0, fun a ha n => ?_, ?_⟩
  · dsimp only
    rw [dif_pos ha]
    exact key a ha n
  · dsimp only
    rw [dif_pos hP0]
    have h1 := (key _ hP0 1).mp (by simpa using h_prime_20)
    have h2 := mt (key _ hP0 2).mpr (prime_not_mem_prime_ideal_sq hP 𝔓 h_prime_20)
    omega

theorem prime_ideal_residue_card (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_prime_20 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < prime_ideal_index L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ prime_ideal_index L P 𝔓 := by
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (lies_over_span_prime_iff_mem 𝔓).mpr h_prime_20
  have hN := Ideal.natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at hN
  have hf : prime_ideal_index L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    unfold prime_ideal_index
    rw [← hN, Nat.log_pow P.2.one_lt]
  have hcard : Nat.card (𝓞 L ⧸ 𝔓) = Ideal.absNorm 𝔓 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact Ideal.inertiaDeg_pos 𝔓 ℤ
  · rw [hcard, hf, hN]

end com_125.Field
