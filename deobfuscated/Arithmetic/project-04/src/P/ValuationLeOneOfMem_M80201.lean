import P.ExistsIntermediateFieldWithIndepGenera_M33801

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open Polynomial E291425

noncomputable section

theorem A.mul_lt_one_of_lt_of_le_4 (O : ValuationSubring base_field) {a b : O.ValueGroup} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem A.valuation_le_one_of_mem (O : ValuationSubring base_field) {x : base_field} (hx : x ∈ O) : O.valuation x ≤ 1 :=
  (O.valuation_le_one_iff x).2 hx

theorem A.valuation_nat_cast_of_not_dvd_1 (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : base_field) < 1) {n : ℕ}
    (hn : ¬ p ∣ n) : O.valuation (n : base_field) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have h1 : (u : base_field) * p + (w : base_field) * n = 1 := by exact_mod_cast huw
  refine le_antisymm (A.valuation_le_one_of_mem O (natCast_mem O n)) (not_lt.1 fun hlt => ?_)
  have h2 : O.valuation ((u : base_field) * p + (w : base_field) * n) < 1 := by
    refine O.valuation.map_add_lt ?_ ?_
    · rw [O.valuation.map_mul, mul_comm]; exact A.mul_lt_one_of_lt_of_le_4 O h (A.valuation_le_one_of_mem O (intCast_mem O u))
    · rw [O.valuation.map_mul, mul_comm]; exact A.mul_lt_one_of_lt_of_le_4 O hlt (A.valuation_le_one_of_mem O (intCast_mem O w))
  rw [h1, O.valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem A.valuation_nat_eq_prime_pow_1 (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : base_field) < 1) {n : ℕ}
    (hn : n ≠ 0) : ∃ e : ℕ, O.valuation (n : base_field) = O.valuation (p : base_field) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨e, by rw [Nat.cast_mul, Nat.cast_pow, O.valuation.map_mul, O.valuation.map_pow,
    A.valuation_nat_cast_of_not_dvd_1   O hp h hn', mul_one]⟩

theorem A.valuation_int_eq_prime_pow (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : base_field) < 1) {N : ℤ}
    (hN : N ≠ 0) : ∃ e : ℕ, O.valuation (N : base_field) = O.valuation (p : base_field) ^ e := by
  obtain ⟨e, he⟩ := A.valuation_nat_eq_prime_pow_1 O hp h (Int.natAbs_ne_zero.2 hN)
  refine ⟨e, ?_⟩
  rcases Int.natAbs_eq N with h' | h'
  · rw [h', Int.cast_natCast]; exact he
  · rw [h', Int.cast_neg, Int.cast_natCast, O.valuation.map_neg]; exact he

theorem A.aeval_int_mem_valuation_ring (O : ValuationSubring base_field) {y : base_field} (hy : y ∈ O) (Q : ℤ[X]) : aeval y Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => zsmul_mem (pow_mem hy i) _

theorem A.exists_prime_pow_le_valuation (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : base_field) < 1) {y : base_field}
    (hy : y ∈ O) (hy0 : y ≠ 0) : ∃ K : ℕ, O.valuation (p : base_field) ^ K ≤ O.valuation y := by
  obtain ⟨P, hP0, h_loc_15097⟩ : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ base_field).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero] at hPQ hQ
  rw [X_dvd_iff] at hQ
  have h_ne_zero_775 : aeval y Q = 0 := by
    rw [hPQ, map_mul, map_pow, aeval_X] at h_loc_15097
    exact (mul_eq_zero.1 h_loc_15097).resolve_left (pow_ne_zero _ hy0)
  have key : ((Q.coeff 0 : ℤ) : base_field) = -(y * aeval y Q.divX) := by
    have h3 := congrArg (aeval y) (X_mul_divX_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, h_ne_zero_775, eq_intCast] at h3
    linear_combination h3
  obtain ⟨e, he⟩ := A.valuation_int_eq_prime_pow O hp h hQ
  refine ⟨e, ?_⟩
  rw [← he, key, O.valuation.map_neg, O.valuation.map_mul]
  exact mul_le_of_le_one_right' (A.valuation_le_one_of_mem O (A.aeval_int_mem_valuation_ring O hy _))

theorem A.root_mem_of_monic_integral_coeffs (O : ValuationSubring base_field) {χ : base_field[X]} (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ O) {a : base_field}
    (ha : χ.eval a = 0) : a ∈ O := by
  by_contra hao
  have h1 : 1 < O.valuation a := not_le.1 fun h' => hao ((O.valuation_le_one_iff a).1 h')
  have hsum := ha
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hsum
  rcases Nat.eq_zero_or_pos χ.natDegree with h0 | h0
  · rw [h0, Finset.sum_range_zero, pow_zero, zero_add] at hsum; exact one_ne_zero hsum
  have hb : O.valuation (∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i) ≤
      O.valuation a ^ (χ.natDegree - 1) := by
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [O.valuation.map_mul, O.valuation.map_pow]
    rw [Finset.mem_range] at hi
    exact (mul_le_of_le_one_left' (A.valuation_le_one_of_mem O (hc i))).trans (pow_le_pow_right₀ h1.le (by omega))
  have he : a ^ χ.natDegree = -∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i := by
    linear_combination hsum
  have h2 : O.valuation a ^ (χ.natDegree - 1) * O.valuation a ≤ O.valuation a ^ (χ.natDegree - 1) * 1 := by
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel h0, ← O.valuation.map_pow, he, O.valuation.map_neg]; exact hb
  have eva_108 : O.valuation a ^ (χ.natDegree - 1) ≠ 0 := pow_ne_zero _ (lt_trans zero_lt_one h1).ne'
  exact absurd (le_of_mul_le_mul_left h2 (zero_lt_iff.2 eva_108)) (not_le.2 h1)

def A.subfield_valuation_mem_zpowers (O : ValuationSubring base_field) (p : ℕ) (E : Subfield base_field) : Prop :=
  ∀ x ∈ E, x ≠ 0 → ∃ k : ℤ, O.valuation x = O.valuation (p : base_field) ^ k

def A.valuation_subfield_subring (O : ValuationSubring base_field) (E : Subfield base_field) : Subring base_field := E.toSubring ⊓ O.toSubring

theorem A.mem_valuation_subfield_subring_iff (O : ValuationSubring base_field) {E : Subfield base_field} {x : base_field} : x ∈ A.valuation_subfield_subring O E ↔ x ∈ E ∧ x ∈ O :=
  Subring.mem_inf

def A.valuation_polynomial_eval_1 (O : ValuationSubring base_field) (E : Subfield base_field) (a : base_field) (g : (A.valuation_subfield_subring O E)[X]) : base_field :=
  g.eval₂ (A.valuation_subfield_subring O E).subtype a

theorem A.valuation_eval_mem (O : ValuationSubring base_field) {E : Subfield base_field} {a : base_field} (ha : a ∈ O) (g : (A.valuation_subfield_subring O E)[X]) :
    A.valuation_polynomial_eval_1 O E a g ∈ O := by
  rw [A.valuation_polynomial_eval_1, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((A.mem_valuation_subfield_subring_iff O).1 (g.coeff i).2).2 (pow_mem ha i)

theorem A.div_prime_mem_of_valuation_lt_one (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) (h_loc_17970 : O.valuation (p : base_field) < 1)
    {E : Subfield base_field} (hE : A.subfield_valuation_mem_zpowers O p E) {x : base_field} (hx : x ∈ A.valuation_subfield_subring O E) (wed_100 : O.valuation x < 1) :
    x / p ∈ A.valuation_subfield_subring O E := by
  rw [A.mem_valuation_subfield_subring_iff] at hx ⊢
  refine ⟨div_mem hx.1 (natCast_mem E p), ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact O.zero_mem
  obtain ⟨k, hk⟩ := hE x hx.1 hx0
  have hp0 : O.valuation (p : base_field) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have h_loc_22142 : O.valuation (p : base_field) ≤ 1 := A.valuation_le_one_of_mem O (natCast_mem O p)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hk
    rcases m with _ | m
    · rw [pow_zero] at hk; rw [hk] at wed_100; exact absurd wed_100 (lt_irrefl _)
    · apply (O.valuation_le_one_iff _).1
      rw [map_div₀, hk, pow_succ, mul_div_cancel_right₀ _ hp0]
      exact pow_le_one₀ zero_le' h_loc_22142
  · exfalso
    rw [zpow_neg, zpow_natCast] at hk
    have h1 : O.valuation x * O.valuation (p : base_field) ^ m = 1 := by rw [hk, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    exact absurd h1 (ne_of_lt (A.mul_lt_one_of_lt_of_le_4 O wed_100 (pow_le_one₀ zero_le' h_loc_22142)))

theorem A.exists_bound_of_small_coeffs (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) (h_loc_17970 : O.valuation (p : base_field) < 1)
    {E : Subfield base_field} (hE : A.subfield_valuation_mem_zpowers O p E) (g : (A.valuation_subfield_subring O E)[X]) (hg : ∀ i, O.valuation (g.coeff i : base_field) < 1) :
    ∃ r : (A.valuation_subfield_subring O E)[X], g = C (p : A.valuation_subfield_subring O E) * r := by
  refine ⟨∑ i ∈ g.support, monomial i ⟨(g.coeff i : base_field) / p, A.div_prime_mem_of_valuation_lt_one O hp h_loc_17970 hE (g.coeff i).2 (hg i)⟩, ?_⟩
  conv_lhs => rw [g.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_monomial]
  congr 1
  apply Subtype.ext
  show (g.coeff i : base_field) = (p : base_field) * ((g.coeff i : base_field) / p)
  have hp0 : (p : base_field) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  field_simp

theorem A.exists_minimal_residue_polynomial (O : ValuationSubring base_field) {E : Subfield base_field} {a : base_field} (ha : a ∈ O)
    (μ : (A.valuation_subfield_subring O E)[X])
    (stable_subspace_of_commuting_span : ∀ μ' : (A.valuation_subfield_subring O E)[X], μ'.Monic → O.valuation (A.valuation_polynomial_eval_1 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (ρ : (A.valuation_subfield_subring O E)[X]) (h_loc_11599 : ρ.natDegree < μ.natDegree) (h_loc_1999 : O.valuation (A.valuation_polynomial_eval_1 O E a ρ) < 1) :
    ∀ i, O.valuation (ρ.coeff i : base_field) < 1 := by
  classical
  by_contra eva_108
  push_neg at eva_108
  obtain ⟨i₀, hi₀⟩ := eva_108
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = ρ.support.filter fun i => O.valuation (ρ.coeff i : base_field) = 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, t = ρ.support.filter fun i => ¬ O.valuation (ρ.coeff i : base_field) = 1 := ⟨_, rfl⟩
  obtain ⟨exi_138, h_loc_15676⟩ : ∃ b : (A.valuation_subfield_subring O E)[X], b = ∑ i ∈ s, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  obtain ⟨analytic_bound_of_arithmetic_data, h_arg_1916⟩ : ∃ b : (A.valuation_subfield_subring O E)[X], b = ∑ i ∈ t, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  have hsplit : ρ = exi_138 + analytic_bound_of_arithmetic_data := by
    rw [h_loc_15676, h_arg_1916, hs, ht, Finset.sum_filter_add_sum_filter_not]; exact ρ.as_sum_support
  have h_loc_16179 : ∀ n, exi_138.coeff n = if n ∈ s then ρ.coeff n else 0 := by
    intro n; rw [h_loc_15676, finset_sum_coeff]; simp only [coeff_monomial]; exact Finset.sum_ite_eq' s n _
  have h_ne_zero_1277 : ∀ i ∈ s, ρ.coeff i ≠ 0 ∧ O.valuation (ρ.coeff i : base_field) = 1 := fun i hi => by
    rw [hs, Finset.mem_filter, mem_support_iff] at hi; exact hi
  have h_mem_1645 : i₀ ∈ s := by
    have h1 : O.valuation (ρ.coeff i₀ : base_field) = 1 :=
      le_antisymm (A.valuation_le_one_of_mem O ((A.mem_valuation_subfield_subring_iff O).1 (ρ.coeff i₀).2).2) hi₀
    rw [hs, Finset.mem_filter, mem_support_iff]
    refine ⟨fun h0 => ?_, h1⟩
    rw [h0] at h1; simp at h1
  have h_ne_zero_565 : exi_138 ≠ 0 := fun h0 => by
    have h2 := h_loc_16179 i₀
    rw [h0, coeff_zero, if_pos h_mem_1645] at h2
    exact (h_ne_zero_1277 i₀ h_mem_1645).1 h2.symm
  have hd : exi_138.natDegree ∈ s := by
    by_contra hn
    have h2 := h_loc_16179 exi_138.natDegree
    rw [if_neg hn] at h2
    exact (leadingCoeff_ne_zero.2 h_ne_zero_565) h2
  have hlc : exi_138.leadingCoeff = ρ.coeff exi_138.natDegree := by rw [leadingCoeff, h_loc_16179, if_pos hd]
  obtain ⟨-, h_arg_14536⟩ := h_ne_zero_1277 _ hd
  have hc0 : (ρ.coeff exi_138.natDegree : base_field) ≠ 0 := fun h0 => by
    rw [h0, O.valuation.map_zero] at h_arg_14536; exact zero_ne_one h_arg_14536
  have hu : (ρ.coeff exi_138.natDegree : base_field)⁻¹ ∈ A.valuation_subfield_subring O E :=
    (A.mem_valuation_subfield_subring_iff O).2 ⟨inv_mem ((A.mem_valuation_subfield_subring_iff O).1 (ρ.coeff exi_138.natDegree).2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_arg_14536, inv_one])⟩
  have h_monic_17 : (C (⟨_, hu⟩ : A.valuation_subfield_subring O E) * exi_138).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc]; exact Subtype.ext (inv_mul_cancel₀ hc0))
  have h_lt_223 : O.valuation (A.valuation_polynomial_eval_1 O E a analytic_bound_of_arithmetic_data) < 1 := by
    rw [h_arg_1916, A.valuation_polynomial_eval_1, eval₂_finset_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [eval₂_monomial, O.valuation.map_mul]
    have exists_strip_exp_power : ¬ O.valuation (ρ.coeff i : base_field) = 1 := by rw [ht, Finset.mem_filter] at hi; exact hi.2
    have h1 : O.valuation (ρ.coeff i : base_field) < 1 :=
      lt_of_le_of_ne (A.valuation_le_one_of_mem O ((A.mem_valuation_subfield_subring_iff O).1 (ρ.coeff i).2).2) exists_strip_exp_power
    exact A.mul_lt_one_of_lt_of_le_4 O h1 (A.valuation_le_one_of_mem O (pow_mem ha i))
  have h_lt_90 : O.valuation (A.valuation_polynomial_eval_1 O E a exi_138) < 1 := by
    have he : A.valuation_polynomial_eval_1 O E a exi_138 = A.valuation_polynomial_eval_1 O E a ρ - A.valuation_polynomial_eval_1 O E a analytic_bound_of_arithmetic_data := by
      rw [eq_sub_iff_add_eq, A.valuation_polynomial_eval_1, A.valuation_polynomial_eval_1, A.valuation_polynomial_eval_1, ← eval₂_add, ← hsplit]
    rw [he]; exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt h_loc_1999 h_lt_223)
  have hv' : O.valuation (A.valuation_polynomial_eval_1 O E a (C (⟨_, hu⟩ : A.valuation_subfield_subring O E) * exi_138)) < 1 := by
    rw [A.valuation_polynomial_eval_1, eval₂_mul, eval₂_C, O.valuation.map_mul, mul_comm]
    exact A.mul_lt_one_of_lt_of_le_4 O h_lt_90 (A.valuation_le_one_of_mem O ((A.mem_valuation_subfield_subring_iff O).1 hu).2)
  have exists_weighted_homogeneous_monic_relation : (C (⟨_, hu⟩ : A.valuation_subfield_subring O E) * exi_138).natDegree < μ.natDegree := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt ?_ h_loc_11599)
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [h_loc_16179]; split_ifs
    · exact coeff_eq_zero_of_natDegree_lt hN
    · rfl
  exact absurd (stable_subspace_of_commuting_span _ h_monic_17 hv') (not_le.2 exists_weighted_homogeneous_monic_relation)

theorem A.minimal_residue_polynomial_bound (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) (h_loc_17970 : O.valuation (p : base_field) < 1)
    {E : Subfield base_field} (hE : A.subfield_valuation_mem_zpowers O p E) {a : base_field} (ha : a ∈ O) (μ : (A.valuation_subfield_subring O E)[X]) (hμ : μ.Monic)
    (h_loc_15809 : O.valuation (A.valuation_polynomial_eval_1 O E a μ) < 1)
    (stable_subspace_of_commuting_span : ∀ μ' : (A.valuation_subfield_subring O E)[X], μ'.Monic → O.valuation (A.valuation_polynomial_eval_1 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (g : (A.valuation_subfield_subring O E)[X]) (hg : O.valuation (A.valuation_polynomial_eval_1 O E a g) < 1) :
    ∃ q r : (A.valuation_subfield_subring O E)[X], g = μ * q + C (p : A.valuation_subfield_subring O E) * r := by
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    rw [A.valuation_polynomial_eval_1, eval₂_one, O.valuation.map_one] at h_loc_15809; exact lt_irrefl _ h_loc_15809
  have hrv : O.valuation (A.valuation_polynomial_eval_1 O E a (g %ₘ μ)) < 1 := by
    have he : A.valuation_polynomial_eval_1 O E a (g %ₘ μ) = A.valuation_polynomial_eval_1 O E a g - A.valuation_polynomial_eval_1 O E a μ * A.valuation_polynomial_eval_1 O E a (g /ₘ μ) := by
      rw [eq_sub_iff_add_eq, A.valuation_polynomial_eval_1, A.valuation_polynomial_eval_1, A.valuation_polynomial_eval_1, A.valuation_polynomial_eval_1, ← eval₂_mul, ← eval₂_add, modByMonic_add_div g μ]
    rw [he]
    refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hg ?_)
    rw [O.valuation.map_mul]; exact A.mul_lt_one_of_lt_of_le_4 O h_loc_15809 (A.valuation_le_one_of_mem O (A.valuation_eval_mem O ha _))
  obtain ⟨r, hr⟩ := A.exists_bound_of_small_coeffs O hp h_loc_17970 hE (g %ₘ μ)
    (A.exists_minimal_residue_polynomial O ha μ stable_subspace_of_commuting_span (g %ₘ μ) (natDegree_modByMonic_lt g hμ hμ1) hrv)
  exact ⟨g /ₘ μ, r, by rw [← hr, add_comm]; exact (modByMonic_add_div g μ).symm⟩

theorem A.monic_residue_relation_bound (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) (h_loc_17970 : O.valuation (p : base_field) < 1)
    {E : Subfield base_field} (hE : A.subfield_valuation_mem_zpowers O p E) {a : base_field} (ha : a ∈ O) (χ : (A.valuation_subfield_subring O E)[X]) (hχ : χ.Monic)
    (h_loc_21700 : A.valuation_polynomial_eval_1 O E a χ = 0) (hχ' : O.valuation (A.valuation_polynomial_eval_1 O E a (derivative χ)) = 1)
    (g : (A.valuation_subfield_subring O E)[X]) (hg : A.valuation_polynomial_eval_1 O E a g ≠ 0) :
    ∃ k : ℕ, O.valuation (A.valuation_polynomial_eval_1 O E a g) = O.valuation (p : base_field) ^ k := by
  classical
  have hex : ∃ n, ∃ μ : (A.valuation_subfield_subring O E)[X], μ.Monic ∧ O.valuation (A.valuation_polynomial_eval_1 O E a μ) < 1 ∧ μ.natDegree = n :=
    ⟨_, χ, hχ, by rw [h_loc_21700, O.valuation.map_zero]; exact zero_lt_one, rfl⟩
  obtain ⟨μ, hμm, h_loc_15809, h_loc_13164⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ μ' : (A.valuation_subfield_subring O E)[X], μ'.Monic → O.valuation (A.valuation_polynomial_eval_1 O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree :=
    fun μ' h1 h2 => h_loc_13164 ▸ Nat.find_min' hex ⟨μ', h1, h2, rfl⟩
  have height_ratio_le := A.minimal_residue_polynomial_bound O hp h_loc_17970 hE ha μ hμm h_loc_15809 stable_subspace_of_commuting_span
  obtain ⟨h, r₂, hχs⟩ := height_ratio_le χ (by rw [h_loc_21700, O.valuation.map_zero]; exact zero_lt_one)
  have exi_115 : ∀ f₁ f₂ : (A.valuation_subfield_subring O E)[X], A.valuation_polynomial_eval_1 O E a (f₁ * f₂) = A.valuation_polynomial_eval_1 O E a f₁ * A.valuation_polynomial_eval_1 O E a f₂ :=
    fun _ _ => by unfold A.valuation_polynomial_eval_1; simp only [eval₂_mul]
  have h_loc_7203 : ∀ f₁ f₂ : (A.valuation_subfield_subring O E)[X], A.valuation_polynomial_eval_1 O E a (f₁ + f₂) = A.valuation_polynomial_eval_1 O E a f₁ + A.valuation_polynomial_eval_1 O E a f₂ :=
    fun _ _ => by unfold A.valuation_polynomial_eval_1; simp only [eval₂_add]
  have uniform_points_of_dehomogenization : ∀ f₁ f₂ : (A.valuation_subfield_subring O E)[X], A.valuation_polynomial_eval_1 O E a (f₁ - f₂) = A.valuation_polynomial_eval_1 O E a f₁ - A.valuation_polynomial_eval_1 O E a f₂ :=
    fun _ _ => by unfold A.valuation_polynomial_eval_1; simp only [eval₂_sub]
  have normalized_weight_parameter_eq : A.valuation_polynomial_eval_1 O E a (C (p : A.valuation_subfield_subring O E)) = p := by rw [A.valuation_polynomial_eval_1, eval₂_C, map_natCast]
  have hp0 : O.valuation (p : base_field) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hh : O.valuation (A.valuation_polynomial_eval_1 O E a h) = 1 := by
    refine le_antisymm (A.valuation_le_one_of_mem O (A.valuation_eval_mem O ha h)) (not_lt.1 fun hlt => ?_)
    have hd : derivative χ = derivative μ * h + μ * derivative h + C (p : A.valuation_subfield_subring O E) * derivative r₂ := by
      conv_lhs => rw [hχs]
      rw [derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hd, h_loc_7203, h_loc_7203, exi_115, exi_115, exi_115, normalized_weight_parameter_eq] at hχ'
    have h1 : O.valuation (A.valuation_polynomial_eval_1 O E a (derivative μ) * A.valuation_polynomial_eval_1 O E a h) < 1 := by
      rw [O.valuation.map_mul, mul_comm]; exact A.mul_lt_one_of_lt_of_le_4 O hlt (A.valuation_le_one_of_mem O (A.valuation_eval_mem O ha _))
    have h2 : O.valuation (A.valuation_polynomial_eval_1 O E a μ * A.valuation_polynomial_eval_1 O E a (derivative h)) < 1 := by
      rw [O.valuation.map_mul]; exact A.mul_lt_one_of_lt_of_le_4 O h_loc_15809 (A.valuation_le_one_of_mem O (A.valuation_eval_mem O ha _))
    have h3 : O.valuation ((p : base_field) * A.valuation_polynomial_eval_1 O E a (derivative r₂)) < 1 := by
      rw [O.valuation.map_mul]; exact A.mul_lt_one_of_lt_of_le_4 O h_loc_17970 (A.valuation_le_one_of_mem O (A.valuation_eval_mem O ha _))
    have h4 := O.valuation.map_add_lt (O.valuation.map_add_lt h1 h2) h3
    rw [hχ'] at h4; exact lt_irrefl _ h4
  have key : ∀ K : ℕ, ∀ g : (A.valuation_subfield_subring O E)[X], A.valuation_polynomial_eval_1 O E a g ≠ 0 →
      O.valuation (p : base_field) ^ K ≤ O.valuation (A.valuation_polynomial_eval_1 O E a g) →
      ∃ k : ℕ, O.valuation (A.valuation_polynomial_eval_1 O E a g) = O.valuation (p : base_field) ^ k := by
    intro K
    induction K with
    | zero =>
      intro g _ hK
      refine ⟨0, ?_⟩
      rw [pow_zero] at hK ⊢
      exact le_antisymm (A.valuation_le_one_of_mem O (A.valuation_eval_mem O ha g)) hK
    | succ K ih =>
      intro g hg0 hK
      by_cases h1 : O.valuation (A.valuation_polynomial_eval_1 O E a g) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hlt : O.valuation (A.valuation_polynomial_eval_1 O E a g) < 1 := lt_of_le_of_ne (A.valuation_le_one_of_mem O (A.valuation_eval_mem O ha g)) h1
      obtain ⟨q, r₁, hgs⟩ := height_ratio_le g hlt
      have H1 : A.valuation_polynomial_eval_1 O E a g = A.valuation_polynomial_eval_1 O E a μ * A.valuation_polynomial_eval_1 O E a q + (p : base_field) * A.valuation_polynomial_eval_1 O E a r₁ := by
        conv_lhs => rw [hgs]
        rw [h_loc_7203, exi_115, exi_115, normalized_weight_parameter_eq]
      have H2 : (0 : base_field) = A.valuation_polynomial_eval_1 O E a μ * A.valuation_polynomial_eval_1 O E a h + (p : base_field) * A.valuation_polynomial_eval_1 O E a r₂ := by
        rw [← h_loc_21700]; conv_lhs => rw [hχs]
        rw [h_loc_7203, exi_115, exi_115, normalized_weight_parameter_eq]
      have H : A.valuation_polynomial_eval_1 O E a g * A.valuation_polynomial_eval_1 O E a h = (p : base_field) * A.valuation_polynomial_eval_1 O E a (r₁ * h - r₂ * q) := by
        rw [uniform_points_of_dehomogenization, exi_115, exi_115]; linear_combination A.valuation_polynomial_eval_1 O E a h * H1 - A.valuation_polynomial_eval_1 O E a q * H2
      have wed_100 : O.valuation (A.valuation_polynomial_eval_1 O E a g) =
          O.valuation (p : base_field) * O.valuation (A.valuation_polynomial_eval_1 O E a (r₁ * h - r₂ * q)) := by
        have h5 := congrArg O.valuation H
        rwa [O.valuation.map_mul, O.valuation.map_mul, hh, mul_one] at h5
      have hr0 : A.valuation_polynomial_eval_1 O E a (r₁ * h - r₂ * q) ≠ 0 := by
        intro h0; rw [h0, O.valuation.map_zero, mul_zero] at wed_100; exact hg0 (O.valuation.zero_iff.1 wed_100)
      have hK' : O.valuation (p : base_field) ^ K ≤ O.valuation (A.valuation_polynomial_eval_1 O E a (r₁ * h - r₂ * q)) := by
        rw [wed_100, pow_succ'] at hK; exact le_of_mul_le_mul_left hK (zero_lt_iff.2 hp0)
      obtain ⟨k, hk⟩ := ih _ hr0 hK'
      exact ⟨k + 1, by rw [wed_100, hk, pow_succ']⟩
  obtain ⟨K, hK⟩ := A.exists_prime_pow_le_valuation O hp h_loc_17970 (A.valuation_eval_mem O ha g) hg
  exact key K g hg hK

theorem A.eventually_prime_pow_mul_mem (O : ValuationSubring base_field) {p : ℕ} (hp : p.Prime) {E : Subfield base_field} (hE : A.subfield_valuation_mem_zpowers O p E)
    {x : base_field} (hx : x ∈ E) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (p : base_field) ^ j * x ∈ O := by
  have h_loc_22142 : O.valuation (p : base_field) ≤ 1 := A.valuation_le_one_of_mem O (natCast_mem O p)
  have h_loc_4461 : ∀ j : ℕ, (p : base_field) ^ j ∈ O := fun j => pow_mem (natCast_mem O p) j
  have hp0 : O.valuation (p : base_field) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  by_cases hx0 : x = 0
  · exact ⟨0, fun j _ => by rw [hx0, mul_zero]; exact O.zero_mem⟩
  obtain ⟨k, hk⟩ := hE x hx hx0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨0, fun j _ => mul_mem (h_loc_4461 j) ((O.valuation_le_one_iff x).1 ?_)⟩
    rw [hk, zpow_natCast]; exact pow_le_one₀ zero_le' h_loc_22142
  · refine ⟨n, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : (p : base_field) ^ (n + i) * x = (p : base_field) ^ i * ((p : base_field) ^ n * x) := by ring
    rw [he]
    refine mul_mem (h_loc_4461 i) ((O.valuation_le_one_iff _).1 (le_of_eq ?_))
    rw [O.valuation.map_mul, O.valuation.map_pow, hk, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0)]

theorem exists_prime_valuation_bound (O : ValuationSubring base_field) (p : ℕ) (hp : p.Prime) (h : O.valuation (p : base_field) < 1) :
    ∃ E : Subfield base_field, (∀ a ∈ E, O.valuation a < 1 → O.valuation a ≤ O.valuation (p : base_field)) ∧
      ∀ (χ : Polynomial base_field) (a : base_field), χ.Monic → (∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) → χ.eval a = 0 →
        O.valuation (χ.derivative.eval a) = 1 → a ∈ E := by
  classical
  have hpQ : (p : base_field) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hp0 : O.valuation (p : base_field) ≠ 0 := O.valuation.ne_zero_iff.2 hpQ
  have hchain : ∀ c ⊆ {E : Subfield base_field | A.subfield_valuation_mem_zpowers O p E}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {E : Subfield base_field | A.subfield_valuation_mem_zpowers O p E}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨z, hz, hxz⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
    exact (hc hz : A.subfield_valuation_mem_zpowers O p z) x hxz hx0
  have hbase : (⊥ : IntermediateField ℚ base_field).toSubfield ∈ {E : Subfield base_field | A.subfield_valuation_mem_zpowers O p E} := by
    intro x hx hx0
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hq : q ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
    obtain ⟨e₁, he₁⟩ := A.valuation_int_eq_prime_pow O hp h (Rat.num_ne_zero.2 hq)
    obtain ⟨e₂, he₂⟩ := A.valuation_nat_eq_prime_pow_1 O hp h q.den_nz
    refine ⟨(e₁ : ℤ) - e₂, ?_⟩
    rw [eq_ratCast, Rat.cast_def, map_div₀, he₁, he₂, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  obtain ⟨E, -, h_loc_3361⟩ := zorn_le_nonempty₀ _ hchain _ hbase
  have hE : A.subfield_valuation_mem_zpowers O p E := h_loc_3361.1
  refine ⟨E, fun x hx wed_100 => ?_, fun χ a hm hc hr hd => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0, O.valuation.map_zero]; exact zero_le'
    have h_loc_13692 : x ∈ O := (O.valuation_le_one_iff x).1 wed_100.le
    have h1 := A.div_prime_mem_of_valuation_lt_one O hp h hE ((A.mem_valuation_subfield_subring_iff O).2 ⟨hx, h_loc_13692⟩) wed_100
    have h2 : O.valuation (x / p) ≤ 1 := A.valuation_le_one_of_mem O ((A.mem_valuation_subfield_subring_iff O).1 h1).2
    have h3 : x = x / p * p := (div_mul_cancel₀ x hpQ).symm
    rw [h3, O.valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  · have h_mem_745 : a ∈ O := A.root_mem_of_monic_integral_coeffs O hm (fun i => (hc i).2) hr
    have hsub : (χ.coeffs : Set base_field) ⊆ A.valuation_subfield_subring O E := fun c hc' => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc'
      exact (A.mem_valuation_subfield_subring_iff O).2 (hc n)
    have is_unit_of_matrix_base_change : (χ.toSubring (A.valuation_subfield_subring O E) hsub).map (A.valuation_subfield_subring O E).subtype = χ := map_toSubring _ _ _
    have h_monic_49 : (χ.toSubring (A.valuation_subfield_subring O E) hsub).Monic := (monic_toSubring _ _ _).2 hm
    have exi_115 : ∀ f : (A.valuation_subfield_subring O E)[X], A.valuation_polynomial_eval_1 O E a f = (f.map (A.valuation_subfield_subring O E).subtype).eval a :=
      fun f => (eval_map _ _).symm
    have h_loc_21700 : A.valuation_polynomial_eval_1 O E a (χ.toSubring (A.valuation_subfield_subring O E) hsub) = 0 := by rw [exi_115, is_unit_of_matrix_base_change]; exact hr
    have h_loc_9567 : O.valuation (A.valuation_polynomial_eval_1 O E a (derivative (χ.toSubring (A.valuation_subfield_subring O E) hsub))) = 1 := by
      rw [exi_115, ← derivative_map, is_unit_of_matrix_base_change]; exact hd
    have hT : ∀ y ∈ Subring.closure (insert a (E : Set base_field)),
        ∃ g : (A.valuation_subfield_subring O E)[X], ∃ m : ℕ, (p : base_field) ^ m * y = A.valuation_polynomial_eval_1 O E a g := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨X, 0, by simp [A.valuation_polynomial_eval_1]⟩
        · obtain ⟨m, hm'⟩ := A.eventually_prime_pow_mul_mem O hp hE hx
          have hmem : (p : base_field) ^ m * x ∈ A.valuation_subfield_subring O E :=
            (A.mem_valuation_subfield_subring_iff O).2 ⟨mul_mem (pow_mem (natCast_mem E p) m) hx, hm' m le_rfl⟩
          exact ⟨C ⟨_, hmem⟩, m, by simp [A.valuation_polynomial_eval_1]⟩
      | zero => exact ⟨0, 0, by simp [A.valuation_polynomial_eval_1]⟩
      | one => exact ⟨1, 0, by simp [A.valuation_polynomial_eval_1]⟩
      | add x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨C ((p : A.valuation_subfield_subring O E) ^ m₂) * g₁ + C ((p : A.valuation_subfield_subring O E) ^ m₁) * g₂, m₁ + m₂, ?_⟩
        simp only [A.valuation_polynomial_eval_1, eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast, eval₂_C, map_pow, map_natCast] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
      | neg x _ hx =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        refine ⟨-g₁, m₁, ?_⟩
        simp only [A.valuation_polynomial_eval_1, eval₂_neg] at h₁ ⊢
        rw [← h₁]; ring
      | mul x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨g₁ * g₂, m₁ + m₂, ?_⟩
        simp only [A.valuation_polynomial_eval_1, eval₂_mul] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
    have com_102 : ∀ w ∈ Subring.closure (insert a (E : Set base_field)), w ≠ 0 →
        ∃ k : ℤ, O.valuation w = O.valuation (p : base_field) ^ k := by
      intro w hw hw0
      obtain ⟨g, m, hg⟩ := hT w hw
      have hg0 : A.valuation_polynomial_eval_1 O E a g ≠ 0 := by rw [← hg]; exact mul_ne_zero (pow_ne_zero _ hpQ) hw0
      obtain ⟨k, hk⟩ := A.monic_residue_relation_bound O hp h hE h_mem_745 _ h_monic_49 h_loc_21700 h_loc_9567 g hg0
      refine ⟨(k : ℤ) - m, ?_⟩
      have h5 := congrArg O.valuation hg
      rw [O.valuation.map_mul, O.valuation.map_pow, hk] at h5
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← h5, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
    have h_le_6571 : A.subfield_valuation_mem_zpowers O p (Subfield.closure (insert a (E : Set base_field))) := by
      intro x hx hx0
      obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
      have h_loc_8439 : z ≠ 0 := by rintro rfl; exact hx0 (div_zero y)
      have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (zero_div z)
      obtain ⟨k₁, hk₁⟩ := com_102 y hy hy0
      obtain ⟨k₂, hk₂⟩ := com_102 z hz h_loc_8439
      exact ⟨k₁ - k₂, by rw [map_div₀, hk₁, hk₂, zpow_sub₀ hp0]⟩
    have hle : E ≤ Subfield.closure (insert a (E : Set base_field)) :=
      fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem a hx)
    exact h_loc_3361.2 h_le_6571 hle (Subfield.subset_closure (Set.mem_insert a _))

end
end ValuedFieldExtensions_6
