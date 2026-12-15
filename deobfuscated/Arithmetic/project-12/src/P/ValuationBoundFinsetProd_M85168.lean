module

public import P.FgAdjoinAndIsTranscendenceBasis_M11159
public import P.HeightLeOfAevalEqZero_M85497
public import P.PrimrecQuotientBound_M51808
public import P.FgAdjoinAndIsTranscendenceBasis_M49596
public import P.FiniteValuationLtOne_M38485
import P.NumberFieldStructureAssertion_M73820
import P.DedekindIntegralityConditionHolds_M77053
import P.LogRadicalNegOneLe_M80872

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def scaled_successor_height_bound (e H : ℕ) : ℕ := e * (transcendence_basis_height_bound e H + 1)

def valuation_height_bound (e H : ℕ) : ℕ := 2 * (((transcendence_basis_height_bound e H + 1) * (2 * H) ^ transcendence_basis_height_bound e H) ^ e) ^ 2

def valuation_product_degree_bound (e H n : ℕ) : ℕ := (n + 1) * (scaled_successor_height_bound e H + 1)

def integral_height_bound_1 (e H _n : ℕ) : ℕ :=
  (e + 2) * adic_height_bound (scaled_successor_height_bound e H) (valuation_height_bound e H) + valuation_height_bound e H * (H * field_height_bound_1 e H) ^ e + 1

private theorem primrec_nat_pow_1 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_dedekind_function : Primrec₂ scaled_successor_height_bound :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (primrec_interpolation_bound.comp Primrec.fst Primrec.snd)) :)

private theorem primrec_number_field_bound_3 : Primrec₂ valuation_height_bound := by
  have hS : Primrec fun p : ℕ × ℕ => transcendence_basis_height_bound p.1 p.2 := primrec_interpolation_bound.comp Primrec.fst Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => (transcendence_basis_height_bound p.1 p.2 + 1) * (2 * p.2) ^ transcendence_basis_height_bound p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.succ.comp hS)
      (primrec_nat_pow_1.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hS)
  exact Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_nat_pow_1.comp (primrec_nat_pow_1.comp hb Primrec.fst) (Primrec.const 2))

theorem primrec_auxiliary_height_bound : Primrec (fun t : ℕ × ℕ × ℕ => valuation_product_degree_bound t.1 t.2.1 t.2.2) := by
  have hD : Primrec fun t : ℕ × ℕ × ℕ => scaled_successor_height_bound t.1 t.2.1 :=
    primrec_dedekind_function.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.succ.comp hD)

theorem primrec_integral_height_bound : Primrec (fun t : ℕ × ℕ × ℕ => integral_height_bound_1 t.1 t.2.1 t.2.2) := by
  have hH : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hK : Primrec fun t : ℕ × ℕ × ℕ => valuation_height_bound t.1 t.2.1 := primrec_number_field_bound_3.comp Primrec.fst hH
  have hC : Primrec fun t : ℕ × ℕ × ℕ => adic_height_bound (scaled_successor_height_bound t.1 t.2.1) (valuation_height_bound t.1 t.2.1) :=
    primrec_adic_height_bound.comp (primrec_dedekind_function.comp Primrec.fst hH) hK
  have hQ : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 * field_height_bound_1 t.1 t.2.1 :=
    Primrec.nat_mul.comp hH (primrec_quotient_bound.comp Primrec.fst hH)
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) hC)
    (Primrec.nat_mul.comp hK (primrec_nat_pow_1.comp hQ Primrec.fst)))

private theorem pair_height_nonneg {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ projective_height_1 f x := by
  unfold projective_height_1
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem rational_polynomial_bounds_one : rational_polynomial_bounds (1 : ℚ[X]) 0 1 := by
  refine ⟨1, one_pos, le_rfl, by simp, fun i => ⟨if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · split_ifs <;> simp
  · split_ifs with h <;> simp [h, Polynomial.coeff_one]

private theorem rational_polynomial_bounds.mul' {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : rational_polynomial_bounds P e H) (hQ : rational_polynomial_bounds Q e' H') :
    rational_polynomial_bounds (P * Q) (e + e') ((e + 1) * H * H') := by
  obtain ⟨m, hm, h_loc_17746, hz⟩ := hP
  obtain ⟨m', hm', h_arg_6931, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', ?_, ?_⟩
  · calc m * m' ≤ H * H' := Nat.mul_le_mul h_loc_17746 h_arg_6931
      _ ≤ (e + 1) * H * H' := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  · convert hz.mul hz' using 1
    rw [Nat.cast_mul, map_mul]
    ring

private theorem rational_polynomial_bounds.pow' {P : ℚ[X]} {e H : ℕ} (hP : rational_polynomial_bounds P e H) (k : ℕ) :
    rational_polynomial_bounds (P ^ k) (e * k) (((e + 1) * H) ^ k) := by
  obtain ⟨m, hm, h_loc_17746, hz⟩ := hP
  refine ⟨m ^ k, pow_pos hm k,
    Nat.pow_le_pow_left (h_loc_17746.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))) k, ?_⟩
  convert hz.pow k using 1
  rw [Nat.cast_pow, map_pow, mul_pow]

private theorem rational_polynomial_bounds.sub' {P Q : ℚ[X]} {e H H' : ℕ} (hP : rational_polynomial_bounds P e H) (hQ : rational_polynomial_bounds Q e H') :
    rational_polynomial_bounds (P - Q) e (2 * H * H') := by
  obtain ⟨m, hm, h_loc_17746, hz⟩ := hP
  obtain ⟨m', hm', h_arg_6931, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', by nlinarith, ?_⟩
  have h := (hz.bound_const_mul (m' : ℤ)).fg_adjoin_and_is_transcendence_basis (hz'.bound_const_mul (m : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  convert h.mono (e' := e) (H' := 2 * H * H') le_rfl (by nlinarith) using 1
  simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
  ring

private theorem rational_polynomial_bounds.valuation_bound_finset_prod {s : Finset ℚ} {P : ℚ → ℚ[X]} {D K : ℕ} (h : ∀ i ∈ s, rational_polynomial_bounds (P i) D K) :
    rational_polynomial_bounds (∏ i ∈ s, P i) (s.card * D) (((D + 1) * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using rational_polynomial_bounds_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self j s)).mul' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (le_of_eq (by ring)) (le_of_eq (by ring))

private theorem height_bound_of_linear_inequality_1 {r e m ε δ h c₀ c₁ K T B : ℝ} (he : e + m = r + 1) (hδ : δ * (r + 1) = ε)
    (prime_bound_le : 0 < δ) (hε : 0 < ε) (hh : 0 ≤ h) (hc₀ : 0 ≤ c₀)
    (h_loc_3471 : r * h - c₀ ≤ (1 + δ) * (T + e * h + c₁ + K + B)) :
    (m - 1 - ε) * h ≤ T + B + c₀ + c₁ + K := by
  have local_valuation_transfer_of_variable_family : (1 + δ) * ((m - 1 - ε) * h) + (δ + δ * ε) * h = r * h - (1 + δ) * (e * h) := by
    have lie_bracket_eq_zero_of_ne : e = r + 1 - m := by linarith
    subst lie_bracket_eq_zero_of_ne
    rw [← hδ]
    ring
  have hpos : 0 ≤ (δ + δ * ε) * h := by positivity
  have key : (1 + δ) * ((m - 1 - ε) * h) ≤ (1 + δ) * (T + B + c₀ + c₁ + K) := by
    nlinarith [mul_nonneg prime_bound_le.le hc₀]
  exact le_of_mul_le_mul_left key (by linarith)

theorem estimate_of_bounded_linear_factors {c : ℚ} {l : Finset ℚ} {e H : ℕ} (hc : c ≠ 0) (hle : l.card ≤ e)
    (hs : ∀ i ∈ l, rational_polynomial_bounds (X - Polynomial.C i) 1 H)
    (hcs : rational_polynomial_bounds (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) e H) (n : ℕ)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : number_field_height_condition_11 F (1 / ((valuation_product_degree_bound e H n : ℝ) + 1)) B) :
    rat_polynomial_number_field_condition F (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) (1 / ((n : ℝ) + 1)) (B + integral_height_bound_1 e H n) := by
  set f := Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) with h_arg_849
  have exists_weighted_homogeneous_monic_relation : f.natDegree = l.card := by
    rw [h_arg_849, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_arg_9815
  have hε : 0 < ε := by positivity
  have prime_bound_le : (0 : ℝ) ≤ 1 / ((valuation_product_degree_bound e H n : ℝ) + 1) := by positivity
  have h_loc_5194 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Dg := scaled_successor_height_bound e H with h_loc_2606
  set S := transcendence_basis_height_bound e H with hS
  set exists_subgroup_matrix_decomposition := ((S + 1) * (2 * H) ^ S) ^ e with hKA
  set ValuationPullbackBounds := adic_height_bound Dg (valuation_height_bound e H) with h_loc_1261
  set Q := field_height_bound_1 e H with hQ
  have hK2 : valuation_height_bound e H = 2 * exists_subgroup_matrix_decomposition * exists_subgroup_matrix_decomposition := by rw [hKA, hS]; unfold valuation_height_bound; ring
  have hsC : (integral_height_bound_1 e H n : ℝ) = ((e : ℝ) + 2) * ValuationPullbackBounds + (valuation_height_bound e H : ℝ) * ((H : ℝ) * Q) ^ e + 1 := by
    unfold integral_height_bound_1
    push_cast
    ring
  have h_le_7629 : (0 : ℝ) ≤ ValuationPullbackBounds := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l.card 2 with hn2 | hn2
  · intro x _
    have hB' := number_field_bound_criterion F _ B prime_bound_le hB
    have hm : (l.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn2
    have h1 : ((l.card : ℝ) - 1 - ε) * ht x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (ht_nonneg_of_number_field x)
    have h2 : (0 : ℝ) ≤ ((e : ℝ) + 2) * ValuationPullbackBounds + (valuation_height_bound e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
    rw [exists_weighted_homogeneous_monic_relation, hsC]
    linarith [pair_height_nonneg f x]
  · have hle_101 : 1 ≤ H := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
      obtain ⟨m, hm, h_loc_17746, -⟩ := hs i hi
      omega
    have he1 : 1 ≤ e := by omega
    have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at exists_weighted_homogeneous_monic_relation; omega
    obtain ⟨a, d, hdisj, h_loc_23105, eva_108, h_le_6634, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := exists_disjoint_equal_degree_products hn2 hle hs
    have h_le_5035 : 1 ≤ exists_subgroup_matrix_decomposition := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hfac : ∀ k : ℚ → ℕ, (∀ i ∈ l, k i ≤ S) →
        rational_polynomial_bounds (∏ i ∈ l, (X - Polynomial.C i) ^ k i) Dg exists_subgroup_matrix_decomposition := by
      intro k hk
      have height_bound_prod := rational_polynomial_bounds.valuation_bound_finset_prod (s := l) (D := S) (K := (2 * H) ^ S) fun i hi =>
        ((hs i hi).pow' (k i)).mono (by rw [one_mul]; exact hk i hi)
          (by rw [show (1 + 1) * H = 2 * H by ring]; exact Nat.pow_le_pow_right (by omega) (hk i hi))
      refine height_bound_prod.mono ?_ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle)
      calc l.card * S ≤ e * S := Nat.mul_le_mul_right _ hle
        _ ≤ Dg := by rw [h_loc_2606]; unfold scaled_successor_height_bound; rw [← hS]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    set A := ∏ i ∈ l, (X - Polynomial.C i) ^ a i with hA
    set D := ∏ i ∈ l, (X - Polynomial.C i) ^ d i with hD
    set E := A - D with hE
    have h_ne_zero_861 := hfac a fun i hi => by have := parabolic_lie_automorphism_exp_of_nilpotent_ad i hi; omega
    have hD0 := hfac d fun i hi => by have := parabolic_lie_automorphism_exp_of_nilpotent_ad i hi; omega
    have h_mem_2178 : rational_polynomial_bounds E Dg (valuation_height_bound e H) := by rw [hK2]; exact h_ne_zero_861.sub' hD0
    have h_le_1590 : exists_subgroup_matrix_decomposition ≤ valuation_height_bound e H := by rw [hK2]; nlinarith
    have hAs := h_ne_zero_861.mono le_rfl h_le_1590
    have hDs := hD0.mono le_rfl h_le_1590
    have h_ne_79 : rational_polynomial_bounds (1 : ℚ[X]) Dg (valuation_height_bound e H) := rational_polynomial_bounds_one.mono (Nat.zero_le _) (by omega)
    have h_loc_14013 : A.natDegree ≤ Dg := by
      obtain ⟨m, hm, -, hz⟩ := h_ne_zero_861
      have := hz.1
      rwa [natDegree_C_mul (Nat.cast_ne_zero.mpr hm.ne')] at this
    have hcop : IsCoprime A D := by
      refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rcases hdisj i hi with h0 | h0
        · rw [h0, pow_zero]
          exact isCoprime_one_left
        · rw [h0, pow_zero]
          exact isCoprime_one_right
      · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    have h_ne_zero_894 : E ≠ 0 := sub_ne_zero.mpr eva_108
    obtain ⟨NE, h_arg_6160, h_arg_1792, h_loc_24907⟩ := h_mem_2178.exists_bounded_denominator_valuation_aeval_le_one
    let g : ℚ → ℚ[X] := fun i => Polynomial.C c * ∏ j ∈ l.erase i, (X - Polynomial.C j)
    have hfg : ∀ i ∈ l, f = (X - Polynomial.C i) * g i := by
      intro i hi
      have := Finset.mul_prod_erase l (fun j => X - Polynomial.C j) hi
      rw [h_arg_849, ← this]
      ring
    have hgs : ∀ i ∈ l, rational_polynomial_bounds (g i) e Q := fun i hi =>
      quotient_bounds_of_mul_eq eq_zero_of_rat_mul_integral ((hs i hi).mono he1 le_rfl) hcs (hfg i hi).symm
    choose! h_arg_234 h_arg_3556 h_arg_8638 hNX using fun i (hi : i ∈ l) => (hs i hi).exists_bounded_denominator_valuation_aeval_le_one
    choose! valuation_scale_dominates h_arg_8379 h_arg_12351 h_loc_19305 using fun i (hi : i ∈ l) => (hgs i hi).exists_bounded_denominator_valuation_aeval_le_one
    set n₀ : ℕ := NE * ∏ i ∈ l, (h_arg_234 i * valuation_scale_dominates i) with h_arg_2029
    have hn₀ : n₀ ≠ 0 := mul_ne_zero h_arg_6160.ne'
      (Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (h_arg_3556 i hi).ne' (h_arg_8379 i hi).ne')
    have h_le_6349 : n₀ ≤ valuation_height_bound e H * (H * Q) ^ e := by
      have h_loc_2650 : 1 ≤ H * Q := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
        exact (Nat.mul_le_mul (h_arg_3556 i hi) (h_arg_8379 i hi)).trans (Nat.mul_le_mul (h_arg_8638 i hi) (h_arg_12351 i hi))
      refine Nat.mul_le_mul h_arg_1792 ((Finset.prod_le_pow_card _ _ _ fun i hi =>
        Nat.mul_le_mul (h_arg_8638 i hi) (h_arg_12351 i hi)).trans (Nat.pow_le_pow_right h_loc_2650 hle))
    have par_101 : (2 : ℝ) ≤ l.card := by exact_mod_cast hn2
    have hle' : (l.card : ℝ) ≤ e := by exact_mod_cast hle
    have heR : (E.natDegree : ℝ) + l.card = A.natDegree + 1 := by exact_mod_cast h_le_6634
    have hR1 : (0 : ℝ) < A.natDegree + 1 := by positivity
    have h_loc_8678 : number_field_height_condition_11 F (ε / (A.natDegree + 1)) B := by
      refine field_bound_mono_1 prime_bound_le ?_ hB
      rw [h_arg_9815, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hR : (A.natDegree : ℝ) ≤ Dg := by exact_mod_cast h_loc_14013
      have h_loc_15195 : (valuation_product_degree_bound e H n : ℝ) = ((n : ℝ) + 1) * ((Dg : ℝ) + 1) := by
        unfold valuation_product_degree_bound
        push_cast
        ring
      rw [h_loc_15195]
      nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have h_le_4945 : Real.log n₀ ≤ valuation_height_bound e H * (H * Q) ^ e := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n₀)
      have h2 : (n₀ : ℝ) ≤ ((valuation_height_bound e H * (H * Q) ^ e : ℕ) : ℝ) := by exact_mod_cast h_le_6349
      push_cast at h2
      linarith
    have hCe : ((l.card : ℝ) - 1) * ValuationPullbackBounds ≤ e * ValuationPullbackBounds := mul_le_mul_of_nonneg_right (by linarith) h_le_7629
    have h_loc_23106 : (e : ℝ) * ValuationPullbackBounds + 2 * ValuationPullbackBounds = ((e : ℝ) + 2) * ValuationPullbackBounds := by ring
    intro x hfx
    rw [exists_weighted_homogeneous_monic_relation, hsC]
    have hh := ht_nonneg_of_number_field x
    have hT := pair_height_nonneg f x
    have h_loc_7603 : 0 ≤ ε * ht x := mul_nonneg hε.le hh
    by_cases h_loc_4299 : aeval x E = 0
    ·
      have hxH := height_le_of_aeval_eq_zero h_ne_zero_894 h_mem_2178 F x h_loc_4299
      have hB' := number_field_bound_criterion F _ B (div_nonneg hε.le hR1.le) h_loc_8678
      have h1 : ((l.card : ℝ) - 1) * ht x ≤ ((l.card : ℝ) - 1) * ValuationPullbackBounds :=
        mul_le_mul_of_nonneg_left hxH (by linarith)
      have h3 : (0 : ℝ) ≤ (valuation_height_bound e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
      have h_le_873 : ((l.card : ℝ) - 1 - ε) * ht x = ((l.card : ℝ) - 1) * ht x - ε * ht x := by ring
      rw [h_le_873]
      linarith
    ·
      have coefficient_linear_map_3 : ∀ i ∈ l, aeval x f = aeval x (X - Polynomial.C i) * aeval x (g i) := by
        intro i hi
        rw [← map_mul, ← hfg i hi]
      have h_loc_4350 : ∀ i ∈ l, aeval x (X - Polynomial.C i) ≠ 0 := fun i hi =>
        left_ne_zero_of_mul (coefficient_linear_map_3 i hi ▸ hfx)
      have hAx : aeval x A ≠ 0 := by
        rw [hA, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_loc_4350 i hi)
      have hne_103 : aeval x D ≠ 0 := by
        rw [hD, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_loc_4350 i hi)
      set y := aeval x A / aeval x D with hy
      have hy0 : y ≠ 0 := div_ne_zero hAx hne_103
      have hy1 : y ≠ 1 := by
        intro h
        apply h_loc_4299
        rw [hE, map_sub, sub_eq_zero]
        exact (div_eq_one_iff_eq hne_103).mp h
      have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
          (v.valuation F y ≠ 1 ∨ v.valuation F (y - 1) ≠ 1) →
            (1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) ∨
              (v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal) := by
        intro v wed_100
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨⟨hx1, hf1⟩, number_field_polynomial_4, hn1⟩ := hcon
        have hdvd : ∀ k : ℕ, k ∣ n₀ → (k : 𝓞 F) ∉ v.asIdeal := by
          rintro k ⟨m, hm⟩ hk
          apply hn1
          rw [hm, Nat.cast_mul]
          exact Ideal.mul_mem_right _ _ hk
        have bounded_field_representation_one : ∀ i ∈ l, v.valuation F (aeval x (X - Polynomial.C i)) = 1 := by
          intro i hi
          have hdi : h_arg_234 i * valuation_scale_dominates i ∣ n₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
          have hle := hNX i hi F x v (hdvd _ (dvd_of_mul_right_dvd hdi)) hx1
          have h_le_472 := h_loc_19305 i hi F x v (hdvd _ (dvd_of_mul_left_dvd hdi)) hx1
          refine le_antisymm hle (hf1.trans ?_)
          rw [coefficient_linear_map_3 i hi, map_mul]
          exact mul_le_of_le_one_right' h_le_472
        have h_lt_65 : v.valuation F (aeval x A) = 1 := by
          rw [hA, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, bounded_field_representation_one i hi, one_pow]
        have h_loc_22464 : v.valuation F (aeval x D) = 1 := by
          rw [hD, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, bounded_field_representation_one i hi, one_pow]
        have h_le_3177 : v.valuation F (aeval x E) = 1 :=
          le_antisymm (h_loc_24907 F x v (hdvd _ (dvd_mul_right _ _)) hx1) number_field_polynomial_4
        have hvy : v.valuation F y = 1 := by rw [hy, map_div₀, h_lt_65, h_loc_22464, div_one]
        have h_lt_671 : v.valuation F (y - 1) = 1 := by
          rw [hy, div_sub_one hne_103, ← map_sub, ← hE, map_div₀, h_le_3177, h_loc_22464, div_one]
        rcases wed_100 with wed_100 | wed_100
        · exact wed_100 hvy
        · exact wed_100 h_lt_671
      have h_loc_4573 : {v : HeightOneSpectrum (𝓞 F) |
          1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1}.Finite :=
        (fin_109 x).union (fin_111 hfx)
      have h_loc_16987 : {v : HeightOneSpectrum (𝓞 F) |
          v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal}.Finite :=
        (fin_111 h_loc_4299).union (finite_places_containing_nat hn₀)
      have rational_function_derivation_identity := finsum_log_norm_le h_loc_4573 h_loc_16987 hsub
      have rat_func_derivation_identity := finsum_log_norm_le (fin_111 h_loc_4299)
        (finite_places_containing_nat hn₀) (fun v h => h)
      have h_mem_1963 := dedekind_integrality_condition_holds_1 F n₀ hn₀
      have h_loc_6105 : logarithmicRadical_1 y ≤ projective_height_1 f x + tuple_height_weight (aeval x E) + Real.log n₀ := by
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        have := div_le_div_of_nonneg_right (rational_function_derivation_identity.trans (add_le_add le_rfl rat_func_derivation_identity)) hd
        unfold logarithmicRadical_1 projective_height_1 tuple_height_weight
        simp only [add_div] at this
        linarith
      have h_loc_23508 := number_field_structure_assertion F (aeval x E) h_loc_4299
      have h_loc_13119 := height_rational_map_error_le isCoprime_one_right h_mem_2178 h_ne_79 F x
      rw [map_one, div_one, natDegree_one, Nat.max_zero] at h_loc_13119
      have hyh := height_rational_map_error_le hcop hAs hDs F x
      rw [← h_loc_23105, max_self] at hyh
      have h_loc_13937 := h_loc_8678 y hy0 hy1
      have h_loc_3471 : (A.natDegree : ℝ) * ht x - ValuationPullbackBounds ≤ (1 + ε / (A.natDegree + 1)) *
          (projective_height_1 f x + (E.natDegree : ℝ) * ht x + ValuationPullbackBounds + Real.log n₀ + B) := by
        have h1 := (abs_le.mp hyh).1
        have h2 := (abs_le.mp h_loc_13119).2
        calc (A.natDegree : ℝ) * ht x - ValuationPullbackBounds ≤ ht y := by linarith
          _ ≤ (1 + ε / (A.natDegree + 1)) * (logarithmicRadical_1 y + B)   := h_loc_13937
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)    (by positivity)
      have := height_bound_of_linear_inequality_1 heR (div_mul_cancel₀ ε hR1.ne') (by positivity) hε hh h_le_7629 h_loc_3471
      have heC : (0 : ℝ) ≤ (e : ℝ) * ValuationPullbackBounds := by positivity
      linarith

end Corollaries_1
