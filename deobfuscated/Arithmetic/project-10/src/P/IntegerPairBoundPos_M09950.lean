module

public import P.RationalFiberCardBound_M40494

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

private theorem integer_pair_bound_pos {A : ℤ} (B : ℤ) (hA : A ≠ 0) : 0 < integer_pair_bound_2 A B :=
  Nat.gcd_pos_of_pos_left _ (by positivity)

private theorem left_parameter_mul_bound (A B : ℤ) : left_integer_parameter A B * integer_pair_bound_2 A B = 4 * A ^ 3 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [integer_pair_bound_2, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _

private theorem right_parameter_mul_bound (A B : ℤ) :
    right_integer_parameter A B * integer_pair_bound_2 A B = 27 * B ^ 2 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [integer_pair_bound_2, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _

private theorem integer_parameter_alternatives {A B : ℤ} {a b : ℕ} (hA : A ≠ 0) (h : integer_pair_indices A B = (a, b)) :
    (left_integer_parameter A B = a ∧ right_integer_parameter A B = b) ∨ (left_integer_parameter A B = -b ∧ right_integer_parameter A B = a + b) ∨
      (left_integer_parameter A B = -(a + b) ∧ right_integer_parameter A B = a) := by
  have wed_100 : 0 ≤ right_integer_parameter A B := by
    have h1 := right_parameter_mul_bound A B
    have h2 : (0 : ℤ) < integer_pair_bound_2 A B := by exact_mod_cast integer_pair_bound_pos B hA
    nlinarith [sq_nonneg B]
  unfold integer_pair_indices integer_pair_weight_1 at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem factorization_left_parameter_identity {A : ℤ} (B : ℤ) (hA : A ≠ 0) (p : ℕ) :
    (4 : ℕ).factorization p + 3 * A.natAbs.factorization p =
      (left_integer_parameter A B).natAbs.factorization p + (integer_pair_bound_2 A B).factorization p := by
  have h : (left_integer_parameter A B).natAbs * integer_pair_bound_2 A B = 4 * A.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (left_parameter_mul_bound A B)
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hu : (left_integer_parameter A B).natAbs ≠ 0 := by
    rintro hu; simp [hu, hA] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hu (integer_pair_bound_pos B hA).ne', Nat.factorization_mul
    (by norm_num : (4 : ℕ) ≠ 0) (pow_ne_zero 3 hA'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem factorization_right_parameter_identity {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (p : ℕ) :
    (27 : ℕ).factorization p + 2 * B.natAbs.factorization p =
      (right_integer_parameter A B).natAbs.factorization p + (integer_pair_bound_2 A B).factorization p := by
  have h : (right_integer_parameter A B).natAbs * integer_pair_bound_2 A B = 27 * B.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (right_parameter_mul_bound A B)
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have wed_100 : (right_integer_parameter A B).natAbs ≠ 0 := by
    rintro wed_100; simp [wed_100, hB] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul wed_100 (integer_pair_bound_pos B hA).ne', Nat.factorization_mul
    (by norm_num : (27 : ℕ) ≠ 0) (pow_ne_zero 2 hB'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem not_four_six_le_factorization {A B : ℤ} (hr : szpiro_pair_condition A B) (hA : A ≠ 0)
    (hB : B ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
  rintro ⟨h4, abv_100⟩
  refine hr p hp ⟨?_, ?_⟩
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hA)).mpr h4
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mpr abv_100

private theorem dvd_weight_iff_factorization {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (h_loc_20911 : ¬ (p : ℤ) ∣ left_integer_parameter A B * right_integer_parameter A B * integer_pair_weight_1 A B) :
    p ∣ integral_height A B ↔ 2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p := by
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hu : (left_integer_parameter A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      h_loc_20911 (((Int.natCast_dvd.mpr h).mul_right _).mul_right _)
  have wed_100 : (right_integer_parameter A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      h_loc_20911 (((Int.natCast_dvd.mpr h).mul_left _).mul_right _)
  have h4 : (4 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h_loc_8971 : (27 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by norm_num; exact h))
    omega
  have hc := factorization_left_parameter_identity B hA p
  have hs := factorization_right_parameter_identity hA hB p
  have hgcd : Nat.gcd A.natAbs B.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  unfold integral_height
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq.1.1).mp hpq
    have h1 := (hp.dvd_iff_one_le_factorization hA').mp (hq.1.2.1.trans (Nat.gcd_dvd_left _ _))
    omega
  · rintro ⟨h2, -⟩
    refine ⟨p, ?_, dvd_rfl⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hp, Nat.dvd_gcd ?_ ?_, hgcd⟩, h5, h_loc_20911⟩
    · exact (hp.dvd_iff_one_le_factorization hA').mpr (by omega)
    · exact (hp.dvd_iff_one_le_factorization hB').mpr (by omega)

private theorem szpiro_pair_eq_of_parameters {A B A' B' : ℤ} (hr : szpiro_pair_condition A B) (hr' : szpiro_pair_condition A' B')
    (hA : A ≠ 0) (hB : B ≠ 0) (hA' : A' ≠ 0) (hB' : B' ≠ 0)
    (hu : left_integer_parameter A B = left_integer_parameter A' B') (wed_100 : right_integer_parameter A B = right_integer_parameter A' B')
    (h_loc_25190 : 0 < B ↔ 0 < B')
    (h_mem_1210 : ∀ p : ℕ, p.Prime →
      (2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p ↔
        2 ≤ A'.natAbs.factorization p ∧ 3 ≤ B'.natAbs.factorization p)) :
    A = A' ∧ B = B' := by
  have hg : integer_pair_bound_2 A B = integer_pair_bound_2 A' B' := by
    refine Nat.eq_of_factorization_eq (integer_pair_bound_pos B hA).ne' (integer_pair_bound_pos B' hA').ne' fun p => ?_
    by_cases hp : p.Prime
    · have := factorization_left_parameter_identity B hA p
      have := factorization_left_parameter_identity B' hA' p
      have := factorization_right_parameter_identity hA hB p
      have := factorization_right_parameter_identity hA' hB' p
      have := not_four_six_le_factorization hr hA hB hp
      have := not_four_six_le_factorization hr' hA' hB' hp
      have := h_mem_1210 p hp
      rw [hu, wed_100] at *
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have h_loc_14487 := left_parameter_mul_bound A B
  have hsq := right_parameter_mul_bound A B
  rw [hu, wed_100, hg, left_parameter_mul_bound] at *
  rw [hg, right_parameter_mul_bound] at hsq
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith), ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : B ^ 2 = B' ^ 2) with h | h <;> omega

theorem computable_finite_pair_condition : computable_finset_condition := by
  classical
  intro h_loc_15948 a b s F hF
  set P := (6 * a * b * (a + b)).primeFactors with h_loc_20177
  set T : Finset (ℤ × ℤ) := {((a : ℤ), (b : ℤ)), (-(b : ℤ), (a : ℤ) + b), (-((a : ℤ) + b), (a : ℤ))}
  let key : ℤ × ℤ → (ℤ × ℤ) × Bool × Finset ℕ := fun q =>
    ((left_integer_parameter q.1 q.2, right_integer_parameter q.1 q.2), decide (0 < q.2),
      P.filter fun p => 2 ≤ q.1.natAbs.factorization p ∧ 3 ≤ q.2.natAbs.factorization p)
  have hmaps : Set.MapsTo key F
      ((T ×ˢ ((Finset.univ : Finset Bool) ×ˢ P.powerset) : Finset _) : Set _) := by
    intro q hq
    obtain ⟨-, hA, -, -, hab, -⟩ := hF q (Finset.mem_coe.mp hq)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_powerset,
      Finset.filter_subset, and_true, key, T, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    exact integer_parameter_alternatives hA hab
  have hinj : Set.InjOn key F := by
    intro q hq q' hq' hlo_102
    obtain ⟨hr, hA, hB, hD, hab, hs⟩ := hF q (Finset.mem_coe.mp hq)
    obtain ⟨hr', hA', hB', -, hab', hs'⟩ := hF q' (Finset.mem_coe.mp hq')
    simp only [key, Prod.mk.injEq, decide_eq_decide] at hlo_102
    obtain ⟨⟨hu, wed_100⟩, h_loc_25190, h_loc_19742⟩ := hlo_102
    have ha := (h_loc_15948 q.1 q.2 hA hB hD).1
    have hb := (h_loc_15948 q.1 q.2 hA hB hD).2.1
    rw [hab] at ha hb
    have hn : 6 * a * b * (a + b) ≠ 0 := by positivity
    refine Prod.ext_iff.mpr (szpiro_pair_eq_of_parameters hr hr' hA hB hA' hB' hu wed_100 h_loc_25190 fun p hp => ?_)
    by_cases hpP : p ∈ P
    · have := congrArg (p ∈ ·) h_loc_19742
      simpa [hpP] using this
    have h_loc_9963 : ¬ p ∣ 6 * a * b * (a + b) := fun h => hpP (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
    have h5 : 5 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact h_loc_9963 ⟨3 * a * b * (a + b), by ring⟩
      have h3 : p ≠ 3 := by rintro rfl; exact h_loc_9963 ⟨2 * a * b * (a + b), by ring⟩
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    have h_loc_20911 : ¬ (p : ℤ) ∣ left_integer_parameter q.1 q.2 * right_integer_parameter q.1 q.2 * integer_pair_weight_1 q.1 q.2 := by
      intro h
      apply h_loc_9963
      have height_bound_prod : left_integer_parameter q.1 q.2 * right_integer_parameter q.1 q.2 * integer_pair_weight_1 q.1 q.2 =
          ((a * b * (a + b) : ℕ) : ℤ) ∨
          left_integer_parameter q.1 q.2 * right_integer_parameter q.1 q.2 * integer_pair_weight_1 q.1 q.2 =
          -((a * b * (a + b) : ℕ) : ℤ) := by
        unfold integer_pair_weight_1
        rcases integer_parameter_alternatives hA hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> push_cast
        · left; ring
        · right; ring
        · left; ring
      have : p ∣ a * b * (a + b) := by
        rcases height_bound_prod with h' | h' <;> rw [h'] at h
        · exact Int.natCast_dvd_natCast.mp h
        · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
      exact this.trans ⟨6, by ring⟩
    have h_loc_821 : ¬ (p : ℤ) ∣ left_integer_parameter q'.1 q'.2 * right_integer_parameter q'.1 q'.2 * integer_pair_weight_1 q'.1 q'.2 := by
      simpa only [integer_pair_weight_1, hu, wed_100] using h_loc_20911
    rw [← dvd_weight_iff_factorization hA hB hp h5 h_loc_20911, ← dvd_weight_iff_factorization hA' hB' hp h5 h_loc_821, hs, hs']
  calc F.card ≤ (T ×ˢ (Finset.univ ×ˢ P.powerset)).card :=
        Finset.card_le_card_of_injOn key hmaps hinj
    _ ≤ 3 * (2 * 2 ^ P.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_powerset]
        exact Nat.mul_le_mul_right _ Finset.card_le_three
    _ = 6 * 2 ^ P.card := by ring

end Corollaries_1.PrimeWeights_3
