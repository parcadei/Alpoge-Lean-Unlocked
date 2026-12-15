module
public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

section h_arg_6943

variable {R : Type*} [CommRing R] {q x y c : R} {k l m : ℕ}

private lemma pow_add_dvd_mul (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma pow_dvd_mul_of_le_add_1 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add_dvd_mul hx hy)

private lemma exact_pow_dvd_add (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma exact_divisibility_unit_mul (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma exact_power_dvd_neg_iff :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable [IsDomain R]

private lemma pow_succ_dvd_mul_iff (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma exact_prime_power_mul (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, wed_100⟩ := hy
  rw [pow_succ_dvd_mul_iff hq] at hu wed_100
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    pow_succ_dvd_mul_iff hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu wed_100⟩

end h_arg_6943

variable {p : ℕ} [Fact p.Prime]

private lemma is_unit_int_cast_of_not_dvd {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ℤ_[p]) :=
  PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one _)
    (not_lt.1 fun h ↦ ha ((PadicInt.norm_int_lt_one_iff_dvd a).1 h))

private lemma valuation_eq_of_exact_divisibility {x : ℤ_[p]} {m : ℕ}
    (hx : (p : ℤ_[p]) ^ m ∣ x ∧ ¬ (p : ℤ_[p]) ^ (m + 1) ∣ x) : x.valuation = m := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  rw [pow_succ_dvd_mul_iff PadicInt.prime_p] at hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (dvd_zero _)
  suffices u.valuation = 0 by rw [PadicInt.valuation_p_pow_mul _ _ hu0, this, add_zero]
  by_contra h
  have hmem := (PadicInt.mem_span_pow_iff_le_valuation u hu0 1).2 (by omega)
  exact hu (by simpa using Ideal.mem_span_singleton.1 hmem)

theorem curve_prime_ideal_estimate : prime_curve_local_condition := by
  intro p _ hp W n hn _ ⟨⟨h1, h2, h3, h4, abv_100⟩, h2'⟩ h_loc_3318
  have hq : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have h_le_3212 : IsUnit (4 : ℤ_[p]) := by
    simpa using is_unit_int_cast_of_not_dvd (p := p) (a := 4) fun h ↦ by
      have := Int.le_of_dvd (by norm_num) h
      omega
  have hb2 : (p : ℤ_[p]) ^ 1 ∣ W.b₂ ∧ ¬ (p : ℤ_[p]) ^ (1 + 1) ∣ W.b₂ := by
    rw [b₂, add_comm]
    exact exact_pow_dvd_add ((exact_divisibility_unit_mul h_le_3212).2 ⟨h2, h2'⟩)
      (by simpa using pow_dvd_pow_of_dvd h1 2)
  have h_loc_15306 : (p : ℤ_[p]) ^ ((n + 5) / 2) ∣ W.b₄ :=
    dvd_add (dvd_mul_of_dvd_right h4 2) (pow_dvd_mul_of_le_add_1 (by omega) h1 h3)
  have h_loc_13604 : (p : ℤ_[p]) ^ (n + 3) ∣ W.b₆ := by
    rw [b₆, sq]
    exact dvd_add (pow_dvd_mul_of_le_add_1 (by omega) h3 h3) (dvd_mul_of_dvd_right abv_100 4)
  have h_loc_1308 : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.b₈ := by
    rcases Nat.even_or_odd n with he | ho
    · have ht : ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
        simpa [SatisfiesStarCondition_1, Nat.not_odd_iff_even.2 he] using h_loc_3318
      obtain ⟨k, rfl⟩ := he
      have hd : (p : ℤ_[p]) ^ (k + k + 4) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ :=
        dvd_sub (sq W.a₄ ▸ pow_dvd_mul_of_le_add_1 (by omega) h4 h4)
          (pow_dvd_mul_of_le_add_1 (by omega) (dvd_mul_of_dvd_right h2 4) abv_100)
      rw [show W.b₈ = -(W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) +
          (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * (W.a₃ * W.a₃)) by rw [b₈]; ring]
      refine exact_pow_dvd_add (exact_power_dvd_neg_iff.2 ⟨hd, ht⟩) (dvd_add (dvd_sub ?_ ?_) ?_)
      · exact pow_dvd_mul_of_le_add_1 (by omega) (pow_add_dvd_mul h1 h1) abv_100
      · exact pow_dvd_mul_of_le_add_1 (by omega) (pow_add_dvd_mul h1 h3) h4
      · exact pow_dvd_mul_of_le_add_1 (by omega) h2 (pow_add_dvd_mul h3 h3)
    · have ht : ¬ (p : ℤ_[p]) ^ (n + 3 + 1) ∣ W.b₆ := by
        simpa [SatisfiesStarCondition_1, ho] using h_loc_3318
      have hsq : (p : ℤ_[p]) ^ (1 + (n + 3) + 1) ∣ W.b₄ ^ 2 := by
        rw [sq]
        exact pow_dvd_mul_of_le_add_1 (by obtain ⟨k, rfl⟩ := ho; omega) h_loc_15306 h_loc_15306
      have h := exact_pow_dvd_add (exact_prime_power_mul hq hb2 ⟨h_loc_13604, ht⟩) (dvd_neg.2 hsq)
      rw [← sub_eq_add_neg, ← b_relation, exact_divisibility_unit_mul h_le_3212] at h
      rwa [show 1 + (n + 3) = n + 4 by omega] at h
  refine ⟨?_, valuation_eq_of_exact_divisibility (m := n + 6) ?_⟩
  · rw [c₄, sq]
    exact dvd_sub (dvd_mul_of_dvd_left (by simpa using hb2.1) _)
      (dvd_mul_of_dvd_right ((dvd_pow_self _ (by omega)).trans h_loc_15306) 24)
  have h_loc_3471 := exact_prime_power_mul hq (exact_prime_power_mul hq hb2 hb2) h_loc_1308
  rw [show 1 + 1 + (n + 4) = n + 6 by omega] at h_loc_3471
  rw [show W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
      (9 * (W.b₂ * W.b₄ * W.b₆) - 8 * (W.b₄ * (W.b₄ * W.b₄)) - 27 * (W.b₆ * W.b₆)) by
    rw [Δ]; ring]
  refine exact_pow_dvd_add (exact_power_dvd_neg_iff.2 h_loc_3471) (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (pow_dvd_mul_of_le_add_1 (by omega) (pow_add_dvd_mul hb2.1 h_loc_15306) h_loc_13604) 9
  · exact dvd_mul_of_dvd_right (pow_dvd_mul_of_le_add_1 (by omega) h_loc_15306 (pow_add_dvd_mul h_loc_15306 h_loc_15306)) 8
  · exact dvd_mul_of_dvd_right (pow_dvd_mul_of_le_add_1 (by omega) h_loc_13604 h_loc_13604) 27

end Corollaries_1.ConductorCount_1
