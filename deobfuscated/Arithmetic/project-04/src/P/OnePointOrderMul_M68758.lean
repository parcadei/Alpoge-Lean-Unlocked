module
public import P.FinitePlaceOrder_M81305

@[expose] public section

namespace normalized_j_radical_bound

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

variable (v : HeightOneSpectrum (𝓞 F))

theorem finite_place_order_zero_1 : finite_place_order v (0 : F) = 0 := by
  simp [finite_place_order]

theorem order_ne_zero_iff_valuation_ne_one {x : F} (hx : x ≠ 0) : finite_place_order v x ≠ 0 ↔ v.valuation F x ≠ 1 := by
  have wed_100 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold finite_place_order
  rw [ne_eq, neg_eq_zero, not_iff_not]
  constructor
  · intro h
    rw [← WithZero.exp_log wed_100, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

theorem one_point_order_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y := by
  unfold finite_place_order
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy),
    neg_add]

theorem finite_place_order_nat_eq_zero {n m k : ℕ} (hn : (n : 𝓞 F) ∉ v.asIdeal) (hm : m ∣ n ^ k) :
    finite_place_order v (m : F) = 0 := by
  have hm' : (m : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hdvd : (m : 𝓞 F) ∣ (n : 𝓞 F) ^ k := by
      rw [← Nat.cast_pow]
      exact Nat.cast_dvd_cast hm
    exact hn (v.isPrime.mem_of_pow_mem k (Ideal.mem_of_dvd _ hdvd h))
  unfold finite_place_order
  rw [← map_natCast (algebraMap (𝓞 F) F) m, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hm', WithZero.log_one, neg_zero]

theorem one_le_finite_place_order {n : ℕ} (form_nonneg_of_mem : n ≠ 0) (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ finite_place_order v (n : F) := by
  have h_loc_4055 : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 form_nonneg_of_mem
  have hlt : v.intValuation (n : 𝓞 F) < 1 := (v.intValuation_lt_one_iff_mem _).2 hn
  have eva_108 : v.intValuation (n : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ h_loc_4055
  have exh_100 : WithZero.log (v.intValuation (n : 𝓞 F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp eva_108).2 (by rwa [WithZero.exp_zero])
  unfold finite_place_order
  rw [← map_natCast (algebraMap (𝓞 F) F) n, HeightOneSpectrum.valuation_of_algebraMap]
  omega

theorem finite_place_order_sub_one_of_neg {x : F} (hx : finite_place_order v x < 0) : finite_place_order v (x - 1) = finite_place_order v x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [finite_place_order] at hx
  have wed_100 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hgt : 1 < v.valuation F x := by
    have h0 : (0 : ℤ) < WithZero.log (v.valuation F x) := by
      unfold finite_place_order at hx
      omega
    simpa using (WithZero.lt_log_iff_exp_lt wed_100).1 h0
  unfold finite_place_order
  rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])]

theorem finite_place_order_sub_one_of_pos {x : F} (hx : 0 < finite_place_order v x) : finite_place_order v (x - 1) = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [finite_place_order] at hx
  have wed_100 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hlt : v.valuation F x < 1 := by
    have h0 : WithZero.log (v.valuation F x) < (0 : ℤ) := by
      unfold finite_place_order at hx
      omega
    simpa using (WithZero.log_lt_iff_lt_exp wed_100).1 h0
  unfold finite_place_order
  rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one, WithZero.log_one,
    neg_zero]

theorem order_sub_one_nonneg {x : F} (hx : 0 ≤ finite_place_order v x) : 0 ≤ finite_place_order v (x - 1) := by
  have hle : v.valuation F x ≤ 1 := by
    have h0 : WithZero.log (v.valuation F x) ≤ (0 : ℤ) := by
      unfold finite_place_order at hx
      omega
    simpa using WithZero.le_exp_of_log_le h0
  have hle' : v.valuation F (x - 1) ≤ 1 :=
    Valuation.map_sub_le _ hle (by rw [map_one])
  unfold finite_place_order
  rw [Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (v.valuation F (x - 1)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using hle')

theorem finite_place_eq_norm_pow_neg_order {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-finite_place_order v x) := by
  have wed_100 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ wed_100,
    WithZero.toAdd_unzero_eq_log wed_100]
  simp [finite_place_order]

end normalized_j_radical_bound
