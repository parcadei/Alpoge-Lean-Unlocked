import Mathlib

noncomputable section

open PowerSeries Finset

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.NatProduct

variable {R : Type} [CommRing R]

private def power_series_congruent (n : ℕ) (p q : PowerSeries R) : Prop := ∀ i < n, coeff i p = coeff i q

private theorem power_series_congruent.mono {n m : ℕ} {p q : PowerSeries R} (h : power_series_congruent n p q) (hm : m ≤ n) :
    power_series_congruent m p q := fun i hi => h i (by omega)

private theorem power_series_congruent.trans {n : ℕ} {p q u : PowerSeries R} (h : power_series_congruent n p q) (h' : power_series_congruent n q u) :
    power_series_congruent n p u := fun i hi => (h i hi).trans (h' i hi)

private theorem power_series_congruent.add {n : ℕ} {p p' q q' : PowerSeries R} (hp : power_series_congruent n p p') (hq : power_series_congruent n q q') :
    power_series_congruent n (p + q) (p' + q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem power_series_congruent.fg_adjoin_and_is_transcendence_basis {n : ℕ} {p p' q q' : PowerSeries R} (hp : power_series_congruent n p p') (hq : power_series_congruent n q q') :
    power_series_congruent n (p - q) (p' - q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem power_series_congruent.mul {n : ℕ} {p p' q q' : PowerSeries R} (hp : power_series_congruent n p p') (hq : power_series_congruent n q q') :
    power_series_congruent n (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem power_series_congruent.pow {n : ℕ} {p p' : PowerSeries R} (hp : power_series_congruent n p p') (k : ℕ) :
    power_series_congruent n (p ^ k) (p' ^ k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

private theorem power_series_congruent.pol_100 {n : ℕ} {ι : Type} (L : Finset ι) {p p' : ι → PowerSeries R}
    (h : ∀ i ∈ L, power_series_congruent n (p i) (p' i)) : power_series_congruent n (∑ i ∈ L, p i) (∑ i ∈ L, p' i) := fun k hk => by
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i hi => h i hi k hk

private theorem power_series_congruent.power_series_congruent_succ {n : ℕ} {p p' q q' : PowerSeries R} (hp0 : constantCoeff p = 0)
    (h_le_5329 : constantCoeff p' = 0) (tan_101 : constantCoeff q = 0) (h_ne_zero_449 : constantCoeff q' = 0) (hp : power_series_congruent n p p')
    (hq : power_series_congruent n q q') : power_series_congruent (n + 1) (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hp0, h_le_5329, zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, tan_101, h_ne_zero_449, mul_zero, mul_zero]
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem power_series_congruent.filtered_taylor_mul_var_pow {n e : ℕ} (he : 1 ≤ e) {p p' : PowerSeries R} (hp : power_series_congruent n p p') :
    power_series_congruent (n + 1) (X ^ e * p) (X ^ e * p') := fun i hi => by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with h
  · exact hp _ (by omega)
  · rfl

theorem coeff_eq_succ_of_constant_zero (Ψ : PowerSeries R → PowerSeries R)
    (h0 : ∀ p, constantCoeff p = 0 → constantCoeff (Ψ p) = 0)
    (h : ∀ (n : ℕ) (p q : PowerSeries R), constantCoeff p = 0 → constantCoeff q = 0 →
      (∀ i < n, coeff i p = coeff i q) → ∀ i < n + 1, coeff i (Ψ p) = coeff i (Ψ q)) :
    ∃! p, constantCoeff p = 0 ∧ Ψ p = p := by
  set u : ℕ → PowerSeries R := fun k => Ψ^[k] 0 with hu
  have hsucc : ∀ k, u (k + 1) = Ψ (u k) := fun k => Function.iterate_succ_apply' Ψ k 0
  have hu0 : ∀ k, constantCoeff (u k) = 0 := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih => rw [hsucc]; exact h0 _ ih
  have exists_square_parameter_configuration : ∀ k, power_series_congruent k (u (k + 1)) (u k) := by
    intro k
    induction k with
    | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      have := h k _ _ (hu0 (k + 1)) (hu0 k) ih
      intro i hi
      rw [hsucc (k + 1), this i hi, ← hsucc k]
  have h_loc_9197 : ∀ k m, k ≤ m → power_series_congruent k (u m) (u k) := by
    intro k m global_bound_of_local_estimates_1
    induction m, global_bound_of_local_estimates_1 using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m global_bound_of_local_estimates_1 ih => exact ((exists_square_parameter_configuration m).mono global_bound_of_local_estimates_1).trans ih
  set p := PowerSeries.mk fun i => coeff i (u (i + 1)) with hp
  have hpu : ∀ n, power_series_congruent n p (u n) := by
    intro n i hi
    rw [hp, coeff_mk]
    exact (h_loc_9197 (i + 1) n hi i (Nat.lt_succ_self i)).symm
  have hp0 : constantCoeff p = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact hu0 1
  refine ⟨p, ⟨hp0, ?_⟩, ?_⟩
  · ext i
    rw [h i p (u i) hp0 (hu0 i) (hpu i) i (Nat.lt_succ_self i), ← hsucc, hp, coeff_mk]
  · rintro q ⟨tan_101, hq⟩
    have h_loc_19329 : ∀ n, power_series_congruent n q p := by
      intro n
      induction n with
      | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
      | succ n ih =>
        have := h n q p tan_101 hp0 ih
        intro i hi
        have hpf : Ψ p = p := by
          ext j
          rw [h j p (u j) hp0 (hu0 j) (hpu j) j (Nat.lt_succ_self j), ← hsucc, hp, coeff_mk]
        rw [← hq, ← hpf]
        exact this i hi
    ext i
    exact h_loc_19329 (i + 1) i (Nat.lt_succ_self i)

def power_series_expression (a b : ℕ) (t : R) (Y : PowerSeries R) {ι : Type} (L : Finset ι) (c : ι → R) (e f g : ι → ℕ)
    (P : PowerSeries R) : PowerSeries R :=
  C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
    ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)

private theorem constant_coeff_geometric_sum_sub_one {P : PowerSeries R} (hP : constantCoeff P = 0) (a : ℕ) :
    constantCoeff (∑ j ∈ range a, ((1 + P) ^ j - 1)) = 0 := by
  simp [hP]

theorem exists_unique_zero_constant_fixed_point (a b : ℕ) (t : R) {Y : PowerSeries R} (hY : constantCoeff Y = 1) {ι : Type}
    (L : Finset ι) (c : ι → R) (e f g : ι → ℕ) (he : ∀ i ∈ L, 1 ≤ e i) :
    ∃! P, constantCoeff P = 0 ∧ power_series_expression a b t Y L c e f g P = P := by
  have h_loc_5629 : ∀ (P : PowerSeries R), ∀ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i =
      X ^ e i * (C (c i) * Y ^ f i * (1 + P) ^ g i) := fun _ _ _ => by ring
  apply coeff_eq_succ_of_constant_zero
  · intro P hP
    have hsum : constantCoeff (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = 0 := by
      rw [sum_congr rfl (h_loc_5629 P), map_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [map_mul, map_pow, constantCoeff_X, zero_pow (by have := he i hi; omega), zero_mul]
    simp only [power_series_expression, map_mul, map_sub, hsum, map_pow, hY, hP, constant_coeff_geometric_sum_sub_one hP]
    simp
  · intro n P Q hP hQ hPQ
    have hPQ' : power_series_congruent n P Q := hPQ
    have h1 : power_series_congruent n (1 + P) (1 + Q) := power_series_congruent.add (fun _ _ => rfl) hPQ'
    have hT : power_series_congruent n (∑ j ∈ range a, ((1 + P) ^ j - 1)) (∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      power_series_congruent.pol_100 _ fun j _ => (h1.pow j).fg_adjoin_and_is_transcendence_basis fun _ _ => rfl
    have h_loc_3471 : power_series_congruent (n + 1) (P * ∑ j ∈ range a, ((1 + P) ^ j - 1)) (Q * ∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      power_series_congruent.power_series_congruent_succ hP hQ (constant_coeff_geometric_sum_sub_one hP a) (constant_coeff_geometric_sum_sub_one hQ a) hPQ' hT
    have hsum : power_series_congruent (n + 1) (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)
        (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + Q) ^ g i) := by
      rw [sum_congr rfl (h_loc_5629 P), sum_congr rfl (h_loc_5629 Q)]
      exact power_series_congruent.pol_100 _ fun i hi =>
        power_series_congruent.filtered_taylor_mul_var_pow (he i hi) (power_series_congruent.mul (fun _ _ => rfl) (h1.pow _))
    have szp_100 : power_series_congruent (n + 1) (power_series_expression a b t Y L c e f g P) (power_series_expression a b t Y L c e f g Q) :=
      power_series_congruent.mul (fun _ _ => rfl) (power_series_congruent.fg_adjoin_and_is_transcendence_basis (power_series_congruent.fg_adjoin_and_is_transcendence_basis (fun _ _ => rfl) h_loc_3471) hsum)
    exact szp_100

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.NatProduct
