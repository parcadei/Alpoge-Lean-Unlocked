module
public import Q.ExistsRatfuncLocalFiltration_M38002
public import Q.ArithmeticAction_M54411

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : Mri_100 K} {τ : K}

namespace PolynomialIdentities_6

theorem witt_pow_coeff_zero {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem truncate_pow_mod_prime_power {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (wed_100 : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    truncate_prime_power_eq_one wed_100, one_pow, mul_one]

omit [Fact p.Prime] in
theorem witt_reconstruct_of_head_one {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    map_one_intertwine_iff p (fun j => a.coeff j) = a := by
  ext j
  simp only [map_one_intertwine_iff, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl

end PolynomialIdentities_6

open PolynomialIdentities_6 in
theorem exists_analytic_cone_neighborhoods (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (int_109 : witt_coefficient_condition Φ 0 m Z) (h_diff : Z.coeff 0 = τ) (hS : ∀ i, witt_coefficient_condition Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, witt_coefficient_condition Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (coordinate_exponent_2 p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (exists_chart_for_parameter_fiber p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have h_loc_16547 : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have h_loc_8499 : Z = t τ * u := by rw [hu, ← mul_assoc, h_loc_16547, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, h_diff,
      inv_mul_cancel₀ hΦ.ne]
  have h_mem_1432 : witt_coefficient_condition Φ 1 m u := by
    have := (witt_coefficient_condition.witt_weight_bound_teichmuller (p := p) (m := m) hΦ.inv).mul int_109
    simpa using this
  have h_mem_55 : wit_102 Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (h_mem_1432 j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have projection_intertwines_matrix : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have pol_110 : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, truncate_prime_power_eq_one hu0, one_pow]
  have h_loc_24049 : ∀ r : ℕ, witt_coefficient_condition Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (wit_102.pow hm h_mem_55 ((p ^ m - 1) * r)).toI hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have h_mem_2416 : ∀ i, witt_coefficient_condition Φ (-1) m (ζ i) := by
    intro i
    have h := ((witt_coefficient_condition.pow (witt_coefficient_condition.witt_weight_bound_teichmuller (p := p) (m := m) hΦ.inv) (e i)).mul (h_loc_24049 (e i))).mul (hη i)
    refine witt_coefficient_condition.mono hm h ?_
    have := hE i
    push_cast
    omega
  have h_loc_24313 : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, h_loc_16547, one_pow, one_mul, map_mul, pol_110, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have h_loc_23335 : ∀ i, witt_coefficient_condition Φ 0 m (S' i) := fun i => (hS i).add ((h_mem_2416 i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have h_loc_9466 : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using h_mem_2416 i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with wed_100
  have height_cons_one_le_sum : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [wed_100, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (h_loc_9466 i).1
  have h_mem_1099 : ∀ i, witt_coefficient_condition Φ 0 m (v i) := by
    intro i
    simpa using (witt_coefficient_condition.witt_weight_bound_teichmuller (p := p) (m := m) (h_loc_9466 i).2.2).mul (h_loc_23335 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with homogeneous_pred
  have h_loc_3471 : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (h_loc_9466 i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [homogeneous_pred, t]; rw [map_mul, map_pow]
      rw [this]; simp only [wed_100, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, h_loc_24313, h_loc_8499, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with lie_bracket_eq_zero_of_ne
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have h_le_3987 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [lie_bracket_eq_zero_of_ne, ← pow_succ', Nat.sub_add_cancel h_le_3987]
    exact this
  set ρ := v i0 ^ e' with hρ
  have h_lt_505 : ρ.coeff 0 = 1 := by rw [hρ, witt_pow_coeff_zero, height_cons_one_le_sum, one_pow]
  set u' := u * ρ with hu'
  have h_ne_zero_415 : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, h_lt_505, one_mul]
  have h_loc_8569 : witt_coefficient_condition Φ 1 m u' := by
    simpa using h_mem_1432.mul (witt_coefficient_condition.pow (h_mem_1099 i0) e' : witt_coefficient_condition Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have h_loc_15681 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, height_cons_one_le_sum, witt_pow_coeff_zero, h_lt_505, one_pow, one_mul]
  have h_loc_15509 : ∀ i, witt_coefficient_condition Φ 0 m (v' i) := by
    intro i
    simpa using (h_mem_1099 i).mul (witt_coefficient_condition.pow (witt_coefficient_condition.pow (h_mem_1099 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, if_pos rfl, homogeneous_pred]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (h_loc_9466 i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, if_neg hj0, coordinate_exponent_2]
    by_cases hi : i = i0
    · subst hi
      simp only [if_true, true_and, if_pos hj0]
      simpa using h_loc_8569 j hjm
    · rw [if_neg (fun h => hi h.1), if_neg hi]
      simpa using h_loc_15509 i j hjm
  · intro i
    have bounded_field_representation_one : map_one_intertwine_iff p (fun j => y (i0, j)) = u' := by
      rw [← witt_reconstruct_of_head_one u' h_ne_zero_415]; ext j
      rcases j with _ | j
      · simp [map_one_intertwine_iff, WittVector.coeff_mk]
      · simp [map_one_intertwine_iff, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [h_loc_3471 i]
    simp only [exists_chart_for_parameter_fiber, bounded_field_representation_one, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        truncate_pow_mod_prime_power (height_cons_one_le_sum i) (e' * e i), mul_comm e' (e i), hee, ← truncate_pow_mod_prime_power (height_cons_one_le_sum i), pow_one]
      simp only [T, t, mul_assoc]
    · have h_loc_5636 : map_one_intertwine_iff p (fun j => y (i, j)) = v' i := by
        rw [← witt_reconstruct_of_head_one (v' i) (h_loc_15681 i)]; ext j
        rcases j with _ | j
        · simp [map_one_intertwine_iff, WittVector.coeff_mk]
        · simp [map_one_intertwine_iff, WittVector.coeff_mk, y, hi]
      rw [if_neg hi, h_loc_5636, hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, truncate_prime_power_eq_one h_lt_505, one_pow, mul_one]

end MultivariatePolynomial_2
