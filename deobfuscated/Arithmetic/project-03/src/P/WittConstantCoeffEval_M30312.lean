module
public import P.WeightedCoeff_M03981

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

def prime_pair_expression (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  ∑ i ∈ Finset.range (p - 1), ((p.choose (i + 1) / p : ℕ) : R) * a ^ (i + 1) * b ^ (p - (i + 1))

private lemma map_witt_carry (p : ℕ) {R T F : Type*} [CommRing R] [CommRing T] [FunLike F R T]
    [RingHomClass F R T] (f : F) (a b : R) :
    f (prime_pair_expression p a b) = prime_pair_expression p (f a) (f b) := by
  simp [prime_pair_expression, map_sum, map_mul, map_pow, map_natCast]

private lemma binomial_correction_zero_right (p : ℕ) {R : Type*} [CommRing R] (a : R) :
    prime_pair_expression p a 0 = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [zero_pow (by omega), mul_zero]

private lemma add_pow_prime_eq_add_correction (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]
    (a b : R) : (a + b) ^ p = a ^ p + b ^ p + p * prime_pair_expression p a b := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ', prime_pair_expression, Finset.mul_sum,
    show q + 2 - 1 = q + 1 by omega]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
    Nat.sub_self, Nat.choose_self]
  have hsum : ∑ i ∈ Finset.range (q + 1), a ^ (i + 1) * b ^ (q + 2 - (i + 1)) *
      ((q + 2).choose (i + 1) : R) = ∑ i ∈ Finset.range (q + 1), ((q + 2 : ℕ) : R) *
      (((q + 2).choose (i + 1) / (q + 2) : ℕ) * a ^ (i + 1) * b ^ (q + 2 - (i + 1))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hdvd : q + 2 ∣ (q + 2).choose (i + 1) :=
      hp.out.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
    rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    ring
  rw [hsum]
  ring

private lemma witt_add_one_formula (p : ℕ) [hp : Fact p.Prime] :
    WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) - prime_pair_expression p (X (0, 0)) (X (1, 0)) := by
  have h : bind₁ (WittVector.wittAdd p) (wittPolynomial p ℤ 1) =
      bind₁ (fun i => rename (Prod.mk i) (wittPolynomial p ℤ 1))
        (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p _ 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    WittVector.wittAdd_zero, map_natCast] at h
  rw [add_pow_prime_eq_add_correction p] at h
  have hp0 : (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine mul_left_cancel₀ hp0 ?_
  linear_combination h

private lemma witt_constant_coeff_eval (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - prime_pair_expression p (x.coeff 0) (y.coeff 0) := by
  rw [WittVector.add_coeff, witt_add_one_formula, WittVector.peval, map_sub, map_add,
    map_witt_carry]
  simp

private lemma witt_eq_teichmuller_add_verschiebung (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (x : WittVector p R) :
    x = WittVector.teichmuller p (x.coeff 0) +
      WittVector.verschiebung (WittVector.mk p fun n => x.coeff (n + 1)) := by
  have hdisj : ∀ n, (WittVector.teichmuller p (x.coeff 0)).coeff n = 0 ∨
      (WittVector.verschiebung (WittVector.mk p fun n => x.coeff (n + 1))).coeff n = 0 := by
    intro n
    cases n with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ n => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ n.succ_pos)
  ext n
  rw [WittVector.coeff_add_of_disjoint n _ _ hdisj]
  cases n with
  | zero => simp [WittVector.teichmuller_coeff_zero, WittVector.verschiebung_coeff_zero]
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, WittVector.verschiebung_coeff_succ,
      WittVector.coeff_mk, zero_add]

private lemma coeff_one_add_verschiebung (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (x z : WittVector p R) :
    (x + WittVector.verschiebung z).coeff 1 = x.coeff 1 + z.coeff 0 := by
  rw [witt_constant_coeff_eval, WittVector.verschiebung_coeff_zero, binomial_correction_zero_right,
    ← WittVector.verschiebung_coeff_succ z 0, sub_zero]

private lemma coeff_one_add_mul_verschiebung (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (x k u : WittVector p R) (hu : u.coeff 0 = 0) :
    (x + k * WittVector.verschiebung u).coeff 1 = x.coeff 1 := by
  rw [mul_comm, ← WittVector.verschiebung_mul_frobenius, coeff_one_add_verschiebung,
    WittVector.mul_coeff_zero, hu, zero_mul, add_zero]

private lemma witt_mul_teichmuller_coeffs (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (a : WittVector p R) (c : R) :
    (a * WittVector.teichmuller p c).coeff 0 = a.coeff 0 * c ∧
      (a * WittVector.teichmuller p c).coeff 1 = a.coeff 1 * c ^ p := by
  refine ⟨by rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero], ?_⟩
  have ha := witt_eq_teichmuller_add_verschiebung p a
  calc (a * WittVector.teichmuller p c).coeff 1
      = (WittVector.teichmuller p (a.coeff 0 * c) + WittVector.verschiebung
          ((WittVector.mk p fun n => a.coeff (n + 1)) *
            WittVector.frobenius (WittVector.teichmuller p c))).coeff 1 := by
        rw [WittVector.verschiebung_mul_frobenius, map_mul, ← add_mul, ← ha]
    _ = a.coeff 1 * c ^ p := by
        rw [coeff_one_add_verschiebung, WittVector.teichmuller_coeff_pos p _ 1 one_pos,
          WittVector.mul_coeff_zero, WittVector.coeff_frobenius_charP,
          WittVector.teichmuller_coeff_zero, WittVector.coeff_mk, zero_add]

private lemma eval_coeff_zero_congr (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (h : Polynomial (WittVector p R)) {x y : WittVector p R} (hxy : x.coeff 0 = y.coeff 0) :
    (h.eval x).coeff 0 = (h.eval y).coeff 0 := by
  have key : ∀ z : WittVector p R,
      (h.eval z).coeff 0 = h.eval₂ (WittVector.constantCoeff (p := p) (R := R)) (z.coeff 0) := by
    intro z
    have := Polynomial.hom_eval₂ h (RingHom.id _) (WittVector.constantCoeff (p := p) (R := R)) z
    rw [RingHom.comp_id] at this
    exact this
  rw [key, key, hxy]

private lemma coeff_one_eval_eq_derivative_term_add (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    (h : Polynomial (WittVector p S)) (θ : WittVector p S) :
    (h.eval θ).coeff 1 = ((Polynomial.derivative h).eval θ).coeff 0 ^ p * θ.coeff 1 +
      (h.eval (WittVector.teichmuller p (θ.coeff 0))).coeff 1 := by
  have hθ := witt_eq_teichmuller_add_verschiebung p θ
  set t := WittVector.teichmuller p (θ.coeff 0) with ht
  set y := WittVector.mk p fun n => θ.coeff (n + 1) with hy
  obtain ⟨K, hK⟩ := Polynomial.binomExpansion h t (WittVector.verschiebung y)
  have hsq : WittVector.verschiebung y ^ 2 =
      WittVector.verschiebung (y * (y * (p : WittVector p S))) := by
    rw [sq, ← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung]
  have hu : (y * (y * (p : WittVector p S))).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, WittVector.mul_charP_coeff_zero, mul_zero]
  have exc_101 : t.coeff 0 = θ.coeff 0 := WittVector.teichmuller_coeff_zero p _
  calc (h.eval θ).coeff 1
      = (h.eval t + (Polynomial.derivative h).eval t * WittVector.verschiebung y +
          K * WittVector.verschiebung (y * (y * (p : WittVector p S)))).coeff 1 := by
        rw [← hsq, ← hK, ← hθ]
    _ = (h.eval t + WittVector.verschiebung
          (y * WittVector.frobenius ((Polynomial.derivative h).eval t))).coeff 1 := by
        rw [coeff_one_add_mul_verschiebung p _ _ _ hu, WittVector.verschiebung_mul_frobenius,
          mul_comm]
    _ = ((Polynomial.derivative h).eval θ).coeff 0 ^ p * θ.coeff 1 + (h.eval t).coeff 1 := by
        rw [coeff_one_add_verschiebung, WittVector.mul_coeff_zero,
          WittVector.coeff_frobenius_charP, eval_coeff_zero_congr p _ exc_101, hy,
          WittVector.coeff_mk, zero_add]
        ring

private lemma witt_coeff_zero_sum_range (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (w : ℕ → WittVector p R) (m : ℕ) :
    (∑ k ∈ Finset.range m, w k).coeff 0 = ∑ k ∈ Finset.range m, (w k).coeff 0 :=
  map_sum (WittVector.constantCoeff (p := p) (R := R)) w (Finset.range m)

private lemma witt_coeff_one_sum_range (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (w : ℕ → WittVector p R) (m : ℕ) :
    (∑ k ∈ Finset.range m, w k).coeff 1 = ∑ k ∈ Finset.range m, (w k).coeff 1 -
      ∑ k ∈ Finset.range m,
        prime_pair_expression p (∑ j ∈ Finset.range k, (w j).coeff 0) ((w k).coeff 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, witt_constant_coeff_eval, ih, witt_coeff_zero_sum_range, Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring

abbrev prime_coefficient_space (d : ℕ) := (Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit

def prime_coefficient_polynomial (d k : ℕ) : MvPolynomial (prime_coefficient_space d) ℤ :=
  if hk : k < d + 1 then X (Sum.inl (Sum.inl ⟨k, hk⟩)) * X (Sum.inr ()) ^ k else 0

def prime_coefficient_polynomial_1 (d p k : ℕ) : MvPolynomial (prime_coefficient_space d) ℤ :=
  if hk : k < d + 1 then X (Sum.inl (Sum.inr ⟨k, hk⟩)) * X (Sum.inr ()) ^ (p * k) else 0

def prime_coefficient_polynomial_2 (d p : ℕ) : MvPolynomial (prime_coefficient_space d) ℤ :=
  ∑ k ∈ Finset.range (d + 1), prime_coefficient_polynomial_1 d p k -
    ∑ k ∈ Finset.range (d + 1),
      prime_pair_expression p (∑ j ∈ Finset.range k, prime_coefficient_polynomial d j) (prime_coefficient_polynomial d k)

def prime_local_pole_data (d p : ℕ) : prime_coefficient_space d → ℕ :=
  Sum.elim (Sum.elim (fun k : Fin (d + 1) => d - (k : ℕ))
    (fun k : Fin (d + 1) => p * (d - (k : ℕ)))) fun _ => 1

def prime_coefficient_weight (d : ℕ) : prime_coefficient_space d → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) fun _ => 0

private lemma weighted_homogeneous_witt_carry (p : ℕ) {σ : Type*} {w : σ → ℕ}
    {a b : MvPolynomial σ ℤ} {n : ℕ} (ha : IsWeightedHomogeneous w a n)
    (hb : IsWeightedHomogeneous w b n) :
    IsWeightedHomogeneous w (prime_pair_expression p a b) (p * n) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i + 1 ≤ p := by rw [Finset.mem_range] at hi; omega
  have hc := isWeightedHomogeneous_C w ((p.choose (i + 1) / p : ℕ) : ℤ)
  rw [map_natCast] at hc
  convert (hc.mul (ha.pow (i + 1))).mul (hb.pow (p - (i + 1))) using 1
  rw [smul_eq_mul, smul_eq_mul, zero_add, ← add_mul, Nat.add_sub_cancel' hi']

private lemma homogeneous_and_weighted_homogeneous (d p k : ℕ) :
    IsWeightedHomogeneous (prime_local_pole_data d p) (prime_coefficient_polynomial d k) d ∧
      IsWeightedHomogeneous (prime_coefficient_weight d) (prime_coefficient_polynomial d k) 0 := by
  unfold prime_coefficient_polynomial
  split_ifs with hk
  · constructor
    · convert (isWeightedHomogeneous_X ℤ (prime_local_pole_data d p) _).mul
        ((isWeightedHomogeneous_X ℤ (prime_local_pole_data d p) (Sum.inr ())).pow k) using 1
      simp only [prime_local_pole_data, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_one]
      omega
    · convert (isWeightedHomogeneous_X ℤ (prime_coefficient_weight d) _).mul
        ((isWeightedHomogeneous_X ℤ (prime_coefficient_weight d) (Sum.inr ())).pow k) using 1
      simp [prime_coefficient_weight]
  · exact ⟨isWeightedHomogeneous_zero _ _ _, isWeightedHomogeneous_zero _ _ _⟩

private lemma weighted_homogeneous_witt_coordinates (d p k : ℕ) :
    IsWeightedHomogeneous (prime_local_pole_data d p) (prime_coefficient_polynomial_1 d p k) (p * d) ∧
      IsWeightedHomogeneous (prime_coefficient_weight d) (prime_coefficient_polynomial_1 d p k) 1 := by
  unfold prime_coefficient_polynomial_1
  split_ifs with hk
  · constructor
    · convert (isWeightedHomogeneous_X ℤ (prime_local_pole_data d p) _).mul
        ((isWeightedHomogeneous_X ℤ (prime_local_pole_data d p) (Sum.inr ())).pow (p * k)) using 1
      simp only [prime_local_pole_data, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_one]
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    · convert (isWeightedHomogeneous_X ℤ (prime_coefficient_weight d) _).mul
        ((isWeightedHomogeneous_X ℤ (prime_coefficient_weight d) (Sum.inr ())).pow (p * k)) using 1
      simp [prime_coefficient_weight]
  · exact ⟨isWeightedHomogeneous_zero _ _ _, isWeightedHomogeneous_zero _ _ _⟩

private lemma weighted_homogeneous_sum_carry (d p : ℕ) :
    IsWeightedHomogeneous (prime_local_pole_data d p) (∑ k ∈ Finset.range (d + 1),
      prime_pair_expression p (∑ j ∈ Finset.range k, prime_coefficient_polynomial d j) (prime_coefficient_polynomial d k)) (p * d) ∧
    IsWeightedHomogeneous (prime_coefficient_weight d) (∑ k ∈ Finset.range (d + 1),
      prime_pair_expression p (∑ j ∈ Finset.range k, prime_coefficient_polynomial d j) (prime_coefficient_polynomial d k)) 0 := by
  constructor
  · exact IsWeightedHomogeneous.sum _ _ _ fun k _ => weighted_homogeneous_witt_carry p
      (IsWeightedHomogeneous.sum _ _ _ fun j _ => (homogeneous_and_weighted_homogeneous d p j).1)
      (homogeneous_and_weighted_homogeneous d p k).1
  · have h := IsWeightedHomogeneous.sum (Finset.range (d + 1))
      (fun k => prime_pair_expression p (∑ j ∈ Finset.range k, prime_coefficient_polynomial d j) (prime_coefficient_polynomial d k)) (p * 0)
      fun k _ => weighted_homogeneous_witt_carry p
        (IsWeightedHomogeneous.sum (Finset.range k) (prime_coefficient_polynomial d) 0
          fun j _ => (homogeneous_and_weighted_homogeneous d p j).2)
        (homogeneous_and_weighted_homogeneous d p k).2
    rwa [mul_zero] at h

private lemma witt_polynomial_weighted_homogeneous (d p : ℕ) :
    IsWeightedHomogeneous (prime_local_pole_data d p) (prime_coefficient_polynomial_2 d p) (p * d) :=
  (IsWeightedHomogeneous.sum _ _ _ fun k _ => (weighted_homogeneous_witt_coordinates d p k).1).sub
    (weighted_homogeneous_sum_carry d p).1

private lemma witt_support_linear_in_second_block (d p : ℕ) :
    ∀ m ∈ (prime_coefficient_polynomial_2 d p).support, ∑ k : Fin (d + 1), m (Sum.inl (Sum.inr k)) ≤ 1 := by
  intro m hm
  have hw : Finsupp.weight (prime_coefficient_weight d) m = ∑ k : Fin (d + 1), m (Sum.inl (Sum.inr k)) := by
    simp [Finsupp.weight_eq_sum, prime_coefficient_weight, Fintype.sum_sum_type]
  have hA : IsWeightedHomogeneous (prime_coefficient_weight d)
      (∑ k ∈ Finset.range (d + 1), prime_coefficient_polynomial_1 d p k) 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun k _ => (weighted_homogeneous_witt_coordinates d p k).2
  rw [← hw]
  rw [MvPolynomial.mem_support_iff, prime_coefficient_polynomial_2, MvPolynomial.coeff_sub] at hm
  by_cases h1 : (∑ k ∈ Finset.range (d + 1), prime_coefficient_polynomial_1 d p k).coeff m = 0
  · rw [h1, zero_sub, neg_ne_zero] at hm
    rw [(weighted_homogeneous_sum_carry d p).2 hm]
    omega
  · rw [hA h1]

private lemma coeff_one_eval_teichmuller (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S]
    [CharP S p] (d : ℕ) (h : Polynomial (WittVector p S)) (hd : h.natDegree ≤ d) (r : S) :
    (h.eval (WittVector.teichmuller p r)).coeff 1 =
      aeval (Sum.elim (Sum.elim (fun k : Fin (d + 1) => (h.coeff k).coeff 0)
        (fun k : Fin (d + 1) => (h.coeff k).coeff 1)) fun _ => r) (prime_coefficient_polynomial_2 d p) := by
  set w : ℕ → WittVector p S := fun k => h.coeff k * WittVector.teichmuller p (r ^ k) with hw
  have hsum : h.eval (WittVector.teichmuller p r) = ∑ k ∈ Finset.range (d + 1), w k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    exact Finset.sum_congr rfl fun k _ => by simp only [hw, map_pow]
  have hei_109 : ∀ k < d + 1, (w k).coeff 0 = aeval (Sum.elim (Sum.elim
      (fun k : Fin (d + 1) => (h.coeff k).coeff 0) (fun k : Fin (d + 1) => (h.coeff k).coeff 1))
      fun _ => r) (prime_coefficient_polynomial d k) := by
    intro k hk
    simp only [prime_coefficient_polynomial, hk, ↓reduceDIte, hw, (witt_mul_teichmuller_coeffs p _ _).1]
    simp
  have h_loc_13721 : ∀ k < d + 1, (w k).coeff 1 = aeval (Sum.elim (Sum.elim
      (fun k : Fin (d + 1) => (h.coeff k).coeff 0) (fun k : Fin (d + 1) => (h.coeff k).coeff 1))
      fun _ => r) (prime_coefficient_polynomial_1 d p k) := by
    intro k hk
    simp only [prime_coefficient_polynomial_1, hk, ↓reduceDIte, hw, (witt_mul_teichmuller_coeffs p _ _).2]
    simp [← pow_mul, mul_comm]
  rw [hsum, witt_coeff_one_sum_range, prime_coefficient_polynomial_2, map_sub, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => h_loc_13721 k (Finset.mem_range.mp hk)
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [map_witt_carry, map_sum, hei_109 k hk']
    congr 1
    exact Finset.sum_congr rfl fun j hj => hei_109 j (by have := Finset.mem_range.mp hj; omega)

public theorem polynomial_family_criterion_2 : parameter_polynomial_condition_1 := by
  intro d p _
  refine ⟨prime_coefficient_polynomial_2 d p, witt_polynomial_weighted_homogeneous d p, witt_support_linear_in_second_block d p,
    fun S _ _ h θ hd => ?_⟩
  rw [coeff_one_eval_eq_derivative_term_add p h θ, coeff_one_eval_teichmuller p d h hd]

end w_arith.AbelianHeights_1
