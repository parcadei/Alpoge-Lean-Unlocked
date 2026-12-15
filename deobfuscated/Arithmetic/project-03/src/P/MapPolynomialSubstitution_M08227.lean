module
public import P.DyadicScaleBounds_M53251
import P.ExistsUniformTraceBound_M44118

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

private theorem weighted_homogeneous_congr_degree {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

private theorem weighted_homogeneous_of_zero {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

private theorem weighted_homogeneous_sum_2 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k)
    {n : ℕ} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
private theorem weighted_homogeneous_sub_1 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) :
    (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
private theorem weighted_homogeneous_neg {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
private theorem weighted_homogeneous_const_mul_2 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
private theorem weighted_homogeneous_map_1 {k' : Type*} [CommRing k'] (f : k →+* k')
    {φ : MvPolynomial (Fin 2) k} {n : ℕ} (h : φ.IsWeightedHomogeneous w n) :
    (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
private theorem weighted_homogeneous_pderiv_1 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
private theorem weighted_homogeneous_expand (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine weighted_homogeneous_sum_2 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights
private theorem binary_weight_eq (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (w_arith.Roth_1.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, w_arith.Roth_1.wt]
private theorem weighted_homogeneous_transform (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (bivariate_transform p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    weighted_homogeneous_sub_1 (weighted_homogeneous_expand p h) (by simpa using h.pow p)
  unfold bivariate_transform
  exact weighted_homogeneous_sum_2 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
private theorem weighted_homogeneous_kernel (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (mem_span_bounded_kernel_vectors a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (w_arith.Roth_1.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (w_arith.Roth_1.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [w_arith.Roth_1.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (w_arith.Roth_1.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (w_arith.Roth_1.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [w_arith.Roth_1.wt]
  rw [mem_span_bounded_kernel_vectors]
  exact weighted_homogeneous_sub_1 h1 h2
private theorem weighted_degree_balance (p a b : ℕ) (hb : 0 < b) :
    p • b + p * (a * b) = p • ((b - 1) • a) + p * (a + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  ring
private theorem weighted_indices_mod_div {a b m0 m1 n0 n1 : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (e : m0 * a + m1 * b = n0 * a + n1 * b) :
    m0 % b = n0 % b ∧ m1 + a * (m0 / b) = n1 + a * (n0 / b) := by
  have orbit_height : m0 % b = n0 % b := by
    have h1 : a * m0 % b = a * n0 % b := by
      have : (m0 * a + m1 * b) % b = (n0 * a + n1 * b) % b := by rw [e]
      rwa [mul_comm m0, mul_comm n0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hab) h1
  refine ⟨orbit_height, Nat.eq_of_mul_eq_mul_left hb ?_⟩
  have h1 := Nat.mod_add_div m0 b
  have h2 := Nat.mod_add_div n0 b
  rw [← h1, ← h2, orbit_height] at e
  nlinarith [e]
private theorem binary_monomial_eq_1 {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ) (c : R) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
private theorem weighted_homogeneous_zero_condition {K : Type*} [Field K] {a b N : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (z : Fin 2 → K) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) N) (hz : eval z f = 0) :
    C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a ∣ f := by
  set lam : K := z 0 ^ b / z 1 ^ a with homogeneous_pred
  have hza : z 1 ^ a ≠ 0 := pow_ne_zero _ h1
  have hl : C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a =
      C (z 1 ^ a) * (X 0 ^ b - C lam * X 1 ^ a : MvPolynomial (Fin 2) K) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, homogeneous_pred, mul_div_cancel₀ _ hza]
  rw [hl, (IsUnit.map C (Ne.isUnit hza)).mul_left_dvd]
  set h' : MvPolynomial (Fin 2) K := X 0 ^ b - C lam * X 1 ^ a with hh'
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · rw [eq_zero_of_rat_mul_integral]; exact dvd_zero _
  obtain ⟨m₀, hm₀⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => eq_zero_of_rat_mul_integral (support_eq_empty.1 h)
  let T : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    C (f.coeff m * lam ^ (m 0 / b)) * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b)))
  have hw : ∀ m ∈ f.support, m 0 * a + m 1 * b = m₀ 0 * a + m₀ 1 * b := fun m hm => by
    rw [← binary_weight_eq, ← binary_weight_eq, hf (mem_support_iff.1 hm), hf (mem_support_iff.1 hm₀)]
  have exists_square_parameter_configuration : ∀ m ∈ f.support, h' ∣ monomial m (f.coeff m) - T m := by
    intro m hm
    obtain ⟨e1, e2⟩ := weighted_indices_mod_div hb hab (hw m hm)
    have e : (X 0 ^ m 0 : MvPolynomial (Fin 2) K) = X 0 ^ (m 0 % b) * (X 0 ^ b) ^ (m 0 / b) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have key : monomial m (f.coeff m) - T m = C (f.coeff m) * X 0 ^ (m 0 % b) * X 1 ^ m 1 *
        ((X 0 ^ b) ^ (m 0 / b) - (C lam * X 1 ^ a) ^ (m 0 / b)) := by
      simp only [T, ← e1, ← e2]
      rw [binary_monomial_eq_1, e, map_mul, map_pow]
      ring
    rw [key]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  set κ : K := ∑ m ∈ f.support, f.coeff m * lam ^ (m 0 / b)
  have hsum : h' ∣ f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) := by
    have hT : C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) = ∑ m ∈ f.support, T m := by
      simp only [T, κ, map_sum, Finset.sum_mul]
    rw [show f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) =
        ∑ m ∈ f.support, (monomial m (f.coeff m) - T m) by
      rw [hT, Finset.sum_sub_distrib, support_sum_monomial_coeff]]
    exact Finset.dvd_sum exists_square_parameter_configuration
  have h_loc_9044 : eval z h' = 0 := by
    simp only [hh', map_sub, map_mul, map_pow, eval_X, eval_C, homogeneous_pred, div_mul_cancel₀ _ hza, sub_self]
  obtain ⟨t, ht⟩ := hsum
  have exi_115 := congrArg (eval z) ht
  simp only [map_sub, map_mul, map_pow, hz, h_loc_9044, zero_mul, zero_sub, neg_eq_zero, eval_C, eval_X] at exi_115
  have hκ : κ = 0 := by
    rcases mul_eq_zero.1 exi_115 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 h0
      · exact absurd (pow_eq_zero_iff'.1 h).1 h1
  rw [hκ, C_0, zero_mul, sub_zero] at ht
  exact ⟨t, ht⟩
private theorem dvd_of_dvd_variable_pow_mul {K : Type*} [Field K] {h y : MvPolynomial (Fin 2) K}
    (hX : ¬ X 0 ∣ h) : ∀ e : ℕ, h ∣ X 0 ^ e * y → h ∣ y
  | 0, hd => by simpa using hd
  | e + 1, ⟨t, ht⟩ => by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      have hq := Polynomial.prime_X (R := MvPolynomial (Fin 1) K)
      rw [← finSuccEquiv_X_zero (R := K) (n := 1)] at hq
      exact (MulEquiv.prime_iff (finSuccEquiv K 1).toMulEquiv).mp hq
    have h_loc_17015 : X 0 ∣ h * t := ⟨X 0 ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hp.dvd_or_dvd h_loc_17015).resolve_left hX
    refine dvd_of_dvd_variable_pow_mul hX e ⟨t', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination ht

private theorem affine_power_leading_coefficient {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (F : Polynomial R) (n : ℕ) (c : ℕ → R)
    (hF : F = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j) :
    u ^ F.natDegree * c 0 =
      ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * (-v) ^ k * u ^ (F.natDegree - k) := by
  have hφ : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  set φ := algebraMap R (FractionRing R)
  have hu' : φ u ≠ 0 := (map_ne_zero_iff _ hφ).2 hu
  set t : FractionRing R := -(φ v) / φ u with h_arg_10601
  have ht : t * φ u = -(φ v) := div_mul_cancel₀ _ hu'
  have hom : Polynomial.eval₂ φ t (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0 := by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_comm, ht]; ring
  have h1 : Polynomial.eval₂ φ t F = φ (c 0) := by
    rw [hF, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hom]
  have h2 : Polynomial.eval₂ φ t F = ∑ k ∈ Finset.range (F.natDegree + 1), φ (F.coeff k) * t ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  apply hφ
  rw [map_mul, map_pow, ← h1, h2, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ F.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have ten_101 : φ u ^ F.natDegree = φ u ^ (F.natDegree - k) * φ u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [map_mul, map_pow, map_neg]
  rw [ten_101, ← ht]
  ring

section h_arg_8080
variable {p : ℕ} [Fact p.Prime]

private theorem weight_shift_identity {a b E N mem_weight_of_fixed_of_mem_weight : ℕ} {u v : local_pair_relation p} {Q : auxiliary_coefficient_polynomial p} (hQ : auxiliary_degree_condition p a b E Q)
    (hu : u.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) mem_weight_of_fixed_of_mem_weight)
    (wed_100 : v.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (mem_weight_of_fixed_of_mem_weight + p * (a + b))) :
    (∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k)).IsWeightedHomogeneous
      (w_arith.Roth_1.wt a b) (E + N * mem_weight_of_fixed_of_mem_weight) := by
  refine weighted_homogeneous_sum_2 _ _ fun k hk => ?_
  have h_loc_21313 : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hE : p * (a + b) * k ≤ E
  swap
  · exact weighted_homogeneous_of_zero (by rw [(hQ k).2 (not_le.mp hE)]; simp) _
  refine weighted_homogeneous_congr_degree
    (((hQ k).1.mul ((weighted_homogeneous_neg wed_100).pow k)).mul (hu.pow (N - k))) ?_
  simp only [smul_eq_mul]
  have h1 : k * mem_weight_of_fixed_of_mem_weight ≤ N * mem_weight_of_fixed_of_mem_weight := Nat.mul_le_mul_right mem_weight_of_fixed_of_mem_weight h_loc_21313
  zify [hE, h_loc_21313, h1]
  ring
private theorem iterate_preserves_weighted_homogeneity {w : Fin 2 → ℕ} (n : ℕ) :
    ∀ {φ : local_pair_relation p} {e : ℕ}, φ.IsWeightedHomogeneous w e →
      ∃ e', ((⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[n] φ).IsWeightedHomogeneous w e' := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih =>
    intro φ e h
    rw [Function.iterate_succ_apply]
    exact ih (weighted_homogeneous_pderiv_1 h 0)
private theorem iterated_partial_derivative_congruence (h : local_pair_relation p) : ∀ (m : ℕ) (F : local_pair_relation p),
    h ∣ (⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[m] (h ^ m * F) -
      (m.factorial : local_pair_relation p) * pderiv 0 h ^ m * F
  | 0, F => by simp
  | m + 1, F => by
    have key : pderiv 0 (h ^ (m + 1) * F) =
        h ^ m * (((m + 1 : ℕ) : local_pair_relation p) * pderiv 0 h * F + h * pderiv 0 F) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, key]
    have ih := iterated_partial_derivative_congruence h m (((m + 1 : ℕ) : local_pair_relation p) * pderiv 0 h * F + h * pderiv 0 F)
    have e : (⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : local_pair_relation p) * pderiv 0 h * F + h * pderiv 0 F)) -
        ((m + 1).factorial : local_pair_relation p) * pderiv 0 h ^ (m + 1) * F =
        ((⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : local_pair_relation p) * pderiv 0 h * F + h * pderiv 0 F)) -
          (m.factorial : local_pair_relation p) * pderiv 0 h ^ m * (((m + 1 : ℕ) : local_pair_relation p) * pderiv 0 h * F + h * pderiv 0 F)) +
        h * ((m.factorial : local_pair_relation p) * pderiv 0 h ^ m * pderiv 0 F) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem auxiliary_transform_const (b : ℕ) (f : local_pair_relation p) : auxiliary_polynomial_transform_3 p b (Polynomial.C f) = Polynomial.C (pderiv 0 f) := by
  rw [auxiliary_polynomial_transform_3, Polynomial.sum_C_index (by simp), Polynomial.derivative_C, mul_zero, sub_zero,
    Polynomial.monomial_zero_left]
private theorem iterated_derivation_weight (b n : ℕ) (f : local_pair_relation p) :
    (auxiliary_polynomial_transform_3 p b)^[n] (Polynomial.C f) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, auxiliary_transform_const, ih]
private theorem iterate_transform_add (h_arg_6422 : polynomial_elimination_hypothesis_3) (b n : ℕ) (f g : auxiliary_coefficient_polynomial p) :
    (auxiliary_polynomial_transform_3 p b)^[n] (f + g) = (auxiliary_polynomial_transform_3 p b)^[n] f + (auxiliary_polynomial_transform_3 p b)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      (h_arg_6422 p 0 b 0 f g).2.2.2, ih]
private theorem exists_polynomial_division_identity (h_arg_6422 : polynomial_elimination_hypothesis_3) (b m : ℕ) (h r : local_pair_relation p) (om : auxiliary_coefficient_polynomial p)
    (hom : auxiliary_polynomial_transform_3 p b om = Polynomial.C (h ^ (p - 1) * r)) (hm : m + 1 ≤ p) (f : auxiliary_coefficient_polynomial p)
    (hf : ∃ A B : auxiliary_coefficient_polynomial p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) :
    ∃ A B : auxiliary_coefficient_polynomial p, auxiliary_polynomial_transform_3 p b f = Polynomial.C (h ^ m) * A + om * B := by
  obtain ⟨A, B, rfl⟩ := hf
  have hmul : ∀ f g : auxiliary_coefficient_polynomial p, auxiliary_polynomial_transform_3 p b (f * g) = auxiliary_polynomial_transform_3 p b f * g + f * auxiliary_polynomial_transform_3 p b g :=
    fun f g => (h_arg_6422 p 0 b 0 f g).2.2.1
  have log_height_add_le_of_finrank_le : ∀ f g : auxiliary_coefficient_polynomial p, auxiliary_polynomial_transform_3 p b (f + g) = auxiliary_polynomial_transform_3 p b f + auxiliary_polynomial_transform_3 p b g :=
    fun f g => (h_arg_6422 p 0 b 0 f g).2.2.2
  obtain ⟨t, ht⟩ : ∃ t, p - 1 = m + t := ⟨p - 1 - m, by omega⟩
  refine ⟨Polynomial.C (((m + 1 : ℕ) : local_pair_relation p) * pderiv 0 h) * A + Polynomial.C h * auxiliary_polynomial_transform_3 p b A +
      Polynomial.C (h ^ t * r) * B, auxiliary_polynomial_transform_3 p b B, ?_⟩
  rw [log_height_add_le_of_finrank_le, hmul, hmul, auxiliary_transform_const, hom, ht, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast, pow_add]
  ring
private theorem transform_ideal_bound (h_arg_6422 : polynomial_elimination_hypothesis_3) (b : ℕ) (h r : local_pair_relation p) (om : auxiliary_coefficient_polynomial p)
    (hom : auxiliary_polynomial_transform_3 p b om = Polynomial.C (h ^ (p - 1) * r)) (n : ℕ) :
    ∀ (m : ℕ), m + n ≤ p → ∀ f : auxiliary_coefficient_polynomial p, (∃ A B : auxiliary_coefficient_polynomial p, f = Polynomial.C (h ^ (m + n)) * A + om * B) →
      ∃ A B : auxiliary_coefficient_polynomial p, (auxiliary_polynomial_transform_3 p b)^[n] f = Polynomial.C (h ^ m) * A + om * B := by
  induction n with
  | zero => exact fun m _ f hf => hf
  | succ n ih =>
    intro m hmn f hf
    rw [Function.iterate_succ_apply]
    refine ih m (by omega) _ (exists_polynomial_division_identity h_arg_6422 b (m + n) h r om hom (by omega) f ?_)
    rwa [show m + n + 1 = m + (n + 1) by omega]
private theorem evaluation_of_ideal_membership (ε : auxiliary_coefficient_polynomial p →+* preserves_product_and_polynomial p) (z : Fin 2 → preserves_product_and_polynomial p) (h : local_pair_relation p) (om : auxiliary_coefficient_polynomial p)
    (h_le_8309 : ∀ f, ε (Polynomial.C f) = eval z f) (hh : eval z h = 0) (hom : ε om = 0) (m : ℕ) (f : auxiliary_coefficient_polynomial p)
    (hf : ∃ A B : auxiliary_coefficient_polynomial p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) : ε f = 0 := by
  obtain ⟨A, B, rfl⟩ := hf
  rw [map_add, map_mul, map_mul, h_le_8309, hom, map_pow, hh]
  simp
private theorem auxiliary_iterate_vanishing (h_arg_6422 : polynomial_elimination_hypothesis_3) (b : ℕ) (ε : auxiliary_coefficient_polynomial p →+* preserves_product_and_polynomial p) (z : Fin 2 → preserves_product_and_polynomial p)
    (h_le_8309 : ∀ f, ε (Polynomial.C f) = eval z f) :
    ∀ (m : ℕ) (c : local_pair_relation p) (Q : auxiliary_coefficient_polynomial p), (∀ j < m, ε ((auxiliary_polynomial_transform_3 p b)^[j] Q) = 0) →
      ε ((auxiliary_polynomial_transform_3 p b)^[m] (Polynomial.C c * Q)) = eval z c * ε ((auxiliary_polynomial_transform_3 p b)^[m] Q)
  | 0, c, Q, _ => by simp [h_le_8309]
  | m + 1, c, Q, hQ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (h_arg_6422 p 0 b 0 _ _).2.2.1, auxiliary_transform_const,
      iterate_transform_add h_arg_6422, map_add,
      auxiliary_iterate_vanishing h_arg_6422 b ε z h_le_8309 m _ Q (fun j hj => hQ j (by omega)),
      auxiliary_iterate_vanishing h_arg_6422 b ε z h_le_8309 m c (auxiliary_polynomial_transform_3 p b Q)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hQ (j + 1) (by omega)),
      hQ m (by omega), mul_zero, zero_add]

private theorem map_polynomial_substitution {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : Fin 2 → A)
    (Ψ : MvPolynomial (Fin 2) ℤ) : f (aeval g Ψ) = aeval (fun i => f (g i)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem int_cast_eval_eq_aeval_1 {B : Type*} [CommRing B] (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ((eval x Ψ : ℤ) : B) = aeval (fun i => (x i : B)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem witt_coefficient_eval_1 (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) (hj : j < 2) :
    ev (preserves_product_and_polynomial p) not_independent_of_single_generator (integer_witt_lift p (preserves_product_and_polynomial p) x) ((witt_polynomial_lift_3 p Ψ).coeff j) =
      ((eval x Ψ : ℤ) : WittVector p (preserves_product_and_polynomial p)).coeff j := by
  have h1 : ev (preserves_product_and_polynomial p) not_independent_of_single_generator (integer_witt_lift p (preserves_product_and_polynomial p) x) ((witt_polynomial_lift_3 p Ψ).coeff j) =
      (WittVector.map (ev (preserves_product_and_polynomial p) not_independent_of_single_generator (integer_witt_lift p (preserves_product_and_polynomial p) x) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator →+* preserves_product_and_polynomial p) (witt_polynomial_lift_3 p Ψ)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  have h2 : WittVector.truncate 2
      (WittVector.map (ev (preserves_product_and_polynomial p) not_independent_of_single_generator (integer_witt_lift p (preserves_product_and_polynomial p) x) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator →+* preserves_product_and_polynomial p) (witt_polynomial_lift_3 p Ψ)) =
      WittVector.truncate 2 ((eval x Ψ : ℤ) : WittVector p (preserves_product_and_polynomial p)) := by
    rw [witt_polynomial_lift_3, map_polynomial_substitution, int_cast_eval_eq_aeval_1, map_polynomial_substitution, map_polynomial_substitution]
    congr 2
    funext i
    exact truncate_eval_universal_witt (K := preserves_product_and_polynomial p) (dep := not_independent_of_single_generator) (integer_witt_lift p (preserves_product_and_polynomial p) x) i
  rw [h1, ← WittVector.coeff_truncate _ (⟨j, hj⟩ : Fin 2), h2, WittVector.coeff_truncate]

end h_arg_8080

theorem prime_bound_of_prime_condition (h_arg_3800 : mvpoly_elimination_condition) (h_arg_6159 : auxiliary_polynomial_condition) (h_arg_10062 : constant_coeff_eq_lo_condition) (h_arg_6422 : polynomial_elimination_hypothesis_3) (h_arg_1643 : auxiliary_degree_condition_2)
    (h_arg_13422 : weighted_form_condition) : polynomial_reduction_condition_39 := by
  intro p _ a b E i x Q ha hb hab h_lt_1110 hx hQ hip hind hnot
  have : CharP (preserves_product_and_polynomial p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective p
  have hp : p.Prime := Fact.out
  have h_le_7069 : (b : preserves_product_and_polynomial p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (preserves_product_and_polynomial p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have h_loc_17272 : ((x 0 : ℤ) : preserves_product_and_polynomial p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (preserves_product_and_polynomial p) p]
    exact fun h => hx (h.mul_right (x 1))
  have h_loc_21006 : ((x 1 : ℤ) : preserves_product_and_polynomial p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (preserves_product_and_polynomial p) p]
    exact fun h => hx (h.mul_left (x 0))
  have h_loc_11872 : local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) =
      C (((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : preserves_product_and_polynomial p) ^ b) * X 1 ^ a := by
    simp [local_pair_of_polynomial, mem_span_bounded_kernel_vectors]
  have hpd : pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) = C ((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) * X 0 ^ (b - 1) := by
    rw [h_loc_11872, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a ≠ 0 := mul_ne_zero h_le_7069 (pow_ne_zero _ h_loc_21006)
  have hX : ¬ (X 0 : local_pair_relation p) ∣ local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → preserves_product_and_polynomial p)) he
    rw [h_loc_11872] at h
    simp [zero_pow hb.ne', h_loc_17272] at h
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → preserves_product_and_polynomial p, z = fun j => ((x j : ℤ) : preserves_product_and_polynomial p) := ⟨_, rfl⟩
  have h_loc_13583 : local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) = C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a := by
    rw [h_loc_11872, hz]
  obtain ⟨ε, hε⟩ : ∃ ε : auxiliary_coefficient_polynomial p →+* preserves_product_and_polynomial p, ∀ f, aeval_mem_and_val_eq p a b x f = ε f :=
    ⟨(ev (preserves_product_and_polynomial p) not_independent_of_single_generator (integer_witt_lift p (preserves_product_and_polynomial p) x) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator →+* preserves_product_and_polynomial p).comp (exists_map_of_aeval_eq_zero_iff p a b), fun _ => rfl⟩
  have h_le_8309 : ∀ f, ε (Polynomial.C f) = eval z f := fun f => by
    rw [← hε, hz]; exact h_arg_3800 p a b x f
  have h_loc_9044 : eval z (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) = 0 := by
    rw [h_loc_13583]; simp only [map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have h_loc_12021 := weighted_homogeneous_kernel a b x
  have h_loc_10845 : eval x (mem_span_bounded_kernel_vectors a b x) = 0 := by
    simp only [mem_span_bounded_kernel_vectors, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have h_loc_2955 : ε (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)) = 0 := by
    rw [← hε]
    show ev (preserves_product_and_polynomial p) not_independent_of_single_generator (integer_witt_lift p (preserves_product_and_polynomial p) x) (exists_map_of_aeval_eq_zero_iff p a b (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x))) = 0
    rw [(h_arg_6159 p a b (a * b) (mem_span_bounded_kernel_vectors a b x) h_loc_12021).1]
    simp only [map_sub, map_mul, map_pow]
    rw [witt_coefficient_eval_1 x _ 1 (by norm_num), witt_coefficient_eval_1 x _ 0 (by norm_num), h_loc_10845]
    simp [hp.ne_zero]
  have h_loc_8318 : auxiliary_polynomial_transform_3 p b (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x)) = Polynomial.C (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ^ (p - 1) *
      -(C (b : preserves_product_and_polynomial p) * X 1 ^ p * pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)))) := by
    rw [(h_arg_1643 p a b 0 (mem_span_bounded_kernel_vectors a b x)).1, ← map_neg]
    congr 1
    ring
  obtain ⟨s, w, n, c, hs, hrel, height_ratio_le, heq⟩ := hind
  obtain ⟨g, hg⟩ := height_ratio_le 0
  have hg' : c 0 = local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ^ i * g := by simpa using hg
  have hsplit : Polynomial.C s * Q = Polynomial.C (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ^ i * g) +
      auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x) ^ j := by
    rw [heq, Finset.sum_range_succ', hg', Finset.mul_sum, add_comm, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have log_height_le_of_size_bound : eval z s ≠ 0 := by
    intro h0
    have hdvd : local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ∣ s := by
      rw [h_loc_13583]
      exact weighted_homogeneous_zero_condition hb hab z (by rw [hz]; exact h_loc_17272) (by rw [hz]; exact h_loc_21006) hs h0
    have hu := (hrel hdvd dvd_rfl).map (eval z)
    rw [h_loc_9044] at hu
    exact not_isUnit_zero hu
  have h_mem_816 : ∀ m < i, ε ((auxiliary_polynomial_transform_3 p b)^[m] (Polynomial.C s * Q)) = 0 := by
    intro m hm
    obtain ⟨A, B', hAB⟩ := transform_ideal_bound h_arg_6422 b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) _ _ h_loc_8318 m (i - m)
      (by omega) (Polynomial.C s * Q)
      ⟨Polynomial.C g, _, by rw [hsplit, show i - m + m = i by omega, map_mul]⟩
    refine evaluation_of_ideal_membership ε z _ _ h_le_8309 h_loc_9044 h_loc_2955 (i - m - 1) _ ⟨A, B', ?_⟩
    rw [hAB, show i - m - 1 + 1 = i - m by omega]
  have hei_109 : ∀ m < i, ε ((auxiliary_polynomial_transform_3 p b)^[m] Q) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m h_loc_18387 =>
      intro hm
      have h1 := auxiliary_iterate_vanishing h_arg_6422 b ε z h_le_8309 m s Q (fun j hj => h_loc_18387 j hj (by omega))
      rw [h_mem_816 m hm] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left log_height_le_of_size_bound
  have com_102 : ε ((auxiliary_polynomial_transform_3 p b)^[i] (Polynomial.C s * Q)) =
      eval z ((i.factorial : local_pair_relation p) * pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ i * g) := by
    rw [hsplit, iterate_transform_add h_arg_6422, map_add, iterated_derivation_weight, h_le_8309]
    have hB0 : ε ((auxiliary_polynomial_transform_3 p b)^[i] (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x) *
        ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x) ^ j)) = 0 := by
      obtain ⟨A, B', hAB⟩ := transform_ideal_bound h_arg_6422 b (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) _ _ h_loc_8318 i
        (p - i - 1 + 1) (by omega)
        (auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x) ^ j)
        ⟨0, _, by rw [mul_zero, zero_add]⟩
      exact evaluation_of_ideal_membership ε z _ _ h_le_8309 h_loc_9044 h_loc_2955 _ _ ⟨A, B', hAB⟩
    rw [hB0, add_zero]
    obtain ⟨t, ht⟩ := iterated_partial_derivative_congruence (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) i g
    rw [eq_add_of_sub_eq ht, map_add, map_mul, h_loc_9044, zero_mul, zero_add]
  have htop := auxiliary_iterate_vanishing h_arg_6422 b ε z h_le_8309 i s Q hei_109
  rw [hε]
  intro h0
  rw [h0, mul_zero, com_102] at htop
  obtain ⟨u, hu⟩ : ∃ u : local_pair_relation p, u = pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ p := ⟨_, rfl⟩
  obtain ⟨v, wed_100⟩ : ∃ v : local_pair_relation p, v = C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p (mem_span_bounded_kernel_vectors a b x) := ⟨_, rfl⟩
  have h_loc_18178 : auxiliary_coeff_poly p b (mem_span_bounded_kernel_vectors a b x) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    rw [hu, wed_100]; rfl
  have hu0 : u ≠ 0 := by
    rw [hu, hpd]
    exact pow_ne_zero _ (mul_ne_zero (fun h0 => hc (C_eq_zero.1 h0)) (pow_ne_zero _ (X_ne_zero _)))
  have huw : u.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (p • ((b - 1) • w_arith.Roth_1.wt a b 0)) := by
    rw [hu, hpd]
    exact (weighted_homogeneous_const_mul_2
      ((isWeightedHomogeneous_X (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) 0).pow (b - 1)) _).pow p
  have hvw : v.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (p • ((b - 1) • w_arith.Roth_1.wt a b 0) + p * (a + b)) := by
    rw [wed_100]
    refine weighted_homogeneous_congr_degree ((weighted_homogeneous_const_mul_2
      ((isWeightedHomogeneous_X (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) 1).pow p) _).mul
      (weighted_homogeneous_map_1 _ (weighted_homogeneous_transform p h_loc_12021))) ?_
    exact weighted_degree_balance p a b hb
  obtain ⟨N, hN⟩ : ∃ N, N = (Polynomial.C s * Q).natDegree := ⟨_, rfl⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := affine_power_leading_coefficient u v hu0 (Polynomial.C s * Q) n c (by rw [heq, h_loc_18178])
  rw [← hN] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hG : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
      local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ^ i * (u ^ N * g) := by
    have e1 : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C s * Q).coeff k * (-v) ^ k * u ^ (N - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
    rw [e1, ← parabolic_lie_automorphism_exp_of_nilpotent_ad, hg']
    ring
  have h_loc_2234 := hs.mul (weight_shift_identity (N := N) hQ huw hvw)
  rw [hG] at h_loc_2234
  obtain ⟨e', h_loc_4252⟩ := iterate_preserves_weighted_homogeneity i h_loc_2234
  obtain ⟨t, ht⟩ := iterated_partial_derivative_congruence (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) i (u ^ N * g)
  have h_loc_4150 : eval z ((⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[i]
      (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ^ i * (u ^ N * g))) = 0 := by
    rw [eq_add_of_sub_eq ht, map_add, map_mul, h_loc_9044, zero_mul, zero_add,
      show (i.factorial : local_pair_relation p) * pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ i * (u ^ N * g) =
        (i.factorial : local_pair_relation p) * pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ i * g * u ^ N by ring,
      map_mul, htop, zero_mul]
  have hF : local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ∣ (⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[i]
      (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ^ i * (u ^ N * g)) := by
    rw [h_loc_13583]
    rw [h_loc_13583] at h_loc_4150 h_loc_4252
    exact weighted_homogeneous_zero_condition hb hab z (by rw [hz]; exact h_loc_17272) (by rw [hz]; exact h_loc_21006) h_loc_4252 h_loc_4150
  have h_loc_3471 : local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ∣ (i.factorial : local_pair_relation p) * pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ i * (u ^ N * g) := by
    have := dvd_sub hF ⟨t, ht⟩
    rwa [sub_sub_cancel] at this
  have h_loc_8965 : (i.factorial : local_pair_relation p) * pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ i * (u ^ N * g) =
      X 0 ^ ((b - 1) * (i + p * N)) *
        (C ((i.factorial : preserves_product_and_polynomial p) * ((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) ^ (i + p * N)) * g) := by
    obtain ⟨k, hk⟩ : ∃ k, k = i + p * N := ⟨_, rfl⟩
    have e1 : pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ i * u ^ N =
        (C ((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) * X 0 ^ (b - 1)) ^ k := by
      rw [hu, hpd, ← pow_mul, ← pow_add, hk]
    have e2 : (C ((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) * X 0 ^ (b - 1) : local_pair_relation p) ^ k =
        C (((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) ^ k) * X 0 ^ ((b - 1) * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [← hk, map_mul, map_natCast]
    calc (i.factorial : local_pair_relation p) * pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ i * (u ^ N * g)
        = (i.factorial : local_pair_relation p) * (pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) ^ i * u ^ N) * g := by ring
      _ = (i.factorial : local_pair_relation p) * (C (((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) ^ k) * X 0 ^ ((b - 1) * k)) * g := by
        rw [e1, e2]
      _ = _ := by ring
  rw [h_loc_8965] at h_loc_3471
  have hfac : (i.factorial : preserves_product_and_polynomial p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (preserves_product_and_polynomial p) p, hp.dvd_factorial]
    omega
  have h_loc_20021 : local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) ∣ g := by
    have h1 := dvd_of_dvd_variable_pow_mul hX _ h_loc_3471
    exact (IsUnit.dvd_mul_left ((Ne.isUnit (mul_ne_zero hfac (pow_ne_zero _ hc))).map C)).1 h1
  apply hnot
  refine ⟨s, w, n, c, hs, hrel, fun j => ?_, heq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.mul_zero, Nat.sub_zero, pow_succ, hg']
    exact mul_dvd_mul_left _ h_loc_20021
  · have hpj : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    rw [show i + 1 - p * j = 0 by omega, pow_zero]
    exact one_dvd _

end w_arith.Roth_1.NaturalScalarFamilyCondition
