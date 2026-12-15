module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem int_cast_pow_char {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

private theorem nat_cast_pow_char {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := int_cast_pow_char (p := p) (R := R) (n : ℤ)
  simpa using h

private theorem local_pair_weighted_homogeneous {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (local_pair_of_polynomial p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [local_pair_of_polynomial, coeff_map, h0]

private theorem weighted_homogeneous_pderiv {w : Fin 2 → ℕ} {φ : local_pair_relation p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homogeneous_C_mul {w : Fin 2 → ℕ} {φ : local_pair_relation p} {δ : ℕ} (c : preserves_product_and_polynomial p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem pair_relation_weighted_homogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (polynomial_pair_relation p l m Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w := by
  have h0 := weighted_homogeneous_pderiv (local_pair_weighted_homogeneous (p := p) hΦ) 0
  have h1 := weighted_homogeneous_pderiv (local_pair_weighted_homogeneous (p := p) hΦ) 1
  have e0 : w_arith.Roth_1.wt a b 0 = a := rfl
  have e1 : w_arith.Roth_1.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (weighted_homogeneous_C_mul _ h0).add (weighted_homogeneous_C_mul _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : polynomial_pair_relation p 0 m Φ = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * pderiv 1 (local_pair_of_polynomial p Φ) := by simp [polynomial_pair_relation]
      rw [this]
      exact weighted_homogeneous_C_mul _ h1
    · refine ⟨δ - a, ?_⟩
      have : polynomial_pair_relation p l 0 Φ = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * pderiv 0 (local_pair_of_polynomial p Φ) := by simp [polynomial_pair_relation]
      rw [this]
      exact weighted_homogeneous_C_mul _ h0

private theorem local_pair_derivative_formula (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    polynomial_pair_relation p l m Φ ^ p = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * pderiv 0 (local_pair_of_polynomial p Φ) ^ p +
      C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * pderiv 1 (local_pair_of_polynomial p Φ) ^ p := by
  haveI : CharP (preserves_product_and_polynomial p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective p
  haveI : CharP (local_pair_relation p) p := charP_of_injective_algebraMap (algebraMap (preserves_product_and_polynomial p) (local_pair_relation p)).injective p
  rw [polynomial_pair_relation, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (preserves_product_and_polynomial p)),
    ← map_pow (algebraMap (ZMod p) (preserves_product_and_polynomial p)), ZMod.pow_card, ZMod.pow_card]

private theorem block_matrix_derivative_identity {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ) :
    (a : local_pair_relation p) * X 0 ^ p * pderiv 0 (local_pair_of_polynomial p Φ) ^ p + (b : local_pair_relation p) * X 1 ^ p * pderiv 1 (local_pair_of_polynomial p Φ) ^ p =
      (δ : local_pair_relation p) * local_pair_of_polynomial p Φ ^ p := by
  haveI : CharP (preserves_product_and_polynomial p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective p
  haveI : CharP (local_pair_relation p) p := charP_of_injective_algebraMap (algebraMap (preserves_product_and_polynomial p) (local_pair_relation p)).injective p
  have h := (local_pair_weighted_homogeneous (p := p) hΦ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, w_arith.Roth_1.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, nat_cast_pow_char] at h2
  linear_combination h2

private theorem residue_polynomial_expansion (a b : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    residue_auxiliary_polynomial_1 p a b l m Φ = Polynomial.C (polynomial_pair_relation p l m Φ ^ p) * Polynomial.X +
      Polynomial.C (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Φ) -
        C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Φ)) := by
  rw [local_pair_derivative_formula, residue_auxiliary_polynomial_1, auxiliary_coeff_poly, auxiliary_polynomial_coefficient]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

private theorem pair_relation_frobenius {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ) (l m l' m' : ZMod p) :
    Polynomial.C (polynomial_pair_relation p l m Φ ^ p) * residue_auxiliary_polynomial_1 p a b l' m' Φ = Polynomial.C (polynomial_pair_relation p l' m' Φ ^ p) * residue_auxiliary_polynomial_1 p a b l m Φ +
      Polynomial.C (local_pair_of_polynomial p Φ ^ p * (local_relation_of_bivariate p Φ * (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l') * C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) -
        C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m')) * (δ : local_pair_relation p))) := by
  have E := block_matrix_derivative_identity (p := p) hΦ
  have hR : polynomial_pair_relation p l m Φ ^ p * (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l') * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Φ) -
        C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m') * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Φ)) =
      polynomial_pair_relation p l' m' Φ ^ p * (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Φ) -
        C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Φ)) +
      local_pair_of_polynomial p Φ ^ p * (local_relation_of_bivariate p Φ * (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l') * C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) -
        C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m')) * (δ : local_pair_relation p)) := by
    rw [local_pair_derivative_formula, local_pair_derivative_formula]
    simp only [map_natCast]
    linear_combination (local_relation_of_bivariate p Φ * (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l') * C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) -
        C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m'))) * E
  rw [residue_polynomial_expansion a b l m, residue_polynomial_expansion a b l' m']
  have hC := congrArg (Polynomial.C : local_pair_relation p → auxiliary_coefficient_polynomial p) hR
  simp only [map_mul, map_add, map_sub] at hC ⊢
  linear_combination hC

private theorem auxiliary_linear_relation {a b r w' : ℕ} {h u u' t : local_pair_relation p} {om mem_domain_of_image_mem Q : auxiliary_coefficient_polynomial p}
    (hu' : u'.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w') (hrel : IsRelPrime u' h)
    (heq : Polynomial.C u * mem_domain_of_image_mem = Polynomial.C u' * om + Polynomial.C (h ^ p * t))
    (hQ : auxiliary_polynomial_relation p a b h om r Q) : auxiliary_polynomial_relation p a b h mem_domain_of_image_mem r Q := by
  haveI : DecompositionMonoid (local_pair_relation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (local_pair_relation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (local_pair_relation p); exact inferInstance)
  obtain ⟨s, w, n, c, hs, h_loc_20222, hdvd, h_le_313⟩ := hQ
  obtain ⟨y, hy⟩ : ∃ y : local_pair_relation p, y = -(h ^ p * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → local_pair_relation p, ∀ j i, d j i = u ^ i * y ^ (j - i) * (j.choose i : local_pair_relation p) :=
    ⟨_, fun _ _ => rfl⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ j ∈ Finset.range (n + 1), (Polynomial.C u' * om) ^ j =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * mem_domain_of_image_mem ^ i := by
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.1 hj
    have e1 : Polynomial.C u' * om = Polynomial.C u * mem_domain_of_image_mem + Polynomial.C y := by
      rw [heq, hy, map_neg]
      ring
    rw [e1]
    calc (Polynomial.C u * mem_domain_of_image_mem + Polynomial.C y) ^ j
        = ∑ i ∈ Finset.range (j + 1), (Polynomial.C u * mem_domain_of_image_mem) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : auxiliary_coefficient_polynomial p) := add_pow _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.C u * mem_domain_of_image_mem) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : auxiliary_coefficient_polynomial p) := by
          apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
          intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      _ = ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * mem_domain_of_image_mem ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hd, map_mul, map_pow, map_natCast]
          ring
  refine ⟨u' ^ n * s, n • w' + w, n, fun i => ∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i,
    (hu'.pow n).mul hs, hrel.pow_left.mul_left h_loc_20222, ?_, ?_⟩
  · intro i
    apply Finset.dvd_sum
    intro j _
    by_cases hij : i ≤ j
    · have hpy : y ^ (j - i) = h ^ (p * (j - i)) * (-t) ^ (j - i) := by
        rw [hy, ← mul_neg, mul_pow, pow_mul]
      have hle : r - p * i ≤ (r - p * j) + p * (j - i) := by
        have e : p * (j - i) + p * i = p * j := by rw [← mul_add, Nat.sub_add_cancel hij]
        omega
      refine (pow_dvd_pow h hle).trans ?_
      rw [pow_add]
      have e2 : c j * u' ^ (n - j) * d j i =
          c j * h ^ (p * (j - i)) * (u' ^ (n - j) * u ^ i * (-t) ^ (j - i) * (j.choose i : local_pair_relation p)) := by
        rw [hd, hpy]
        ring
      rw [e2]
      exact (mul_dvd_mul (hdvd j) (dvd_refl _)).mul_right _
    · have spe_100 : (j.choose i : local_pair_relation p) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hd, spe_100, mul_zero, mul_zero]
      exact dvd_zero _
  · calc Polynomial.C (u' ^ n * s) * Q = Polynomial.C (u' ^ n) * (Polynomial.C s * Q) := by
          rw [map_mul]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j * u' ^ (n - j)) * (Polynomial.C u' * om) ^ j := by
          rw [h_le_313, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have finite_prime_condition_of_max_valuation_diff : u' ^ n = u' ^ (n - j) * u' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
          rw [finite_prime_condition_of_max_valuation_diff]
          simp only [map_mul, map_pow, mul_pow]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (c j * u' ^ (n - j) * d j i) * mem_domain_of_image_mem ^ i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [parabolic_lie_automorphism_exp_of_nilpotent_ad j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul Polynomial.C (c j * u' ^ (n - j)) (d j i)]
          ring
      _ = ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i) * mem_domain_of_image_mem ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]

theorem multivariate_degree_estimate : auxiliary_relation_change_of_residues := by
  intro p _ a b δ r Φ l m l' m' Q hD _ _ _ _ h_loc_22248 hab' hQ
  obtain ⟨w', hw'⟩ := pair_relation_weighted_homogeneous (p := p) hD.iso hab'
  exact auxiliary_linear_relation (hw'.pow p) h_loc_22248.pow_left (pair_relation_frobenius hD.iso l m l' m') hQ

end w_arith.Roth_1.NaturalScalarFamilyCondition
