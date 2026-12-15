module
public import P.IsFractionFieldImage_M05035

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial

variable {σ : Type}

theorem finsupp_sum_exponents_mono {f g : σ →₀ ℕ} (h : f ≤ g) : (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

theorem exponent_le_sum_1 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := finsupp_sum_exponents_mono (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

theorem total_degree_monomial_le (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

theorem coefficient_height_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    coefficient_height P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem coefficient_height_add_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := by
  classical
  rw [coefficient_height_eq_sum_of_support_subset (support_add (p := P) (q := Q)),
    coefficient_height_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    coefficient_height_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem coefficient_height_neg (P : MvPolynomial σ ℤ) : coefficient_height (-P) = coefficient_height P := by
  simp [coefficient_height, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem coefficient_height_monomial_le (m : σ →₀ ℕ) (c : ℤ) : coefficient_height (monomial m c) = c.natAbs := by
  classical
  unfold coefficient_height
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem coefficient_height_zero : coefficient_height (0 : MvPolynomial σ ℤ) = 0 := by simp [coefficient_height]

theorem coefficient_height_one : coefficient_height (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coefficient_height_monomial_le]; rfl

theorem coefficient_height_sum_le_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_height (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coefficient_height (f j) := by
  classical
  refine Finset.induction_on s (by simp [coefficient_height_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coefficient_height_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coefficient_height_mul_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P * Q) ≤ coefficient_height P * coefficient_height Q := by
  calc coefficient_height (P * Q)
      = coefficient_height (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul]
    _ ≤ ∑ a ∈ P.support, coefficient_height (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        coefficient_height_sum_le_2 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (coefficient_height_sum_le_2 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => coefficient_height_monomial_le _ _))
    _ = coefficient_height P * coefficient_height Q := by
        unfold coefficient_height
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem coefficient_height_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : coefficient_height (P ^ k) ≤ coefficient_height P ^ k := by
  induction k with
  | zero => simp [coefficient_height_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coefficient_height_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_height (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coefficient_height (f j) := by
  classical
  refine Finset.induction_on s (by simp [coefficient_height_one]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem nat_le_pow_of_two_le {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    rw [pow_succ]
    have h1 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem monomial_substitution_degree_and_height {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, projective_point_field_condition X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      coefficient_height (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have height_bound_prod : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have exists_weighted_homogeneous_monic_relation : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [height_bound_prod, exists_weighted_homogeneous_monic_relation]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (coefficient_height_mul_le _ _).trans ?_
    rw [C_apply, coefficient_height_monomial_le]
    refine Nat.mul_le_mul_left _ ((coefficient_height_prod_le _ _).trans ?_)
    calc ∏ i ∈ m.support, coefficient_height (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (coefficient_height_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

theorem polynomial_growth_principle_1 : intermediate_field_integrality_2 := by
  intro σ X a b P P' hX
  have hX1 : 0 < X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hd, hn⟩ hab
    exact ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨hd, hn⟩
    exact ⟨by rw [totalDegree_neg]; exact hd, by rw [coefficient_height_neg]; exact hn⟩
  · rintro ⟨hd, hn⟩ ⟨hd', hn'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _)), ?_⟩
    refine (coefficient_height_add_le _ _).trans ?_
    have h1 : X ^ a ≤ X ^ max a b := Nat.pow_le_pow_right hX1 (le_max_left _ _)
    have h2 : X ^ b ≤ X ^ max a b := Nat.pow_le_pow_right hX1 (le_max_right _ _)
    rw [pow_succ]
    nlinarith
  · rintro ⟨hd, hn⟩ ⟨hd', hn'⟩
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hd hd'), ?_⟩
    rw [pow_add]
    exact (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul hn hn')
  · rintro i ⟨hd, hn⟩
    have hsum : pderiv i P = ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => pderiv_monomial
    rw [hsum]
    constructor
    · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (total_degree_monomial_le _ _).trans ((finsupp_sum_exponents_mono tsub_le_self).trans ?_)
      exact (le_totalDegree hm).trans (hd.trans (by omega))
    · refine (coefficient_height_sum_le_2 _ _).trans ?_
      calc ∑ m ∈ P.support, coefficient_height (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [coefficient_height_monomial_le, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _ ((exponent_le_sum_1 m i).trans ((le_totalDegree hm).trans hd))
        _ = coefficient_height P * b := by rw [coefficient_height, Finset.sum_mul]
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (nat_le_pow_of_two_le hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · intro τ Q ⟨hd, hn⟩ hQ
    have hsum : aeval Q P = ∑ m ∈ P.support, aeval Q (monomial m (P.coeff m)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
    have hm : ∀ m ∈ P.support, b * (m.sum fun _ e => e) ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [hsum]
    constructor
    · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hmem => ?_)
      exact ((monomial_substitution_degree_and_height Q hQ m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
    · refine (coefficient_height_sum_le_2 _ _).trans ?_
      calc ∑ m ∈ P.support, coefficient_height (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hmem => (monomial_substitution_degree_and_height Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (hm m hmem)))
        _ = coefficient_height P * X ^ (a * b) := by rw [coefficient_height, Finset.sum_mul]
        _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hn
        _ = X ^ (a + a * b) := by rw [pow_add]

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
