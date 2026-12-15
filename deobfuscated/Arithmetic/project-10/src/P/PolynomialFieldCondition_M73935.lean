module
public import P.IsEtalePolynomialPresentation_M20256

namespace Corollaries_1

open Polynomial

variable {k : Type} [Field k]

private noncomputable def cleared_rational_substitution (m : ℕ) (P N D : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (m + 1), C (P.coeff i) * N ^ i * D ^ (m - i)

private lemma aeval_homogenized_polynomial {L : Type} [CommRing L] [Algebra k L] (m : ℕ) (P N D : k[X])
    (z : L) : aeval z (cleared_rational_substitution m P N D) =
      ∑ i ∈ Finset.range (m + 1),
        algebraMap k L (P.coeff i) * aeval z N ^ i * aeval z D ^ (m - i) := by
  simp [cleared_rational_substitution, map_sum]

private lemma homogeneous_sum_eq_mul_aeval {L : Type} [Field L] [Algebra k L] {m : ℕ} {P : k[X]}
    (hP : P.natDegree ≤ m) (x : L) {y : L} (hy : y ≠ 0) :
    ∑ i ∈ Finset.range (m + 1), algebraMap k L (P.coeff i) * x ^ i * y ^ (m - i) =
      y ^ m * aeval (x / y) P := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, div_pow, ← pow_mul_pow_sub y hi']
  field_simp

private lemma homogeneous_sum_at_zero {L : Type} [CommRing L] [Algebra k L] (m : ℕ) (P : k[X]) (x : L) :
    ∑ i ∈ Finset.range (m + 1), algebraMap k L (P.coeff i) * x ^ i * (0 : L) ^ (m - i) =
      algebraMap k L (P.coeff m) * x ^ m := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)), mul_zero]

private lemma max_degree_coeff_ne_zero {P Q : k[X]} (h : IsCoprime P Q)
    (hle : Q.natDegree ≤ P.natDegree) :
    P.coeff (max P.natDegree Q.natDegree) ≠ 0 ∨ Q.coeff (max P.natDegree Q.natDegree) ≠ 0 := by
  rw [max_eq_left hle]
  by_cases hP : P = 0
  · subst hP
    have hQ : IsUnit Q := isCoprime_zero_left.mp h
    right
    have h0 : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit hQ
    rw [natDegree_zero, ← h0]
    exact leadingCoeff_ne_zero.mpr hQ.ne_zero
  · exact Or.inl (leadingCoeff_ne_zero.mpr hP)

private lemma coeff_max_degree_ne_zero_of_coprime {P Q : k[X]} (h : IsCoprime P Q) :
    P.coeff (max P.natDegree Q.natDegree) ≠ 0 ∨ Q.coeff (max P.natDegree Q.natDegree) ≠ 0 := by
  rcases le_total Q.natDegree P.natDegree with hle | hle
  · exact max_degree_coeff_ne_zero h hle
  · rw [max_comm]
    exact (max_degree_coeff_ne_zero h.symm hle).symm

private lemma homogeneous_eval_sum {L : Type} [Field L] [Algebra k L] {P Q : k[X]}
    (h : IsCoprime P Q) {x y : L} (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∑ i ∈ Finset.range (max P.natDegree Q.natDegree + 1),
        algebraMap k L (P.coeff i) * x ^ i * y ^ (max P.natDegree Q.natDegree - i) ≠ 0 ∨
      ∑ i ∈ Finset.range (max P.natDegree Q.natDegree + 1),
        algebraMap k L (Q.coeff i) * x ^ i * y ^ (max P.natDegree Q.natDegree - i) ≠ 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    rw [homogeneous_sum_at_zero, homogeneous_sum_at_zero]
    rcases coeff_max_degree_ne_zero_of_coprime h with hc | hc
    · exact Or.inl (mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero _ hx))
    · exact Or.inr (mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero _ hx))
  · rw [homogeneous_sum_eq_mul_aeval (le_max_left _ _) x hy,
      homogeneous_sum_eq_mul_aeval (le_max_right _ _) x hy]
    rcases aeval_ne_zero_of_isCoprime h (x / y) with hc | hc
    · exact Or.inl (mul_ne_zero (pow_ne_zero _ hy) hc)
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hy) hc)

private lemma nat_degree_homogeneous_subst_le {m n : ℕ} (P : k[X]) {N D : k[X]}
    (hN : N.natDegree ≤ n) (hD : D.natDegree ≤ n) : (cleared_rational_substitution m P N D).natDegree ≤ m * n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (P.coeff i) * N ^ i * D ^ (m - i)).natDegree
      ≤ (C (P.coeff i) * N ^ i).natDegree + (D ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ i * n + (m - i) * n :=
        add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le i hN))
          (natDegree_pow_le_of_le _ hD)
    _ = m * n := by rw [← add_mul, Nat.add_sub_cancel' hi']

private lemma coeff_homogeneous_subst {m n : ℕ} (P : k[X]) {N D : k[X]} (hN : N.natDegree ≤ n)
    (hD : D.natDegree ≤ n) : (cleared_rational_substitution m P N D).coeff (m * n) =
      ∑ i ∈ Finset.range (m + 1), algebraMap k k (P.coeff i) * N.coeff n ^ i *
        D.coeff n ^ (m - i) := by
  rw [cleared_rational_substitution, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hmn : m * n = i * n + (m - i) * n := by rw [← add_mul, Nat.add_sub_cancel' hi']
  rw [mul_assoc, coeff_C_mul, hmn,
    coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le i hN) (natDegree_pow_le_of_le _ hD),
    coeff_pow_of_natDegree_le hN, coeff_pow_of_natDegree_le hD, Algebra.algebraMap_self,
    RingHom.id_apply, mul_assoc]

private lemma polynomial_cross_product_of_proportional_eval {K : Type} [Field K] [Algebra k K] {ξ u v : K}
    (hξ : Transcendental k ξ) {P Q P' Q' : k[X]} (h₁ : IsCoprime P Q) (h₂ : IsCoprime P' Q')
    (huv : u ≠ 0 ∨ v ≠ 0) (h : u * aeval ξ Q = v * aeval ξ P)
    (h' : u * aeval ξ Q' = v * aeval ξ P') :
    max P.natDegree Q.natDegree = max P'.natDegree Q'.natDegree := by
  have exists_mvpolynomial_of_bivariate : P * Q' = P' * Q := by
    have h0 : aeval ξ (P * Q' - P' * Q) = 0 := by
      rw [map_sub, map_mul, map_mul]
      rcases huv with hu | wed_100
      · apply mul_left_cancel₀ hu
        linear_combination (aeval ξ P) * h' - (aeval ξ P') * h
      · apply mul_left_cancel₀ wed_100
        linear_combination -(aeval ξ Q') * h + (aeval ξ Q) * h'
    exact sub_eq_zero.mp (transcendental_iff.mp hξ _ h0)
  have d₁ : P ∣ P' := h₁.dvd_of_dvd_mul_right (Dvd.intro _ exists_mvpolynomial_of_bivariate)
  have d₂ : P' ∣ P := h₂.dvd_of_dvd_mul_right (Dvd.intro _ exists_mvpolynomial_of_bivariate.symm)
  have d₃ : Q ∣ Q' := h₁.symm.dvd_of_dvd_mul_right
    (Dvd.intro_left P' (by rw [mul_comm Q' P, exists_mvpolynomial_of_bivariate]))
  have h_le_4040 : Q' ∣ Q := h₂.symm.dvd_of_dvd_mul_right
    (Dvd.intro_left P (by rw [exists_mvpolynomial_of_bivariate, mul_comm]))
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd d₁ d₂)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd d₃ h_le_4040))]

public theorem polynomial_field_condition_9 : curve_polynomial_condition := by
  intro k K _ _ _ ξ η u v N D N₁ D₁ N₂ D₂ hξ h_loc_9999 h_arg_2839 h_arg_12675 huv hη hu₁ hu₂
  have hN : N.natDegree ≤ max N.natDegree D.natDegree := le_max_left _ _
  have hD : D.natDegree ≤ max N.natDegree D.natDegree := le_max_right _ _
  set m := max N₁.natDegree D₁.natDegree
  set n := max N.natDegree D.natDegree
  have hcop : IsCoprime (cleared_rational_substitution m N₁ N D) (cleared_rational_substitution m D₁ N D) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := k) (K := AlgebraicClosure k) _ _).mpr
      fun z => ?_
    rw [aeval_homogenized_polynomial, aeval_homogenized_polynomial]
    exact homogeneous_eval_sum h_arg_2839 (aeval_ne_zero_of_isCoprime h_loc_9999 z)
  have exists_weighted_homogeneous_monic_relation : max (cleared_rational_substitution m N₁ N D).natDegree (cleared_rational_substitution m D₁ N D).natDegree =
      m * n := by
    refine le_antisymm (max_le (nat_degree_homogeneous_subst_le _ hN hD)
      (nat_degree_homogeneous_subst_le _ hN hD)) ?_
    have key := homogeneous_eval_sum (L := k) h_arg_2839 (coeff_max_degree_ne_zero_of_coprime h_loc_9999)
    rw [← coeff_homogeneous_subst _ hN hD, ← coeff_homogeneous_subst _ hN hD] at key
    rcases key with hc | hc
    · exact le_max_of_le_left (le_natDegree_of_ne_zero hc)
    · exact le_max_of_le_right (le_natDegree_of_ne_zero hc)
  have h_ne_zero_305 : aeval ξ D ≠ 0 := by
    intro h0
    have hD0 : D = 0 := transcendental_iff.mp hξ D h0
    have lie_103 : N = 0 := transcendental_iff.mp hξ N (by rw [← hη, h0, mul_zero])
    rw [hD0, lie_103] at h_loc_9999
    exact not_isCoprime_zero_zero h_loc_9999
  have h_loc_6097 : η = aeval ξ N / aeval ξ D := (eq_div_iff h_ne_zero_305).mpr hη
  have exi_115 : ∀ P : k[X], P.natDegree ≤ m →
      aeval ξ (cleared_rational_substitution m P N D) = aeval ξ D ^ m * aeval η P := by
    intro P hP
    rw [aeval_homogenized_polynomial, homogeneous_sum_eq_mul_aeval hP _ h_ne_zero_305, h_loc_6097]
  have hu' : u * aeval ξ (cleared_rational_substitution m D₁ N D) = v * aeval ξ (cleared_rational_substitution m N₁ N D) := by
    rw [exi_115 D₁ (le_max_right _ _), exi_115 N₁ (le_max_left _ _)]
    linear_combination (aeval ξ D ^ m) * hu₁
  rw [polynomial_cross_product_of_proportional_eval hξ h_arg_12675 hcop huv hu₂ hu', exists_weighted_homogeneous_monic_relation]

end Corollaries_1
