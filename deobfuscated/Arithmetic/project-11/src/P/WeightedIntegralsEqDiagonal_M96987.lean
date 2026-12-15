import Q.AdBracketEigenvalueAdd_M15210
import Q.Count_M57844
import P.WittCoordinatePoint_M59699

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]

open Classical in
def monomial_weight_sum {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ℝ≥0∞ :=
  ∑' b, if A b then x ^ Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b else 0

theorem exists_positive_root_of_half {N : ℕ} (hN : N ≠ 0) : ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧ x ^ N = 2⁻¹ := by
  have h : ((2⁻¹ : ℝ≥0∞) ^ (N : ℝ)⁻¹) ^ N = 2⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
      ENNReal.rpow_one]
  refine ⟨_, ENNReal.rpow_pos (by simp) (by simp), lt_of_not_ge fun h1 => ?_, h⟩
  have h2 := one_le_pow₀ (n := N) h1
  rw [h] at h2
  exact absurd h2 (by norm_num)

omit [Fact p.Prime] in
private theorem monomial_weight_sum_bound_1 {s m : ℕ} (x : ℝ≥0∞) :
    monomial_weight_sum p (s := s) (m := m) x
        (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ IntegralPolynomialModel.prime_local_pole_data p v)⁻¹ := by
  rw [← MultivariatePolynomial_2.tsum_prod_pow_eq_prod_inv, monomial_weight_sum, ← Finsupp.equivFunOnFinite.symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [ite_true, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, mul_comm, pow_mul]

theorem monomial_weight_sum_bound_2 {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    monomial_weight_sum p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      monomial_weight_sum p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [monomial_weight_sum_bound_1]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : IntegralPolynomialModel.prime_local_pole_data p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

omit [Fact p.Prime] in
private theorem vector_weight_reindex {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) (Finsupp.equivFunOnFinite.symm a) = p * MultivariatePolynomial_2.Mat_100.wt
        (MultivariatePolynomial_2.vector_weight p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), MultivariatePolynomial_2.Mat_100.wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, IntegralPolynomialModel.prime_local_pole_data, MultivariatePolynomial_2.vector_weight,
      pow_succ]
  ring

omit [Fact p.Prime] in
private theorem coordinate_order_reindex {s m : ℕ} (i : Fin s)
    (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) (Finsupp.equivFunOnFinite.symm a) =
      p * MultivariatePolynomial_2.Mat_100.wt (MultivariatePolynomial_2.coordinate_order p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), MultivariatePolynomial_2.Mat_100.wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, IntegralPolynomialModel.relation_coefficient,
      MultivariatePolynomial_2.coordinate_order]
  split_ifs <;> ring

omit [Fact p.Prime] in
private theorem weighted_integrals_eq_diagonal {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    monomial_weight_sum p x A =
      MultivariatePolynomial_2.paired_integrals_eq_diagonal (x ^ p) (MultivariatePolynomial_2.vector_weight p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  rw [monomial_weight_sum, MultivariatePolynomial_2.paired_integrals_eq_diagonal, ← Finsupp.equivFunOnFinite.symm.tsum_eq]
  refine tsum_congr fun a => ?_
  split_ifs <;> simp [vector_weight_reindex, pow_mul]

private theorem two_pow_mul_monomial_weight_sum_bound {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h) {z : ℝ≥0∞}
    (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * monomial_weight_sum p (m := m + 1) (z ^ 2)
        (fun b => K < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) ≤
      2 * 2 ^ h * monomial_weight_sum p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by rw [← pow_mul, ← hz]; ring_nf
  rw [weighted_integrals_eq_diagonal, weighted_integrals_eq_diagonal, ← pow_mul, mul_comm 2 p, pow_mul]
  refine le_trans ?_ (MultivariatePolynomial_2.bilinear_form_residue_invariant (u := u) (Fact.out : p.Prime).pos hz' hh i)
  gcongr
  refine MultivariatePolynomial_2.Count_1.weighted_integral_mono _ _ fun a ha => Nat.lt_of_mul_lt_mul_left (a := p) ?_
  rw [coordinate_order_reindex] at ha
  calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
    _ < _ := hK.trans_lt ha

theorem scaled_monomial_weight_tail_le_four_mul_total (s l : ℕ) {x : ℝ≥0∞} (hx : x ^ p ^ 2 ^ l = 2⁻¹) (i : Fin s) (y : ℕ) :
    2 ^ (y / 2) *
        monomial_weight_sum p (m := 2 ^ l) x
            (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) ≤
      4 * monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) := by
  have hh : 2 ^ l ≤ 4 ^ ((l + 1) / 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ l = m + 1 := ⟨2 ^ l - 1, by have := Nat.one_le_two_pow (n := l); omega⟩
  rw [hm] at hh hx ⊢
  have hz2 : (x ^ (2⁻¹ : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have key := two_pow_mul_monomial_weight_sum_bound p (s := s) (u := (l + y) / 2)
    (K := (l + y) * p ^ (m + 1)) hh (by rw [pow_mul, hz2, hx]) i (by gcongr; omega)
  rw [hz2] at key
  have hle : (2 : ℝ≥0∞) ^ ((l + 1) / 2) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ one_le_two (by omega)
  refine (ENNReal.mul_le_mul_iff_right (a := 2 ^ ((l + 1) / 2)) (by positivity) (by simp)).1 ?_
  calc _ = 2 ^ ((l + 1) / 2) * 2 ^ (y / 2) * monomial_weight_sum p (m := m + 1) x
        (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) := by ring
    _ ≤ 2 * (2 ^ ((l + y) / 2) * monomial_weight_sum p (m := m + 1) x
        (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b)) := by
      rw [← mul_assoc]; gcongr
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * monomial_weight_sum p (s := s) (m := m + 1) x (fun _ => True)) := by
      gcongr
    _ = _ := by ring

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
