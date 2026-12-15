module
public import P.MatrixMeasureMulLe_M16638

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 MvPolynomial

variable {ι : Type}

private def mvp_100 (q : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ q.support, (q.coeff a).natAbs

private theorem absolute_size_eq_sum_of_support_subset_1 {q : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)} (h : q.support ⊆ s) :
    ∑ a ∈ s, (q.coeff a).natAbs = mvp_100 q := by
  refine (Finset.sum_subset h fun a _ ha => ?_).symm
  rw [MvPolynomial.mem_support_iff, not_not] at ha
  simp [ha]

private theorem polynomial_absolute_size_add_le (p q : MvPolynomial ι ℤ) : mvp_100 (p + q) ≤ mvp_100 p + mvp_100 q := by
  classical
  calc mvp_100 (p + q) = ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        (absolute_size_eq_sum_of_support_subset_1 support_add).symm
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [show (p + q).coeff a = p.coeff a + q.coeff a by simp]
          exact Int.natAbs_add_le _ _
    _ = mvp_100 p + mvp_100 q := by
        rw [Finset.sum_add_distrib, absolute_size_eq_sum_of_support_subset_1 Finset.subset_union_left,
          absolute_size_eq_sum_of_support_subset_1 Finset.subset_union_right]

private theorem polynomial_absolute_size_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℤ) :
    mvp_100 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvp_100 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvp_100]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polynomial_absolute_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_nat_abs_coeff_monomial_2 (m : ι →₀ ℕ) (c : ℤ) : mvp_100 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [mvp_100, hc]
  · simp [mvp_100, support_monomial, hc]

private theorem polynomial_absolute_size_mul_le (p q : MvPolynomial ι ℤ) : mvp_100 (p * q) ≤ mvp_100 p * mvp_100 q := by
  have hpq : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [hpq]
  calc _ ≤ ∑ a ∈ p.support, mvp_100 (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) :=
        polynomial_absolute_size_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, mvp_100 (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => polynomial_absolute_size_sum_le _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
        simp [sum_nat_abs_coeff_monomial_2, Int.natAbs_mul]
    _ = mvp_100 p * mvp_100 q := by rw [mvp_100, mvp_100, Finset.sum_mul_sum]

private theorem effective_form_bound_mono {g h : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded_1 g q) (hgh : g ≤ h) : Bounded_1 h q :=
  ⟨hq.1.trans hgh, hq.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem bounded_degree_add_size (q : MvPolynomial ι ℤ) : Bounded_1 (q.totalDegree + mvp_100 q) q :=
  ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩

private theorem bounded_neg {g : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded_1 g q) : Bounded_1 g (-q) := by
  refine ⟨by rw [totalDegree_neg]; exact hq.1, ?_⟩
  simpa [support_neg] using hq.2

private theorem bounded_add_2 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : Bounded_1 g p) (hq : Bounded_1 h q) :
    Bounded_1 (g + h + 1) (p + q) := by
  refine ⟨(totalDegree_add p q).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)), ?_⟩
  have h1 : 2 ^ g ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ h ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (g + h + 1) = 2 ^ (g + h) * 2 := pow_succ _ _
  have := polynomial_absolute_size_add_le p q
  have := hp.2
  have := hq.2
  unfold mvp_100 at *
  omega

private theorem mv_polynomial_mul_bounded_add {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : Bounded_1 g p) (hq : Bounded_1 h q) :
    Bounded_1 (g + h) (p * q) := by
  refine ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  calc _ = mvp_100 (p * q) := rfl
    _ ≤ mvp_100 p * mvp_100 q := polynomial_absolute_size_mul_le p q
    _ ≤ 2 ^ g * 2 ^ h := Nat.mul_le_mul hp.2 hq.2
    _ = 2 ^ (g + h) := (pow_add _ _ _).symm

def polynomial_size (q : MvPolynomial ι ℤ) : ℕ := sInf {g | Bounded_1 g q}

theorem polynomial_size_le_iff_1 {g : ℕ} {q : MvPolynomial ι ℤ} : polynomial_size q ≤ g ↔ Bounded_1 g q := by
  refine ⟨fun h => effective_form_bound_mono (Nat.sInf_mem (s := {g | Bounded_1 g q}) ⟨_, bounded_degree_add_size q⟩) h, fun h => Nat.sInf_le h⟩

theorem polynomial_size_zero : polynomial_size (0 : MvPolynomial ι ℤ) = 0 := by
  refine Nat.le_zero.mp (polynomial_size_le_iff_1.mpr ⟨by simp, by simp⟩)

theorem polynomial_size_one : polynomial_size (1 : MvPolynomial ι ℤ) = 0 := by
  classical
  refine Nat.le_zero.mp (polynomial_size_le_iff_1.mpr ⟨by simp, ?_⟩)
  rw [← C_1, support_C]
  simp

theorem polynomial_size_neg (q : MvPolynomial ι ℤ) : polynomial_size (-q) = polynomial_size q := by
  refine le_antisymm (polynomial_size_le_iff_1.mpr (bounded_neg (polynomial_size_le_iff_1.mp le_rfl))) ?_
  refine polynomial_size_le_iff_1.mpr ?_
  simpa using bounded_neg (polynomial_size_le_iff_1.mp (le_refl (polynomial_size (-q))))

theorem polynomial_size_mul_le_4 (q r : MvPolynomial ι ℤ) : polynomial_size (q * r) ≤ polynomial_size q + polynomial_size r :=
  polynomial_size_le_iff_1.mpr (mv_polynomial_mul_bounded_add (polynomial_size_le_iff_1.mp le_rfl) (polynomial_size_le_iff_1.mp le_rfl))

theorem polynomial_size_add_le_1 (q r : MvPolynomial ι ℤ) : polynomial_size (q + r) ≤ polynomial_size q + polynomial_size r + 1 :=
  polynomial_size_le_iff_1.mpr (bounded_add_2 (polynomial_size_le_iff_1.mp le_rfl) (polynomial_size_le_iff_1.mp le_rfl))

variable (ι) in
def integer_polynomial_filtration : WeightedRingFiltration (MvPolynomial ι ℤ) where
  size := polynomial_size
  size_zero := polynomial_size_zero
  size_one := polynomial_size_one
  alg_of_size_neg := polynomial_size_neg
  alg_of_size_mul_2 := polynomial_size_mul_le_4
  alg_of_size_add_1 := polynomial_size_add_le_1

theorem size_le_iff_bounded {g : ℕ} {q : MvPolynomial ι ℤ} : (integer_polynomial_filtration ι).size q ≤ g ↔ Bounded_1 g q :=
  polynomial_size_le_iff_1

theorem variable_size_le_one (l : ι) : (integer_polynomial_filtration ι).size (X l) ≤ 1 := by
  classical
  refine size_le_iff_bounded.mpr ⟨by rw [totalDegree_X], ?_⟩
  rw [X, support_monomial]
  simp

end w_arith.scalar_extension_condition_1
