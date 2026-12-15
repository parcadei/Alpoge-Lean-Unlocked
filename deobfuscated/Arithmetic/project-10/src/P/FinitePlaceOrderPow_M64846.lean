module

public import P.TangentMinorCrossIdentity_M64412

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2

variable {k : Type} [Field k]

@[simp] theorem projective_combination_infty_1 (f g : k[X]) : projective_polynomial_combination OnePoint.infty f g = f := rfl
@[simp] theorem projective_combination_coe (v : k) (f g : k[X]) : projective_polynomial_combination (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem order_infty_eq_sub_nat_degree (D : ℕ) (q : k[X]) : finite_place_order OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem finite_place_order_eq_multiplicity (v : k) (D : ℕ) (q : k[X]) : finite_place_order (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem nat_degree_le_pair_index (f g : k[X]) : f.natDegree ≤ polynomial_pair_index f g := le_max_left _ _
theorem nat_degree_right_le_pair_index (f g : k[X]) : g.natDegree ≤ polynomial_pair_index f g := le_max_right _ _

theorem nat_degree_projective_combination_le_1 (l : OnePoint k) (f g : k[X]) : (projective_polynomial_combination l f g).natDegree ≤ polynomial_pair_index f g := by
  induction l using OnePoint.rec with
  | infty => exact nat_degree_le_pair_index f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (nat_degree_right_le_pair_index f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (nat_degree_le_pair_index f g)

theorem sum_finite_place_order_le_degree {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, finite_place_order v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, finite_place_order v D q ≤ ∑ v ∈ insert OnePoint.infty S, finite_place_order v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ wed_100 => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero wed_100)
  have h₂ : ∑ v ∈ S, finite_place_order v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, order_infty_eq_sub_nat_degree] at h₁
  have := card_roots' q
  omega

theorem finite_place_order_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : finite_place_order v D q ≤ D := by
  simpa using sum_finite_place_order_le_degree hq hD {v}

theorem root_multiplicity_pow {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem finite_place_order_pow_3 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    finite_place_order v (n * D) (q ^ n) = n * finite_place_order v D q := by
  induction v using OnePoint.rec with
  | infty => rw [order_infty_eq_sub_nat_degree, order_infty_eq_sub_nat_degree, natDegree_pow, Nat.mul_sub]
  | coe v => exact root_multiplicity_pow hq v n

theorem polynomial_pair_index_pow (f g : k[X]) (n : ℕ) : polynomial_pair_index (f ^ n) (g ^ n) = n * polynomial_pair_index f g := by
  rw [polynomial_pair_index, polynomial_pair_index, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem pair_index_zero_of_combination_zero {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : projective_polynomial_combination l f g = 0) :
    polynomial_pair_index f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [polynomial_pair_index, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [polynomial_pair_index]
    omega

theorem projective_zero_unique {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : projective_polynomial_combination l f g = 0)
    (hl' : projective_polynomial_combination l' f g = 0) : l = l' := by
  have eva_108 : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ eva_108
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ eva_108
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => eva_108 ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem projective_combination_degree_bound (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : projective_polynomial_combination l f g ≠ 0) :
    submodule_le_of_prime_scale a b l f g = min (a : ℤ) (2 * finite_place_order b (polynomial_pair_index f g) (projective_polynomial_combination l f g) - a) := ite_eq_right hl

theorem local_order_le_cutoff (a : ℕ) (b l : OnePoint k) (f g : k[X]) : submodule_le_of_prime_scale a b l f g ≤ a := by
  unfold submodule_le_of_prime_scale
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem weighted_order_sum_le_of_index_zero (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomial_pair_index f g = 0) : weighted_order_sum (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, submodule_le_of_prime_scale a v v f g ≤ (if projective_polynomial_combination v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with wed_100
    · linarith [local_order_le_cutoff a v v f g]
    · have := finite_place_order_le wed_100 (nat_degree_projective_combination_le_1 v f g) v
      rw [projective_combination_degree_bound a v v wed_100]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => projective_polynomial_combination v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v wed_100 w hw =>
      projective_zero_unique h (Finset.mem_filter.1 wed_100).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have h_loc_11165 : ((N.filter fun v => projective_polynomial_combination v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [weighted_order_sum, weighted_order_difference, id, hD]
  nlinarith

theorem projective_combination_index_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) :
    weighted_order_sum (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) - a) - 2 * polynomial_pair_index f g := by
  simp only [weighted_order_sum, weighted_order_difference, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => projective_combination_degree_bound a v v fun e => hD (pair_index_zero_of_combination_zero h e)

theorem projective_order_le {f g : k[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) (v : OnePoint k) :
    finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) ≤ polynomial_pair_index f g :=
  finite_place_order_le (fun e => hD (pair_index_zero_of_combination_zero h e)) (nat_degree_projective_combination_le_1 v f g) v

theorem weighted_order_coprime_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) :
    weighted_order_sum (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * polynomial_pair_index f g - a) - 2 * polynomial_pair_index f g := by
  rw [projective_combination_index_bound a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := projective_order_le h hD v
  omega

theorem weighted_order_sum_nonpos_of_card_two (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : weighted_order_sum (fun _ => a) N f g ≤ 0 := by
  by_cases hD : polynomial_pair_index f g = 0
  · simpa [h2] using weighted_order_sum_le_of_index_zero a N h hD
  · have := weighted_order_coprime_bound a N h hD
    rw [h2] at this
    omega

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
