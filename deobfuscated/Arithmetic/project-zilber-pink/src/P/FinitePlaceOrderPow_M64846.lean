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
@[simp] theorem finite_place_order_eq_multiplicity (v : k) (D : ℕ) (q : k[X]) :
    finite_place_order (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem nat_degree_le_pair_index (f g : k[X]) : f.natDegree ≤ polynomial_pair_index f g := le_max_left _ _
theorem nat_degree_right_le_pair_index (f g : k[X]) : g.natDegree ≤ polynomial_pair_index f g := le_max_right _ _

theorem nat_degree_projective_combination_le_1 (l : OnePoint k) (f g : k[X]) :
    (projective_polynomial_combination l f g).natDegree ≤ polynomial_pair_index f g := by
  cases l with
  | infty => exact nat_degree_le_pair_index f g
  | coe v =>
    exact (natDegree_sub_le _ _).trans
      (max_le (nat_degree_right_le_pair_index f g)
        ((natDegree_C_mul_le v f).trans (nat_degree_le_pair_index f g)))

private theorem sum_root_multiplicity_le_nat_degree {q : k[X]} (S : Finset k) :
    ∑ x ∈ S, rootMultiplicity x q ≤ q.natDegree := by
  classical
  calc ∑ x ∈ S, rootMultiplicity x q = ∑ x ∈ S, q.roots.count x := by simp [count_roots]
    _ ≤ ∑ x ∈ S ∪ q.roots.toFinset, q.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card q.roots := Multiset.sum_count_eq_card fun x hx => by simp [hx]
    _ ≤ q.natDegree := card_roots' q

theorem sum_finite_place_order_le_degree {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, finite_place_order v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), OnePoint.coe_injective⟩
  let S : Finset k := N.preimage (↑) OnePoint.coe_injective.injOn
  have hN : N ⊆ insert OnePoint.infty (S.map e) := by
    intro v wed_100
    cases v with
    | infty => exact Finset.mem_insert_self _ _
    | coe x => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e (by simpa [S] using wed_100))
  calc ∑ v ∈ N, finite_place_order v D q ≤ ∑ v ∈ insert OnePoint.infty (S.map e), finite_place_order v D q :=
        Finset.sum_le_sum_of_subset hN
    _ = (D - q.natDegree) + ∑ x ∈ S, rootMultiplicity x q := by
        rw [Finset.sum_insert (by simp [e]), Finset.sum_map]
        rfl
    _ ≤ (D - q.natDegree) + q.natDegree := Nat.add_le_add_left (sum_root_multiplicity_le_nat_degree S) _
    _ = D := Nat.sub_add_cancel hD

theorem finite_place_order_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    finite_place_order v D q ≤ D := by
  simpa using sum_finite_place_order_le_degree hq hD {v}

theorem root_multiplicity_pow {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]
    ring

theorem finite_place_order_pow_3 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    finite_place_order v (n * D) (q ^ n) = n * finite_place_order v D q := by
  cases v with
  | infty =>
    show n * D - (q ^ n).natDegree = n * (D - q.natDegree)
    rw [natDegree_pow, mul_tsub]
  | coe x => exact root_multiplicity_pow hq x n

theorem polynomial_pair_index_pow (f g : k[X]) (n : ℕ) : polynomial_pair_index (f ^ n) (g ^ n) = n * polynomial_pair_index f g := by
  unfold polynomial_pair_index
  rw [natDegree_pow, natDegree_pow, mul_max_of_nonneg _ _ n.zero_le]

theorem pair_index_zero_of_combination_zero {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : projective_polynomial_combination l f g = 0) :
    polynomial_pair_index f g = 0 := by
  cases l with
  | infty =>
    have hf : f = 0 := hl
    subst hf
    have hg := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
    simp [polynomial_pair_index, hg]
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.mp hl
    subst hg
    have hf := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have hvf := natDegree_C_mul_le v f
    unfold polynomial_pair_index
    omega

theorem projective_zero_unique {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k}
    (hl : projective_polynomial_combination l f g = 0) (hl' : projective_polynomial_combination l' f g = 0) : l = l' := by
  have hinf : ∀ w : k, f = 0 → g - C w * f ≠ 0 := by
    intro w hf hw
    rw [hf, mul_zero, sub_zero] at hw
    rw [hf, hw] at h
    exact not_isUnit_zero (isCoprime_zero_left.mp h)
  cases l with
  | infty =>
    cases l' with
    | infty => rfl
    | coe w => exact absurd hl' (hinf w hl)
  | coe v =>
    cases l' with
    | infty => exact absurd hl (hinf v hl')
    | coe w =>
      have wed_100 : g - C v * f = 0 := hl
      have hw : g - C w * f = 0 := hl'
      have hf : f ≠ 0 := fun hf => hinf v hf wed_100
      have hC : C v * f = C w * f := by linear_combination hw - wed_100
      rw [C_inj.mp (mul_right_cancel₀ hf hC)]

theorem projective_combination_degree_bound (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : projective_polynomial_combination l f g ≠ 0) :
    submodule_le_of_prime_scale a b l f g = min (a : ℤ) (2 * finite_place_order b (polynomial_pair_index f g) (projective_polynomial_combination l f g) - a) := by
  simp only [submodule_le_of_prime_scale, hl, ↓reduceIte]

theorem local_order_le_cutoff (a : ℕ) (b l : OnePoint k) (f g : k[X]) : submodule_le_of_prime_scale a b l f g ≤ a := by
  unfold submodule_le_of_prime_scale
  split_ifs
  exacts [le_rfl, min_le_left _ _]

theorem weighted_order_sum_le_of_index_zero (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomial_pair_index f g = 0) : weighted_order_sum (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have h_loc_5629 : ∀ v ∈ N,
      submodule_le_of_prime_scale a v v f g ≤ -a + if projective_polynomial_combination v f g = 0 then 2 * (a : ℤ) else 0 := by
    intro v _
    by_cases h0 : projective_polynomial_combination v f g = 0
    · simp only [h0, ↓reduceIte]
      linarith [local_order_le_cutoff a v v f g]
    · simp only [h0, ↓reduceIte]
      rw [projective_combination_degree_bound a v v h0, hD]
      have h_loc_19828 : finite_place_order v 0 (projective_polynomial_combination v f g) = 0 :=
        Nat.le_zero.mp (finite_place_order_le h0 ((nat_degree_projective_combination_le_1 v f g).trans hD.le) v)
      rw [h_loc_19828]
      simp
  have bounded_field_representation_one : (N.filter fun v => projective_polynomial_combination v f g = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy =>
      projective_zero_unique h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hsum := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have h_loc_5636 : ((N.filter fun v => projective_polynomial_combination v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast bounded_field_representation_one
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have weight_difference_bound : weighted_order_sum (fun _ => a) N f g = ∑ v ∈ N, submodule_le_of_prime_scale a v v f g := by
    simp [weighted_order_sum, weighted_order_difference, hD]
  rw [weight_difference_bound]
  nlinarith

theorem projective_combination_index_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomial_pair_index f g ≠ 0) :
    weighted_order_sum (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) - a) - 2 * polynomial_pair_index f g := by
  unfold weighted_order_sum weighted_order_difference
  congr 1
  exact Finset.sum_congr rfl fun v _ =>
    projective_combination_degree_bound a v v fun h0 => hD (pair_index_zero_of_combination_zero h h0)

theorem projective_order_le {f g : k[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) (v : OnePoint k) :
    finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) ≤ polynomial_pair_index f g :=
  finite_place_order_le (fun h0 => hD (pair_index_zero_of_combination_zero h h0)) (nat_degree_projective_combination_le_1 v f g) v

theorem weighted_order_coprime_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : polynomial_pair_index f g ≠ 0) :
    weighted_order_sum (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * polynomial_pair_index f g - a) - 2 * polynomial_pair_index f g := by
  rw [projective_combination_index_bound a N h hD]
  have hsum : ∑ v ∈ N, min (a : ℤ) (2 * finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) - a) ≤
      ∑ v ∈ N, min (a : ℤ) (2 * polynomial_pair_index f g - a) :=
    Finset.sum_le_sum fun v _ =>
      min_le_min le_rfl (by
        have := projective_order_le h hD v
        omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem weighted_order_sum_nonpos_of_card_two (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : weighted_order_sum (fun _ => a) N f g ≤ 0 := by
  by_cases hD : polynomial_pair_index f g = 0
  · simpa [h2] using weighted_order_sum_le_of_index_zero a N h hD
  · have ht := weighted_order_coprime_bound a N h hD
    simp only [h2, Nat.cast_ofNat] at ht
    linarith [min_le_left (a : ℤ) (2 * polynomial_pair_index f g - a), min_le_right (a : ℤ) (2 * polynomial_pair_index f g - a)]

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
