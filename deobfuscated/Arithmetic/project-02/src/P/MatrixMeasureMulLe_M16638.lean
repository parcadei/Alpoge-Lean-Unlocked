module
public import P.HeightBoundOfDegreewiseEstimate_M32888

@[expose] public section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1

structure WeightedRingFiltration (R : Type*) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  size_one : size 1 = 0
  alg_of_size_neg : ∀ x, size (-x) = size x
  alg_of_size_mul_2 : ∀ x y, size (x * y) ≤ size x + size y
  alg_of_size_add_1 : ∀ x y, size (x + y) ≤ size x + size y + 1

namespace WeightedRingFiltration

attribute [simp] size_zero size_one alg_of_size_neg

variable {R : Type*} [CommRing R] (ν : WeightedRingFiltration R)

section Linear
variable {α : Type*} {a c n : ℕ} {x y : R}

theorem alg_of_size_sub (x y : R) : ν.size (x - y) ≤ ν.size x + ν.size y + 1 := by
  rw [sub_eq_add_neg]
  simpa using ν.alg_of_size_add_1 x (-y)

theorem size_nat_cast_le (n : ℕ) : ν.size (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have := ν.alg_of_size_add_1 (n : R) 1
    simp only [size_one] at this
    omega

theorem size_pow_1 (x : R) (n : ℕ) : ν.size (x ^ n) ≤ n * ν.size x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := ν.alg_of_size_mul_2 (x ^ n) x
    rw [Nat.succ_mul]
    omega

theorem residue_perturbation_weight_bound {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∑ l ∈ s, u l) ≤ s.card * (a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.alg_of_size_add_1 (u l) (∑ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem polynomial_size_bounds_prod {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∏ l ∈ s, u l) ≤ s.card * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.alg_of_size_mul_2 (u l) (∏ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem size_det_le [Fintype α] [DecidableEq α] {M : Matrix α α R} (hM : ∀ k l, ν.size (M k l) ≤ a) :
    ν.size M.det ≤ (Fintype.card α).factorial * (Fintype.card α * a + 1) := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ]
  refine ν.residue_perturbation_weight_bound fun σ _ => ?_
  have hs : ν.size ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R)) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp : ν.size (∏ k, M (σ k) k) ≤ Fintype.card α * a := by
    simpa using ν.polynomial_size_bounds_prod (s := Finset.univ) fun k _ => hM (σ k) k
  have := ν.alg_of_size_mul_2 (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) (∏ k, M (σ k) k)
  omega

end Linear

section Level
variable {G : ℕ → ℕ} (hG : Num_100 G) {i b n : ℕ} {x y : R} {α β : Type*}
include hG

theorem nonneg_of_filtration_level : ν.size 0 ≤ G^[i] b := by
  rw [size_zero]
  exact (Nat.zero_le b).trans (hG.le_iterate_of_growth i b)

theorem one_le_log_norm_discr_sum : ν.size 1 ≤ G^[i] b := by
  rw [size_one]
  exact (Nat.zero_le b).trans (hG.le_iterate_of_growth i b)

theorem neg_apply_neg_le (hx : ν.size x ≤ G^[i] b) : ν.size (-x) ≤ G^[i] b := by
  rw [alg_of_size_neg]
  exact hG.up hx le_rfl

theorem lev_100 (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x + y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.pow_le_iterate_succ_of_prime_power_window (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.alg_of_size_add_1 x y
  nlinarith

theorem functional_sub_le_of_replacement (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x - y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.pow_le_iterate_succ_of_prime_power_window (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.alg_of_size_sub x y
  nlinarith

theorem mat_101 (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x * y) ≤ G^[i + 1] b := by
  exact (ν.alg_of_size_mul_2 x y).trans (hG.lev_100 hx hy)

theorem pow_le_span_bounded_monomials (hx : ν.size x ≤ G^[i] b) (hn : n ≤ G^[i] b) : ν.size (x ^ n) ≤ G^[i + 1] b := by
  exact (ν.size_pow_1 x n).trans (hG.mat_101 hn hx)

theorem size_ite_le {p : Prop} [Decidable p] (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) :
    ν.size (if p then x else y) ≤ G^[i] b := by
  split_ifs
  · exact hG.up hx le_rfl
  · exact hG.up hy le_rfl

theorem bound_of_disjoint_prime_supports {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∑ l ∈ s, u l) ≤ G^[i + 1] b := by
  refine (ν.residue_perturbation_weight_bound hu).trans ?_
  refine le_trans ?_ (hG.pow_le_iterate_succ_of_prime_power_window (i := i) (b := b) (y := 2) le_rfl (by omega))
  nlinarith

theorem nonarchimedean_prod_bound {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∏ l ∈ s, u l) ≤ G^[i + 1] b := by
  exact (ν.polynomial_size_bounds_prod hu).trans (hG.mat_101 hs le_rfl)

theorem valuation_det_le_mul_prod [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.size M.det ≤ G^[i + 3] b := by
  rw [Nat.card_eq_fintype_card] at hα
  refine (ν.size_det_le hM).trans ?_
  have h1 : Fintype.card α * G^[i] b + 1 ≤ G^[i + 1] b := by
    refine le_trans ?_ (hG.pow_le_iterate_succ_of_prime_power_window (i := i) (b := b) (y := 2) le_rfl (by omega))
    nlinarith
  exact hG.up (hG.mat_101 (hG.factorial_mul_exp_pow_le hα) h1) (by omega)

theorem adjugate_entry_bound [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (k l : α) : ν.size (M.adjugate k l) ≤ G^[i + 3] b := by
  rw [Matrix.adjugate_apply]
  refine ν.valuation_det_le_mul_prod hG hα fun p q => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact hM p q

theorem size_cramer_le [Fintype α] [DecidableEq α] {M : Matrix α α R} {v : α → R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (wed_100 : ∀ k, ν.size (v k) ≤ G^[i] b) (k : α) :
    ν.size (M.cramer v k) ≤ G^[i + 3] b := by
  rw [Matrix.cramer_apply]
  refine ν.valuation_det_le_mul_prod hG hα fun p q => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact wed_100 p
  · exact hM p q

theorem size_mul_vec_le [Fintype β] {M : Matrix α β R} {v : β → R} (hβ : Nat.card β ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (wed_100 : ∀ l, ν.size (v l) ≤ G^[i] b) (k : α) :
    ν.size (M.mulVec v k) ≤ G^[i + 2] b := by
  rw [Nat.card_eq_fintype_card] at hβ
  simp only [Matrix.mulVec, dotProduct]
  refine ν.bound_of_disjoint_prime_supports hG (hG.up (by simpa using hβ) (Nat.le_succ i)) fun l _ => ?_
  exact ν.mat_101 hG (hM k l) (wed_100 l)

end Level

end WeightedRingFiltration

end w_arith.scalar_extension_condition_1
