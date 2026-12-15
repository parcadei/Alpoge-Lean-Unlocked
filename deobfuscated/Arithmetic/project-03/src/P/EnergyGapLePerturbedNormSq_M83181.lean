module
public import P.MatrixMeasureMulLe_M16638

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace WeightedRingFiltration

variable {R S : Type*} [CommRing R] [CommRing S] (ν : WeightedRingFiltration R)

def bounded_monomial_list_representation (N : ℕ) (p : R[X]) : Prop :=
  ∃ l : List (ℕ × R), l.length ≤ 2 ^ N ∧ (∀ t ∈ l, ν.size t.2 + t.1 ≤ N) ∧
    p = (l.map fun t => monomial t.1 t.2).sum

def integer_polynomial_size_2 (p : R[X]) : ℕ := sInf {N | ν.bounded_monomial_list_representation N p}

private theorem list_condition_mono {N M : ℕ} {p : R[X]} (h : ν.bounded_monomial_list_representation N p) (hNM : N ≤ M) :
    ν.bounded_monomial_list_representation M p := by
  obtain ⟨l, hl, hs, e⟩ := h
  exact ⟨l, hl.trans (Nat.pow_le_pow_right (by norm_num) hNM), fun t ht => (hs t ht).trans hNM, e⟩

private theorem sum_range_eq_list_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem polynomial_bound_of_degree_and_coeff {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a)
    (hc : ∀ k, ν.size (p.coeff k) ≤ c) : ν.bounded_monomial_list_representation (a + c) p := by
  refine ⟨(List.range (a + 1)).map fun k => (k, p.coeff k), ?_, ?_, ?_⟩
  · rw [List.length_map, List.length_range]
    calc a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      _ ≤ 2 ^ (a + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    have h₁ := List.mem_range.1 hk
    have h₂ := hc k
    dsimp only
    omega
  · rw [List.map_map, ← sum_range_eq_list_sum]
    exact p.as_sum_range' (a + 1) (by omega)

private theorem exists_polynomial_list_bound (p : R[X]) : ∃ N, ν.bounded_monomial_list_representation N p :=
  ⟨_, polynomial_bound_of_degree_and_coeff ν (c := ∑ k ∈ Finset.range (p.natDegree + 1), ν.size (p.coeff k)) le_rfl fun k => by
    by_cases hk : k ≤ p.natDegree
    · exact Finset.single_le_sum (f := fun k => ν.size (p.coeff k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ν.size_zero]; exact Nat.zero_le _⟩

private theorem sum_monomials_neg (l : List (ℕ × R)) :
    ((l.map fun t => (t.1, -t.2)).map fun t => monomial t.1 t.2).sum =
      -(l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, neg_add, map_neg]

private theorem sum_monomials_mul_left (s : ℕ × R) (l : List (ℕ × R)) :
    ((l.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      monomial s.1 s.2 * (l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, mul_add, monomial_mul_monomial]

private theorem sum_monomials_product (l₁ l₂ : List (ℕ × R)) :
    ((l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      (l₁.map fun t => monomial t.1 t.2).sum * (l₂.map fun t => monomial t.1 t.2).sum := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, sum_monomials_mul_left, List.map_cons,
      List.sum_cons, add_mul]

private theorem length_monomial_product (l₁ l₂ : List (ℕ × R)) :
    (l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring

private theorem coeff_sum_binary_monomials (l : List (ℕ × R)) (k : ℕ) :
    (l.map fun t => monomial t.1 t.2).sum.coeff k = (l.map fun t => if t.1 = k then t.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, coeff_add, coeff_monomial, ih]

private theorem size_list_sum_le (μ : WeightedRingFiltration S) {a : ℕ} (l : List S) (h : ∀ x ∈ l, μ.size x ≤ a) :
    μ.size l.sum ≤ l.length * (a + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, add_one_mul]
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    have := μ.alg_of_size_add_1 x l.sum
    omega

private theorem map_sum_monomial_rat (f : R →+* S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.map f =
      ((l.map fun t => (t.1, f t.2)).map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Polynomial.map_add, map_monomial, ih]

private theorem eval_sum_monomials_1 (f : R →+* S) (y : S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.eval₂ f y = (l.map fun t => f t.2 * y ^ t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, eval₂_add, eval₂_monomial, ih]

theorem polynomial_size_le_iff {N : ℕ} {p : R[X]} : ν.integer_polynomial_size_2 p ≤ N ↔ ν.bounded_monomial_list_representation N p := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := ν.exists_polynomial_list_bound p
    exact list_condition_mono ν (Nat.sInf_mem (s := {N | ν.bounded_monomial_list_representation N p}) ⟨M, hM⟩) h
  · exact fun h => Nat.sInf_le h

theorem integer_polynomial_size_zero : ν.integer_polynomial_size_2 0 = 0 := by
  exact Nat.le_zero.1 (ν.polynomial_size_le_iff.2 ⟨[], by simp, by simp, by simp⟩)

theorem integer_polynomial_size_one : ν.integer_polynomial_size_2 1 = 0 := by
  exact Nat.le_zero.1 (ν.polynomial_size_le_iff.2 ⟨[(0, 1)], by simp, by simp, by simp⟩)

private theorem integer_polynomial_size_neg_le (p : R[X]) : ν.integer_polynomial_size_2 (-p) ≤ ν.integer_polynomial_size_2 p := by
  obtain ⟨l, hl, hs, e⟩ := ν.polynomial_size_le_iff.1 (le_refl (ν.integer_polynomial_size_2 p))
  refine ν.polynomial_size_le_iff.2 ⟨l.map fun t => (t.1, -t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simpa using hs u hu
  · rw [sum_monomials_neg, e]

theorem polynomial_size_neg_2 (p : R[X]) : ν.integer_polynomial_size_2 (-p) = ν.integer_polynomial_size_2 p := by
  exact le_antisymm (ν.integer_polynomial_size_neg_le p) (by simpa using ν.integer_polynomial_size_neg_le (-p))

theorem integer_polynomial_size_mul_le (p q : R[X]) : ν.integer_polynomial_size_2 (p * q) ≤ ν.integer_polynomial_size_2 p + ν.integer_polynomial_size_2 q := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ := ν.polynomial_size_le_iff.1 (le_refl (ν.integer_polynomial_size_2 p))
  obtain ⟨l₂, h₂, s₂, e₂⟩ := ν.polynomial_size_le_iff.1 (le_refl (ν.integer_polynomial_size_2 q))
  refine ν.polynomial_size_le_iff.2 ⟨l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2), ?_, ?_, ?_⟩
  · rw [length_monomial_product, pow_add]; exact Nat.mul_le_mul h₁ h₂
  · intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := ν.alg_of_size_mul_2 s.2 u.2
    have := s₁ s hs
    have := s₂ u hu
    dsimp only
    omega
  · rw [sum_monomials_product, ← e₁, ← e₂]

theorem integer_polynomial_size_add_le (p q : R[X]) : ν.integer_polynomial_size_2 (p + q) ≤ max (ν.integer_polynomial_size_2 p) (ν.integer_polynomial_size_2 q) + 1 := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ :=
    list_condition_mono ν (ν.polynomial_size_le_iff.1 (le_refl (ν.integer_polynomial_size_2 p))) (le_max_left _ (ν.integer_polynomial_size_2 q))
  obtain ⟨l₂, h₂, s₂, e₂⟩ :=
    list_condition_mono ν (ν.polynomial_size_le_iff.1 (le_refl (ν.integer_polynomial_size_2 q))) (le_max_right (ν.integer_polynomial_size_2 p) _)
  refine ν.polynomial_size_le_iff.2 ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact (s₁ t ht).trans (Nat.le_succ _)
    · exact (s₂ t ht).trans (Nat.le_succ _)
  · rw [List.map_append, List.sum_append, ← e₁, ← e₂]

def map_pow_and_aeval_of_map_mul_right : WeightedRingFiltration R[X] where
  size := ν.integer_polynomial_size_2
  size_zero := ν.integer_polynomial_size_zero
  size_one := ν.integer_polynomial_size_one
  alg_of_size_neg := ν.polynomial_size_neg_2
  alg_of_size_mul_2 := ν.integer_polynomial_size_mul_le
  alg_of_size_add_1 p q := (ν.integer_polynomial_size_add_le p q).trans (by omega)

abbrev energy_gap_le_perturbed_norm_sq : WeightedRingFiltration R[X][Y] := ν.map_pow_and_aeval_of_map_mul_right.map_pow_and_aeval_of_map_mul_right

theorem polynomial_size_le_max_succ (p q : R[X]) : ν.map_pow_and_aeval_of_map_mul_right.size (p + q) ≤ max (ν.map_pow_and_aeval_of_map_mul_right.size p) (ν.map_pow_and_aeval_of_map_mul_right.size q) + 1 :=
  ν.integer_polynomial_size_add_le p q

theorem nat_degree_le_size (p : R[X]) : p.natDegree ≤ ν.map_pow_and_aeval_of_map_mul_right.size p := by
  show p.natDegree ≤ ν.integer_polynomial_size_2 p
  obtain ⟨l, -, hs, e⟩ := ν.polynomial_size_le_iff.1 (le_refl (ν.integer_polynomial_size_2 p))
  generalize ν.integer_polynomial_size_2 p = N at hs ⊢
  subst e
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_sum_binary_monomials]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have := hs t ht
  split_ifs with h
  · omega
  · rfl

theorem coeff_size_le_of_polynomial_size (p : R[X]) (k : ℕ) : ν.size (p.coeff k) ≤ 2 ^ ν.map_pow_and_aeval_of_map_mul_right.size p * (ν.map_pow_and_aeval_of_map_mul_right.size p + 1) := by
  show _ ≤ 2 ^ ν.integer_polynomial_size_2 p * (ν.integer_polynomial_size_2 p + 1)
  obtain ⟨l, hl, hs, e⟩ := ν.polynomial_size_le_iff.1 (le_refl (ν.integer_polynomial_size_2 p))
  generalize ν.integer_polynomial_size_2 p = N at hl hs ⊢
  subst e
  rw [coeff_sum_binary_monomials]
  refine (size_list_sum_le ν (a := N) _ fun x hx => ?_).trans ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := hs t ht
    split_ifs
    · omega
    · rw [ν.size_zero]; exact Nat.zero_le _
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem polynomial_size_le_add {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a) (hc : ∀ k, ν.size (p.coeff k) ≤ c) :
    ν.map_pow_and_aeval_of_map_mul_right.size p ≤ a + c := by
  exact ν.polynomial_size_le_iff.2 (polynomial_bound_of_degree_and_coeff ν hp hc)

theorem size_monomial_le (k : ℕ) (c : R) : ν.map_pow_and_aeval_of_map_mul_right.size (monomial k c) ≤ ν.size c + k := by
  exact ν.polynomial_size_le_iff.2 ⟨[(k, c)], by simp [Nat.one_le_two_pow], by simp, by simp⟩

theorem polynomial_size_constant_le (c : R) : ν.map_pow_and_aeval_of_map_mul_right.size (C c) ≤ ν.size c := by
  have := ν.size_monomial_le 0 c
  rwa [monomial_zero_left, add_zero] at this

theorem size_variable_le_one : ν.map_pow_and_aeval_of_map_mul_right.size (X : R[X]) ≤ 1 := by
  have := ν.size_monomial_le 1 1
  rwa [monomial_one_one_eq_X, ν.size_one, zero_add] at this

theorem size_map_le_1 (μ : WeightedRingFiltration S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X]) :
    μ.map_pow_and_aeval_of_map_mul_right.size (p.map f) ≤ ν.map_pow_and_aeval_of_map_mul_right.size p := by
  show μ.integer_polynomial_size_2 _ ≤ ν.integer_polynomial_size_2 p
  obtain ⟨l, hl, hs, e⟩ := ν.polynomial_size_le_iff.1 (le_refl (ν.integer_polynomial_size_2 p))
  refine μ.polynomial_size_le_iff.2 ⟨l.map fun t => (t.1, f t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := hf u.2
    have := hs u hu
    dsimp only
    omega
  · rw [e, map_sum_monomial_rat]

theorem size_map_le (μ : WeightedRingFiltration S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X][Y]) :
    μ.energy_gap_le_perturbed_norm_sq.size (p.map (mapRingHom f)) ≤ ν.energy_gap_le_perturbed_norm_sq.size p := by
  exact ν.map_pow_and_aeval_of_map_mul_right.size_map_le_1 μ.map_pow_and_aeval_of_map_mul_right (mapRingHom f) (fun r => ν.size_map_le_1 μ f hf r) p

section Level
variable {G : ℕ → ℕ} (hG : Num_100 G) {i b n : ℕ} {x : R} {p q : R[X]} {u : R[X][Y]}
include hG

theorem minpoly_nat_degree_le_of_size (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) : p.natDegree ≤ G^[i] b := by
  exact hG.up ((ν.nat_degree_le_size p).trans hp) le_rfl

theorem exp_bound_of_scale_separation (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (k : ℕ) : ν.size (p.coeff k) ≤ G^[i + 1] b := by
  refine (ν.coeff_size_le_of_polynomial_size p k).trans ?_
  have h₁ : 2 ^ ν.map_pow_and_aeval_of_map_mul_right.size p ≤ (G^[i] b + 2) ^ G^[i] b :=
    (Nat.pow_le_pow_right (by norm_num) hp).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : ν.map_pow_and_aeval_of_map_mul_right.size p + 1 ≤ (G^[i] b + 2) ^ 2 :=
    (by omega : ν.map_pow_and_aeval_of_map_mul_right.size p + 1 ≤ G^[i] b + 2).trans (Nat.le_self_pow (by norm_num) _)
  calc 2 ^ ν.map_pow_and_aeval_of_map_mul_right.size p * (ν.map_pow_and_aeval_of_map_mul_right.size p + 1) ≤ (G^[i] b + 2) ^ G^[i] b * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h₁ h₂
    _ = (G^[i] b + 2) ^ (G^[i] b + 2) := by rw [pow_add]
    _ ≤ G^[i + 1] b := hG.pow_le_iterate_succ_of_prime_power_window le_rfl le_rfl

theorem size_le_of_degree_coeff_le (hp : p.natDegree ≤ G^[i] b) (hc : ∀ k, ν.size (p.coeff k) ≤ G^[i] b) :
    ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i + 1] b := by
  exact (ν.polynomial_size_le_add hp hc).trans (hG.lev_100 le_rfl le_rfl)

theorem bivariate_size_le_of_coeff_bound_1 (hu : u.natDegree ≤ G^[i] b) (hu' : ∀ l, (u.coeff l).natDegree ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i + 2] b := by
  have hc' : ∀ l, ν.map_pow_and_aeval_of_map_mul_right.size (u.coeff l) ≤ G^[i + 1] b := fun l =>
    ν.size_le_of_degree_coeff_le hG (hu' l) fun k => hc k l
  exact (ν.map_pow_and_aeval_of_map_mul_right.polynomial_size_le_add (hG.up hu (Nat.le_succ i)) hc').trans (hG.lev_100 le_rfl le_rfl)

theorem abs_monomial_le_sup_pow (hn : n ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.map_pow_and_aeval_of_map_mul_right.size (monomial n x) ≤ G^[i + 1] b := by
  exact (ν.size_monomial_le n x).trans (hG.lev_100 hx hn)

theorem size_const_le_iterate (hx : ν.size x ≤ G^[i] b) : ν.map_pow_and_aeval_of_map_mul_right.size (C x) ≤ G^[i] b := by
  exact hG.up ((ν.polynomial_size_constant_le x).trans hx) le_rfl

theorem cubic_coordinate_le : ν.map_pow_and_aeval_of_map_mul_right.size (X : R[X]) ≤ G^[i + 1] b := by
  have := hG.add_le_iterate_succ_of_le_iterate_2 (i + 1) b
  exact ν.size_variable_le_one.trans (by omega)

theorem derivative_size_le_iterate (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) : ν.map_pow_and_aeval_of_map_mul_right.size (derivative p) ≤ G^[i + 4] b := by
  have hd := ν.minpoly_nat_degree_le_of_size hG hp
  have hc : ∀ k, ν.size ((derivative p).coeff k) ≤ G^[i + 2] b := by
    intro k
    rw [coeff_derivative]
    by_cases hk : k + 1 ≤ p.natDegree
    · have h₁ := ν.exp_bound_of_scale_separation hG hp (k + 1)
      have h₂ : ν.size ((k : R) + 1) ≤ G^[i + 1] b := by
        have := ν.size_nat_cast_le (k + 1)
        push_cast at this
        exact this.trans (hG.up (i := i) (by omega) (Nat.le_succ i))
      exact (ν.alg_of_size_mul_2 _ _).trans (hG.lev_100 h₁ h₂)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ν.size_zero]
      exact Nat.zero_le _
  have hd' : (derivative p).natDegree ≤ G^[i + 2] b :=
    hG.up (i := i) ((natDegree_derivative_le p).trans (by omega)) (by omega)
  exact hG.up (ν.size_le_of_degree_coeff_le hG hd' hc) (by omega)

private theorem eval_size_le_iterate (μ : WeightedRingFiltration S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) {y : S}
    (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) : μ.size (p.eval₂ f y) ≤ G^[i + 4] b := by
  obtain ⟨l, hl, hs, e⟩ := ν.polynomial_size_le_iff.1 hp
  have h_loc_5629 : ∀ z ∈ l.map (fun t => f t.2 * y ^ t.1), μ.size z ≤ G^[i] b + G^[i] b * G^[i] b := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    have h₁ := μ.alg_of_size_mul_2 (f t.2) (y ^ t.1)
    have h₂ := μ.size_pow_1 y t.1
    have h₃ := hf t.2
    have h₄ := hs t ht
    have h₅ : t.1 * μ.size y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul (by omega) hy
    omega
  rw [e, eval_sum_monomials_1]
  refine (size_list_sum_le μ _ h_loc_5629).trans ?_
  rw [List.length_map]
  have hL : l.length ≤ G^[i + 3] b := hG.up (hl.trans (hG.two_pow_succ_le_of_scale_separation le_rfl)) (by omega)
  have hA : G^[i] b + G^[i] b * G^[i] b ≤ G^[i + 2] b :=
    hG.lev_100 (hG.up (i := i) le_rfl (Nat.le_succ i)) (hG.mat_101 le_rfl le_rfl)
  have hB := hG.add_le_iterate_succ_of_le_iterate_2 1 (G^[i + 2] b)
  rw [← Function.iterate_add_apply] at hB
  have hC : G^[i] b + G^[i] b * G^[i] b + 1 ≤ G^[i + 3] b := by
    have : G^[1 + (i + 2)] b = G^[i + 3] b := by rw [show 1 + (i + 2) = i + 3 by omega]
    omega
  exact hG.mat_101 hL hC

theorem valuation_evaluation_bounded_by_coefficients (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.size (p.eval x) ≤ G^[i + 4] b := by
  exact ν.eval_size_le_iterate hG ν (RingHom.id R) (fun _ => le_rfl) hp hx

theorem integral_structure_iteration_bound (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) :
    ν.map_pow_and_aeval_of_map_mul_right.size (p.comp q) ≤ G^[i + 4] b := by
  exact ν.eval_size_le_iterate hG ν.map_pow_and_aeval_of_map_mul_right C ν.polynomial_size_constant_le hp hq

theorem size_map_constant_le (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) : ν.energy_gap_le_perturbed_norm_sq.size (p.map C) ≤ G^[i] b := by
  exact hG.up ((ν.size_map_le_1 ν.map_pow_and_aeval_of_map_mul_right C ν.polynomial_size_constant_le p).trans hp) le_rfl

end Level

end WeightedRingFiltration

end w_arith.scalar_extension_condition_1
