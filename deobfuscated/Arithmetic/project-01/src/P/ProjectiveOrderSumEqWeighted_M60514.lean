module

public import P.ExistsLocalReconstructionChart_M01257

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimePolynomials

section period_witness_condition
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem twice_half_eq_of_even {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem weighted_order_sum_dichotomy_2 (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → weighted_order_sum a N f g = 2 * G ∨ weighted_order_sum a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_analytic_evaluation_pair (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := analytic_evaluation_comparison (Set.injOn_id _) hG h h' hd hfg
  rw [twice_half_eq_of_even ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem weighted_order_sum_nonneg (ha : ∀ v, Even (a v)) (h : local_reconstruction_condition a N f g) : 0 ≤ weighted_order_sum a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := exists_local_reconstruction_chart a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem local_reconstruction_of_even (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < weighted_order_sum a N f g) : local_reconstruction_condition a N f g := by
  obtain ⟨G, hG⟩ := weighted_order_sum_dichotomy_2 ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem rational_map_eq_or_order_le_neg (ha : ∀ v, Even (a v)) (h : local_reconstruction_condition a N f g) (h' : IsCoprime f' g') :
    rational_map_apply f g = rational_map_apply f' g' ∨ weighted_order_sum a N f' g' ≤ -weighted_order_sum a N f g := by
  obtain ⟨G, hG⟩ := weighted_order_sum_dichotomy_2 ha N
  have h0 := weighted_order_sum_nonneg ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < weighted_order_sum a N f' g'
  · exact Or.inl (rational_map_eq_of_cross_mul h.1 h' (cross_mul_eq_of_positive_orders ha h.1 h' (by omega) hp))
  · right
    omega

theorem rational_map_eq_of_positive_order (ha : ∀ v, Even (a v)) (h : local_reconstruction_condition a N f g) (h' : IsCoprime f' g')
    (hp : 0 < weighted_order_sum a N f' g') : rational_map_apply f g = rational_map_apply f' g' := by
  have h0 := weighted_order_sum_nonneg ha h
  exact (rational_map_eq_or_order_le_neg ha h h').resolve_right (by omega)

def projective_order_sum (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ weighted_order_sum a N f g = x}

theorem projective_order_sum_eq_weighted (h : local_reconstruction_condition a N f g) : projective_order_sum a N = weighted_order_sum a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem projective_order_sum_difference_bound {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |projective_order_sum a N - projective_order_sum a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := exists_local_reconstruction_chart a ha N
  obtain ⟨f', g', h', -⟩ := exists_local_reconstruction_chart a' ha' N
  have h1 := abs_le.1 (abs_weighted_order_sum_sub_le a a' N f g)
  have h2 := abs_le.1 (abs_weighted_order_sum_sub_le a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [projective_order_sum_eq_weighted h, projective_order_sum_eq_weighted h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem weighted_order_sum_le_sum (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    weighted_order_sum a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, submodule_le_of_prime_scale (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold submodule_le_of_prime_scale
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold weighted_order_sum weighted_order_difference
  omega
end period_witness_condition

section Expand
variable {k : Type} [Field k]

theorem polynomial_pair_index_expand (q : ℕ) (f g : k[X]) : polynomial_pair_index (expand k q f) (expand k q g) = q * polynomial_pair_index f g := by
  simp only [polynomial_pair_index, natDegree_expand, mul_comm _ q, mul_max]

theorem projective_combination_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    projective_polynomial_combination l (expand k q f) (expand k q g) = expand k q (projective_polynomial_combination l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [projective_polynomial_combination]

theorem root_multiplicity_pow_1 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem finite_place_order_expand (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    finite_place_order b (p * D) (expand _ p q) = p * finite_place_order b D q := by
  induction b using OnePoint.rec with
  | infty => simp [finite_place_order, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, root_multiplicity_pow_1 v q (Fact.out : p.Prime).ne_zero]

theorem prime_scale_expand (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    submodule_le_of_prime_scale (p * a) b l (expand _ p f) (expand _ p g) = p * submodule_le_of_prime_scale a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold submodule_le_of_prime_scale
  rw [projective_combination_expand, polynomial_pair_index_expand, finite_place_order_expand]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem weighted_order_sum_expand (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    weighted_order_sum (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * weighted_order_sum a N f g := by
  simp only [weighted_order_sum, weighted_order_difference, prime_scale_expand, polynomial_pair_index_expand, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem rational_map_expand_prime (f g : (ZMod p)[X]) : rational_map_apply (expand _ p f) (expand _ p g) = rational_map_apply f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [rational_map_apply, polynomial_pair_index_expand, coeff_expand_mul' hp]
  | coe v => simp [rational_map_apply, expand_eval, ZMod.pow_card]

theorem analytic_evaluation_expand {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : is_analytic_evaluation n N b l D x y) :
    is_analytic_evaluation (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v wed_100 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [projective_combination_expand, finite_place_order_expand]
    rcases h v wed_100 with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem weighted_root_polynomial_mul_prime {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    weighted_root_polynomial (fun v => p * n v) N b = expand _ p (weighted_root_polynomial n N b) := by
  rw [ZMod.expand_card, weighted_root_polynomial, weighted_root_polynomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem reconstruction_expand_prime {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : local_reconstruction_condition a N f g) : local_reconstruction_condition (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (weighted_order_sum_nonneg ha h).lt_or_eq with h0 | h0
  · refine local_reconstruction_of_even (fun v => (ha v).mul_left p) hfg ?_
    rw [weighted_order_sum_expand]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [weighted_order_sum_expand, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_analytic_evaluation_pair (fun v => a v / 2) N id id (Set.injOn_id _)
  have hne_106 : G = 0 := by
    have key := analytic_evaluation_comparison (Set.injOn_id _) hG hs hs' hd h.1
    rw [twice_half_eq_of_even ha] at key
    unfold weighted_order_sum at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst hne_106
  have he := analytic_evaluation_expand hs
  have lie_bracket_eq_zero_of_ne := analytic_evaluation_expand hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he lie_bracket_eq_zero_of_ne
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      weighted_root_polynomial (fun v => p * (a v / 2)) N id := by
    rw [weighted_root_polynomial_mul_prime, ← hd, map_sub, map_mul, map_mul]
  have key := analytic_evaluation_comparison (G := 0) (Set.injOn_id _) (Nat.zero_le _) he lie_bracket_eq_zero_of_ne hd' h'
  have polynomial_differentiation : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [polynomial_differentiation] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end Ari_102.PrimeLocalAnalysis.PrimePolynomials
