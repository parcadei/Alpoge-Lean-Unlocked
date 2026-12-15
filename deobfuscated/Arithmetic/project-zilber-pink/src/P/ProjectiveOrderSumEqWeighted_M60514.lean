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
  rw [← twice_half_eq_of_even ha]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_analytic_evaluation_pair (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have cases := analytic_evaluation_comparison (Set.injOn_id _) hG hs hs' hd hfg
  exact (em (f * y = g * x)).imp cases.1 cases.2

theorem weighted_order_sum_nonneg (ha : ∀ v, Even (a v)) (h : local_reconstruction_condition a N f g) : 0 ≤ weighted_order_sum a N f g := by
  obtain ⟨f₀, g₀, h₀, hp⟩ := exists_local_reconstruction_chart a ha N
  exact hp.trans (h.2 f₀ g₀ h₀.1)

theorem local_reconstruction_of_even (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < weighted_order_sum a N f g) : local_reconstruction_condition a N f g := by
  obtain ⟨G, hG⟩ := weighted_order_sum_dichotomy_2 ha N
  have e := hG f g h
  exact ⟨h, fun f' g' h' => by have := hG f' g' h'; omega⟩

theorem rational_map_eq_or_order_le_neg (ha : ∀ v, Even (a v)) (h : local_reconstruction_condition a N f g) (h' : IsCoprime f' g') :
    rational_map_apply f g = rational_map_apply f' g' ∨ weighted_order_sum a N f' g' ≤ -weighted_order_sum a N f g := by
  by_cases hp' : 0 < weighted_order_sum a N f' g'
  · exact Or.inl (rational_map_eq_of_cross_mul h.1 h' (cross_mul_eq_of_positive_orders ha h.1 h' (hp'.trans_le (h.2 f' g' h')) hp'))
  obtain ⟨G, hG⟩ := weighted_order_sum_dichotomy_2 ha N
  have e := hG f g h.1
  have e' := hG f' g' h'
  have := weighted_order_sum_nonneg ha h
  right
  omega

theorem rational_map_eq_of_positive_order (ha : ∀ v, Even (a v)) (h : local_reconstruction_condition a N f g) (h' : IsCoprime f' g')
    (hp : 0 < weighted_order_sum a N f' g') : rational_map_apply f g = rational_map_apply f' g' :=
  (rational_map_eq_or_order_le_neg ha h h').resolve_right fun e => by
    have := weighted_order_sum_nonneg ha h
    omega

def projective_order_sum (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ weighted_order_sum a N f g = x}

theorem projective_order_sum_eq_weighted (h : local_reconstruction_condition a N f g) : projective_order_sum a N = weighted_order_sum a N f g := by
  rw [projective_order_sum]
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem projective_order_sum_difference_bound {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |projective_order_sum a N - projective_order_sum a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := exists_local_reconstruction_chart a ha N
  obtain ⟨f', g', h', -⟩ := exists_local_reconstruction_chart a' ha' N
  rw [projective_order_sum_eq_weighted h, projective_order_sum_eq_weighted h', abs_le]
  have l1 := abs_le.1 (abs_weighted_order_sum_sub_le a a' N f g)
  have exists_square_decomposition_of_quartic := abs_le.1 (abs_weighted_order_sum_sub_le a a' N f' g')
  constructor <;> linarith [l1.1, l1.2, exists_square_decomposition_of_quartic.1, exists_square_decomposition_of_quartic.2, h.2 f' g' h'.1, h'.2 f g h.1]

theorem weighted_order_sum_le_sum (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    weighted_order_sum a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have hc : ∀ v ∈ N, submodule_le_of_prime_scale (a v) (id v) (id v) f g ≤ a v := fun v _ => by
    unfold submodule_le_of_prime_scale
    split_ifs <;> omega
  rw [weighted_order_sum, weighted_order_difference]
  linarith [Finset.sum_le_sum hc, Int.natCast_nonneg (polynomial_pair_index f g)]
end period_witness_condition

section Expand
variable {k : Type} [Field k]

theorem polynomial_pair_index_expand (q : ℕ) (f g : k[X]) : polynomial_pair_index (expand k q f) (expand k q g) = q * polynomial_pair_index f g := by
  simp only [polynomial_pair_index, natDegree_expand, mul_comm _ q, Nat.mul_max_mul_left]

theorem projective_combination_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    projective_polynomial_combination l (expand k q f) (expand k q g) = expand k q (projective_polynomial_combination l f g) := by
  rcases l with _ | v
  · rfl
  · show expand k q g - C v * expand k q f = expand k q (g - C v * f)
    rw [map_sub, map_mul, expand_C]

theorem root_multiplicity_pow_1 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zero_pow hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih, add_one_mul]

variable {p : ℕ} [Fact p.Prime]

theorem finite_place_order_expand (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    finite_place_order b (p * D) (expand _ p q) = p * finite_place_order b D q := by
  rcases b with _ | c
  · show p * D - (expand _ p q).natDegree = p * (D - q.natDegree)
    rw [natDegree_expand, mul_comm q.natDegree, mul_tsub]
  · show rootMultiplicity c (expand _ p q) = p * rootMultiplicity c q
    rw [ZMod.expand_card, root_multiplicity_pow_1 c q (Fact.out : p.Prime).ne_zero]

theorem prime_scale_expand (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    submodule_le_of_prime_scale (p * a) b l (expand _ p f) (expand _ p g) = p * submodule_le_of_prime_scale a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold submodule_le_of_prime_scale
  rw [projective_combination_expand, polynomial_pair_index_expand, finite_place_order_expand]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    ring
  · push_cast
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring

theorem weighted_order_sum_expand (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    weighted_order_sum (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * weighted_order_sum a N f g := by
  simp only [weighted_order_sum, weighted_order_difference, prime_scale_expand, polynomial_pair_index_expand]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  ring

theorem rational_map_expand_prime (f g : (ZMod p)[X]) : rational_map_apply (expand _ p f) (expand _ p g) = rational_map_apply f g := by
  funext s
  simp only [rational_map_apply, polynomial_pair_index_expand, coeff_expand_mul' (Fact.out : p.Prime).pos, expand_eval, ZMod.pow_card]

theorem analytic_evaluation_expand {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : is_analytic_evaluation n N b l D x y) :
    is_analytic_evaluation (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hx, hy, wed_100⟩ := h
  refine ⟨?_, ?_, fun v h_le_8635 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    gcongr
  · rw [natDegree_expand, mul_comm]
    gcongr
  rw [projective_combination_expand, expand_eq_zero hp, finite_place_order_expand]
  exact (wed_100 v h_le_8635).imp id fun e => (mul_left_comm 2 p (n v)).trans_le (Nat.mul_le_mul_left p e)

theorem weighted_root_polynomial_mul_prime {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    weighted_root_polynomial (fun v => p * n v) N b = expand _ p (weighted_root_polynomial n N b) := by
  rw [ZMod.expand_card, weighted_root_polynomial, weighted_root_polynomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases b v with _ | c
  · exact (one_pow p).symm
  · show (X - C c) ^ (2 * (p * n v)) = ((X - C c) ^ (2 * n v)) ^ p
    ring

theorem reconstruction_expand_prime {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : local_reconstruction_condition a N f g) : local_reconstruction_condition (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint (ZMod p) → ℕ, a = fun v => 2 * n v := ⟨_, (twice_half_eq_of_even ha).symm⟩
  have h0 := weighted_order_sum_nonneg ha h
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_analytic_evaluation_pair n N id id (Set.injOn_id _)
  have hfg := analytic_evaluation_comparison (Set.injOn_id _) hG hs hs' hd h.1
  rw [← weighted_order_sum] at hfg
  have has_independent_restrictions : 2 * (G : ℤ) ≤ weighted_order_sum (fun v => 2 * n v) N f g := by
    by_cases e : f * y = g * x
    · exact (hfg.1 e).ge
    · linarith [hfg.2 e]
  have hw : (fun v => p * (2 * n v)) = fun v => 2 * (p * n v) := funext fun v => by ring
  have key := weighted_order_sum_expand (fun v => 2 * n v) N f g
  have hs1 := analytic_evaluation_expand hs
  have det_eq_weight_two_minor := analytic_evaluation_expand hs'
  rw [mul_tsub, Finset.mul_sum] at hs1
  rw [mul_add, Finset.mul_sum] at det_eq_weight_two_minor
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' = weighted_root_polynomial (fun v => p * n v) N id := by
    rw [weighted_root_polynomial_mul_prime, ← hd, map_sub, map_mul, map_mul]
  have hG' : p * G ≤ ∑ v ∈ N, p * n v := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left p hG
  refine ⟨by rw [ZMod.expand_card, ZMod.expand_card]; exact h.1.pow, fun f' g' h' => ?_⟩
  have gp := analytic_evaluation_comparison (Set.injOn_id _) hG' hs1 det_eq_weight_two_minor hd' h'
  rw [← weighted_order_sum] at gp
  rw [hw] at key ⊢
  rw [key]
  have := mul_le_mul_of_nonneg_left has_independent_restrictions (Int.natCast_nonneg p)
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · push_cast [gp.1 e]
    linarith
  · linarith [gp.2 e, Int.natCast_nonneg (p * G), Int.natCast_mul p G]
end Expand

end Ari_102.PrimeLocalAnalysis.PrimePolynomials
