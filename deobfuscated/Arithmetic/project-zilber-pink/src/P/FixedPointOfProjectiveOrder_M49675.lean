module
public import P.NormKroneckerEqMul_M21198
public import P.PrimePowPos_M54024

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace com_125.polynomial_map_family_condition
open Ari_102 Ari_102.PrimeLocalAnalysis

section Field
variable {k : Type} [Field k]

theorem fixed_point_of_projective_order {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (wed_100 : projective_polynomial_combination v f g = 0 ∨ finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) ≠ 0) : rational_map_apply f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (polynomial_pair_index f g) = 0 := by
      rcases wed_100 with wed_100 | wed_100
      · simp only [PolynomialEvaluation_2.projective_combination_infty_1] at wed_100
        simp [wed_100]
      · simp only [PolynomialEvaluation_2.projective_combination_infty_1, PolynomialEvaluation_2.order_infty_eq_sub_nat_degree] at wed_100
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [rational_map_apply, tangent_minor_cross_identity, hf]
  | coe v =>
    have scaled_root_bound : g.eval v - v * f.eval v = 0 := by
      rcases wed_100 with wed_100 | wed_100
      · simp only [PolynomialEvaluation_2.projective_combination_coe] at wed_100
        have := congrArg (Polynomial.eval v) wed_100
        simpa using this
      · simp only [PolynomialEvaluation_2.projective_combination_coe, PolynomialEvaluation_2.finite_place_order_eq_multiplicity] at wed_100
        have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero wed_100)).2
        simpa [IsRoot] using hr
    have hf : f.eval v ≠ 0 := by
      intro eq_zero_of_rat_mul_integral
      have hg0 : g.eval v = 0 := by rw [eq_zero_of_rat_mul_integral, mul_zero, sub_zero] at scaled_root_bound; exact scaled_root_bound
      obtain ⟨u, w, huw⟩ := h
      have := congrArg (Polynomial.eval v) huw
      simp [eq_zero_of_rat_mul_integral, hg0] at this
    have hg : g.eval v = v * f.eval v := sub_eq_zero.mp scaled_root_bound
    have hl : rational_map_apply f g (v : OnePoint k) = tangent_minor_cross_identity (f.eval v) (g.eval v) := rfl
    rw [hl, tangent_minor_cross_identity, if_neg hf, hg, mul_div_assoc, div_self hf, mul_one]

theorem diagonal_order_of_not_fixed {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (wed_100 : rational_map_apply f g v ≠ v) : submodule_le_of_prime_scale a v v f g = -(a : ℤ) := by
  have h0 : projective_polynomial_combination v f g ≠ 0 := fun h0 => wed_100 (fixed_point_of_projective_order h (Or.inl h0))
  have h1 : finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) = 0 := by
    by_contra h1
    exact wed_100 (fixed_point_of_projective_order h (Or.inr h1))
  rw [PolynomialEvaluation_2.projective_combination_degree_bound a v v h0, h1]
  omega

open Classical in
theorem weighted_order_fixed_point_bound (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    weighted_order_sum a N f g ≤ ∑ v ∈ N with rational_map_apply f g v = v, (a v : ℤ) - ∑ v ∈ N with rational_map_apply f g v ≠ v, (a v : ℤ) -
      2 * polynomial_pair_index f g := by
  unfold weighted_order_sum weighted_order_difference
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => rational_map_apply f g v = v)]
  have h1 : ∑ v ∈ N with rational_map_apply f g v = v, submodule_le_of_prime_scale (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with rational_map_apply f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => PolynomialEvaluation_2.local_order_le_cutoff _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ rational_map_apply f g v = v, submodule_le_of_prime_scale (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ rational_map_apply f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v wed_100 => diagonal_order_of_not_fixed h (a v) (Finset.mem_filter.mp wed_100).2
  rw [h2, Finset.sum_neg_distrib]
  linarith

open Classical in
theorem card_fixed_points_le_index_succ (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => rational_map_apply f g v = v).card ≤ polynomial_pair_index f g + 1 := by
  set D := polynomial_pair_index f g with h_arg_1973
  set q := g - f * X with hq
  have tan_101 : q ≠ 0 := sub_ne_zero.mpr hX
  have h_loc_4093 := PolynomialEvaluation_2.nat_degree_le_pair_index f g
  have h_mem_12 := PolynomialEvaluation_2.nat_degree_right_le_pair_index f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := by
    intro M hM
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  have h_le_7266 : q.natDegree ≤ D + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
  have bounded_field_representation_one : ∀ v ∈ N.filter fun v => rational_map_apply f g v = v, 1 ≤ finite_place_order v (D + 1) q := by
    intro v wed_100
    have hfix := (Finset.mem_filter.mp wed_100).2
    induction v using OnePoint.rec with
    | infty =>
      have hf : f.coeff D = 0 := by
        by_contra hf
        have hl : rational_map_apply f g OnePoint.infty = tangent_minor_cross_identity (f.coeff D) (g.coeff D) := rfl
        rw [hl, tangent_minor_cross_identity, if_neg hf] at hfix
        exact OnePoint.coe_ne_infty _ hfix
      have h_le_2029 : q.natDegree ≤ D := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro M hM
        obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with h_loc_17268 | h_loc_17268
        · rw [hcoeff M (by omega), ← h_loc_17268, hf, neg_zero]
        · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
      rw [PolynomialEvaluation_2.order_infty_eq_sub_nat_degree]
      omega
    | coe v =>
      have hl : rational_map_apply f g (v : OnePoint k) = tangent_minor_cross_identity (f.eval v) (g.eval v) := rfl
      have hf : f.eval v ≠ 0 := by
        intro eq_zero_of_rat_mul_integral
        rw [hl, tangent_minor_cross_identity, if_pos eq_zero_of_rat_mul_integral] at hfix
        exact OnePoint.coe_ne_infty _ hfix.symm
      rw [hl, tangent_minor_cross_identity, if_neg hf, OnePoint.coe_eq_coe] at hfix
      have hg : g.eval v = v * f.eval v := (div_eq_iff hf).mp hfix
      rw [PolynomialEvaluation_2.finite_place_order_eq_multiplicity]
      apply Nat.one_le_iff_ne_zero.mpr
      apply Nat.pos_iff_ne_zero.mp
      apply (rootMultiplicity_pos tan_101).mpr
      simp [hq, IsRoot, hg, mul_comm]
  calc (N.filter fun v => rational_map_apply f g v = v).card
      = ∑ v ∈ N.filter (fun v => rational_map_apply f g v = v), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ v ∈ N.filter (fun v => rational_map_apply f g v = v), finite_place_order v (D + 1) q := Finset.sum_le_sum bounded_field_representation_one
    _ ≤ D + 1 := PolynomialEvaluation_2.sum_finite_place_order_le_degree tan_101 h_le_7266 _

theorem ne_mul_x_of_index_zero {f g : k[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g = 0) : g ≠ f * X := by
  rintro rfl
  have h1 : IsCoprime f (f * X ^ 1) := by rwa [pow_one]
  have := PolynomialEvaluation_2.pair_index_mul_x_pow h1
  rw [pow_one] at this
  omega

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem frobenius_pow_eq_expand (f : (ZMod p)[X]) (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

private theorem rational_map_frobenius_pow (f g : (ZMod p)[X]) (i : ℕ) : rational_map_apply (f ^ p ^ i) (g ^ p ^ i) = rational_map_apply f g := by
  rw [frobenius_pow_eq_expand, frobenius_pow_eq_expand, PrimePolynomials.rational_map_expand_prime_pow]

private theorem index_pos_of_wronskian_ne_zero {f g : (ZMod p)[X]} (hW : wronskian f g ≠ 0) : 1 ≤ polynomial_pair_index f g := by
  have := PolynomialEvaluation_2.wronskian_degree_bound hW
  omega

theorem exists_separable_frobenius_decomposition {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ polynomial_pair_index f₀ g₀ ∧ polynomial_pair_index f g = p ^ r * polynomial_pair_index f₀ g₀ ∧ rational_map_apply f g = rational_map_apply f₀ g₀ ∧
      ∀ v, finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) = p ^ r * finite_place_order v (polynomial_pair_index f₀ g₀) (projective_polynomial_combination v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := PolynomialEvaluation_2.siegel_family_monic_estimate h hD
  have h1 := index_pos_of_wronskian_ne_zero hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, h1, PolynomialEvaluation_2.polynomial_pair_index_pow _ _ _, rational_map_frobenius_pow _ _ _, ?_⟩
  intro v
  exact PolynomialEvaluation_2.finite_place_order_frobenius h₀ (by omega) r v

private theorem projective_combination_ne_zero_2 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0)
    (v : OnePoint (ZMod p)) : projective_polynomial_combination v f g ≠ 0 :=
  fun hl => hD (PolynomialEvaluation_2.pair_index_zero_of_combination_zero h hl)

theorem weighted_order_sum_le_card_sub (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    weighted_order_sum a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have h1 := index_pos_of_wronskian_ne_zero hW
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have exists_weighted_homogeneous_monic_relation := PolynomialEvaluation_2.polynomial_pair_index_pow f₀ g₀ (p ^ r)
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : polynomial_pair_index (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [exists_weighted_homogeneous_monic_relation]; exact (Nat.mul_pos hpr (by omega)).ne'
  have h_loc_1282 := PolynomialEvaluation_2.sum_projective_orders_bound hW N
  have h_loc_5629 : ∀ v ∈ N, submodule_le_of_prime_scale (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ((p ^ r : ℕ) : ℤ) * (finite_place_order v (polynomial_pair_index f₀ g₀) (projective_polynomial_combination v f₀ g₀) : ℤ) := by
    intro v _
    simp only [id]
    rw [PolynomialEvaluation_2.projective_combination_degree_bound _ _ _ (projective_combination_ne_zero_2 hFG hD v),
      PolynomialEvaluation_2.finite_place_order_frobenius h (by omega) r v]
    push_cast
    rcases le_total (a v : ℤ) ((p : ℤ) ^ r * (finite_place_order v (polynomial_pair_index f₀ g₀) (projective_polynomial_combination v f₀ g₀) : ℤ)) with hc | hc
    · exact (min_le_left _ _).trans hc
    · exact (min_le_right _ _).trans (by linarith)
  unfold weighted_order_sum weighted_order_difference
  have hsum := Finset.sum_le_sum h_loc_5629
  rw [← Finset.mul_sum] at hsum
  have h_loc_12778 : (∑ v ∈ N, (finite_place_order v (polynomial_pair_index f₀ g₀) (projective_polynomial_combination v f₀ g₀) : ℤ)) + 2 ≤ 2 * polynomial_pair_index f₀ g₀ + N.card := by
    exact_mod_cast h_loc_1282
  rw [exists_weighted_homogeneous_monic_relation]
  push_cast at hsum ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

theorem weighted_order_sum_le_degree_correction (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    weighted_order_sum a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * polynomial_pair_index f₀ g₀ := by
  unfold weighted_order_sum weighted_order_difference
  rw [PolynomialEvaluation_2.polynomial_pair_index_pow]
  have := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    PolynomialEvaluation_2.local_order_le_cutoff (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)
  push_cast
  linarith

theorem frobenius_weighted_order_le (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : polynomial_pair_index f₀ g₀ = 1) :
    weighted_order_sum a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have exists_weighted_homogeneous_monic_relation : polynomial_pair_index (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    rw [PolynomialEvaluation_2.polynomial_pair_index_pow, h1, mul_one]
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : polynomial_pair_index (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [exists_weighted_homogeneous_monic_relation]; exact hpr.ne'
  unfold weighted_order_sum weighted_order_difference
  rw [exists_weighted_homogeneous_monic_relation]
  push_cast
  have h_loc_5629 : ∀ v ∈ N, submodule_le_of_prime_scale (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      min (a v : ℤ) (2 * (p : ℤ) ^ r - a v) := by
    intro v _
    simp only [id]
    rw [PolynomialEvaluation_2.projective_combination_degree_bound _ _ _ (projective_combination_ne_zero_2 hFG hD v)]
    have ho := PolynomialEvaluation_2.projective_order_le hFG hD v
    rw [exists_weighted_homogeneous_monic_relation] at ho
    have ho' : (finite_place_order v (p ^ r) (projective_polynomial_combination v (f₀ ^ p ^ r) (g₀ ^ p ^ r)) : ℤ) ≤ (p : ℤ) ^ r := by exact_mod_cast ho
    rw [exists_weighted_homogeneous_monic_relation]
    exact min_le_min le_rfl (by linarith)
  linarith [Finset.sum_le_sum h_loc_5629]

end Frobenius

end com_125.polynomial_map_family_condition
