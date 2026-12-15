module

public import P.IsIntegralOfPrimeLocalTests_M27881

@[expose] public section

open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteEnumeration_8

theorem midpoint_preserving_map_estimate {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [Had_100 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = Had_100.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = Had_100.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : ℕ → E)
    (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 Nat.one_pos
  | succ j ih =>
    have low := ih w w' fun l hl => h l (by omega)
    have high := ih (fun l => w (2 ^ j + l)) (fun l => w' (2 ^ j + l)) fun l hl => h _ (by omega)
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega, Finset.sum_range_add, Finset.sum_range_add, pow_succ', mul_smul,
      mul_smul, smul_add ((1 / 2 : ℝ≥0) ^ j), smul_add ((1 / 2 : ℝ≥0) ^ j), hf, hf']
    refine (Had_100.dist_geodesic_le _ _ _ _ (by norm_num)).trans ?_
    linarith

theorem midpoint_maps_comparison {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [Had_100 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = Had_100.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = Had_100.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : Fin (2 ^ j) → E)
    (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have main := midpoint_preserving_map_estimate hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa only [dite_eq_left hl] using h ⟨l, hl⟩
  simpa only [Finset.sum_range, Fin.is_lt, dite_eq_left, Fin.eta] using main

variable {X : Type*} [MetricConeWithPairing X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : ConeGramRealization X ι Γ)

theorem orthogonal_combination_norm_sq {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (ske_100 : Pairwise fun k l => matrix_family_bilinear_form (c.comb (b k)) (c.comb (b l)) = 0) :
    isi_100 (c.comb (∑ k, b k)) ^ 2 = ∑ k, isi_100 (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, matrix_family_bilinear_form (c.comb (∑ k, b k)) (c.comb a) = ∑ k, matrix_family_bilinear_form (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.pairing_linear_combination 1 b a
  rw [MetricConeWithPairing.norm_sq_eq_step_sum, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricConeWithPairing.matrix_family_pairing_comm, lin, MetricConeWithPairing.norm_sq_eq_step_sum]
  exact Finset.sum_eq_single k (fun l _ hl => ske_100 hl) fun hk => absurd (Finset.mem_univ k) hk

theorem dist_comb_dyadic_sum_le (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, isi_100 (c.comb (b l)) ≤ N) (ske_100 : Pairwise fun k l => matrix_family_bilinear_form (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : isi_100 (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
    rw [orthogonal_combination_norm_sq c b ske_100]
    refine (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ dist_nonneg (hN l) 2).trans_eq ?_
    simp
  rw [split, c.weierstrass_operator_add, c.valuation_witness_smul]
  refine (MetricConeWithPairing.dist_add_le_norm _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [MetricConeWithPairing.gauss_valuation_smul, mul_pow]
  refine (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [one_div, inv_pow]
  field_simp

end Ari_102.number_field_zeta_condition.FiniteEnumeration_8
