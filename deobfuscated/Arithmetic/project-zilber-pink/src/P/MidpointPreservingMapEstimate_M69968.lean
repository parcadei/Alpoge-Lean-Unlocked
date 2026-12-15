module

public import P.IsIntegralOfPrimeLocalTests_M27881

@[expose] public section

open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteEnumeration_8

theorem midpoint_preserving_map_estimate {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [Had_100 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = Had_100.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = Had_100.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : ℕ → E) (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 (by norm_num)
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring] at h ⊢
    rw [pow_succ', Finset.sum_range_add, Finset.sum_range_add, mul_smul, mul_smul, smul_add, hf,
      smul_add, hf']
    refine (Had_100.dist_geodesic_le _ _ _ _ ⟨by norm_num, by norm_num⟩).trans ?_
    linarith [ih w w' fun l _ => h l (by omega), ih (w <| 2 ^ j + ·) (w' <| 2 ^ j + ·) fun l _ =>
      h _ (by omega)]

theorem midpoint_maps_comparison {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [Had_100 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = Had_100.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = Had_100.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : Fin (2 ^ j) → E) (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have := midpoint_preserving_map_estimate hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa [hl] using h ⟨l, hl⟩
  simpa [Finset.sum_range] using this

variable {X : Type*} [MetricConeWithPairing X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : ConeGramRealization X ι Γ)

theorem orthogonal_combination_norm_sq {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (ske_100 : Pairwise fun k l => matrix_family_bilinear_form (c.comb (b k)) (c.comb (b l)) = 0) :
    isi_100 (c.comb (∑ k, b k)) ^ 2 = ∑ k, isi_100 (c.comb (b k)) ^ 2 := by
  have hs : ∑ k, b k = ∑ k, (1 : ℝ≥0) • b k := by simp
  rw [MetricConeWithPairing.norm_sq_eq_step_sum, hs, c.pairing_linear_combination]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricConeWithPairing.matrix_family_pairing_comm, c.pairing_linear_combination, Fintype.sum_eq_single k fun l hl => by rw [ske_100 hl, mul_zero],
    MetricConeWithPairing.norm_sq_eq_step_sum]
  simp

theorem dist_comb_dyadic_sum_le (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, isi_100 (c.comb (b l)) ≤ N)
    (ske_100 : Pairwise fun k l => matrix_family_bilinear_form (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have hsum : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    ext
    simp [Finset.sum_add_distrib, mul_add]
  rw [hsum, c.weierstrass_operator_add]
  refine (MetricConeWithPairing.dist_add_le_norm _ _).trans ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  rw [c.valuation_witness_smul, MetricConeWithPairing.gauss_valuation_smul, mul_pow, orthogonal_combination_norm_sq c b ske_100]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    pow_le_pow_left₀ dist_nonneg (hN l) 2) (by positivity)).trans_eq ?_
  simp
  field_simp

end Ari_102.number_field_zeta_condition.FiniteEnumeration_8
