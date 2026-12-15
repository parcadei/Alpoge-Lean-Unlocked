module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open Real

private lemma neg_log_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (max x y) = min (-log x) (-log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg (log_le_log hx h))]
  · rw [max_eq_left h, min_eq_left (neg_le_neg (log_le_log hy h))]

private lemma neg_log_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (min x y) = max (-log x) (-log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg (log_le_log hx h))]
  · rw [min_eq_right h, max_eq_right (neg_le_neg (log_le_log hy h))]

private lemma neg_log_min_div_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (min x y / max x y) = |-log x - -log y| := by
  rw [log_div (lt_min hx hy).ne' (lt_max_of_lt_left hx).ne', neg_sub, ← neg_neg (log (max x y)),
    neg_log_max hx hy, ← neg_neg (log (min x y)), neg_log_min hx hy, sub_neg_eq_add,
    neg_add_eq_sub, max_sub_min_eq_abs']

private lemma neg_log_max_product_reciprocal {x y β : ℝ} (hx : 0 < x) (hy : 0 < y) (hβ : 0 < β) :
    -log (max (x * y) (β / (x * y))) = min (-log x + -log y) (-log β - (-log x + -log y)) := by
  have hxy := mul_pos hx hy
  rw [neg_log_max hxy (div_pos hβ hxy), log_div hβ.ne' hxy.ne', log_mul hx.ne' hy.ne']
  congr 1 <;> ring

theorem weierstrass_real_bound : weierstrass_height_hypothesis_2 := by
  intro h_loc_16330 β p f hβ h_le_1699 hp hp3 eq_zero_of_rat_mul_integral hfp noe_100 h_loc_11455
  have h_loc_4270 : 0 < √β := sqrt_pos.mpr hβ
  have hf : ∀ k, 0 < f k := fun k => h_loc_4270.trans_le (noe_100 k).1
  have h_loc_23497 : log √β = log β / 2 := log_sqrt hβ.le
  have hn : 0 < -log β := neg_pos.mpr (log_neg hβ h_le_1699)
  have hi : ∀ k, ({-log (f (k + 2)), -log (f k)} : Multiset ℝ) =
      {|-log (f (k + 1)) - -log (f 1)|, min (-log (f (k + 1)) + -log (f 1))
        (-log β - (-log (f (k + 1)) + -log (f 1)))} := by
    intro k
    have h := congrArg (Multiset.map fun x => -log x) (h_loc_11455 k)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h
    rwa [neg_log_min_div_max (hf _) (hf _), neg_log_max_product_reciprocal (hf _) (hf _) hβ] at h
  have h1 : -log (f 1) ≤ -log β / 2 := by
    have := log_le_log h_loc_4270 (noe_100 1).1
    linarith
  rcases h_loc_16330 (-log β) p (fun k => -log (f k)) hn hp hp3 (by simp [eq_zero_of_rat_mul_integral]) (by simp [hfp])
      (neg_nonneg.mpr (log_nonpos (hf 1).le (noe_100 1).2)) h1 hi with h | ⟨hpos, hsum⟩
  · left
    intro k
    rw [← exp_log (hf k), neg_eq_zero.mp (h k), exp_zero]
  · right
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨matrix_comparison_of_local_data, analytic_bound_of_normalizer_reduction⟩ := hpos k hk
      refine ⟨(log_lt_log_iff h_loc_4270 (hf k)).mp (by linarith), ?_⟩
      exact (log_neg_iff (hf k)).mp (by linarith)
    · have height_bound_prod : 0 < ∏ k ∈ Finset.Ico 1 p, f k := Finset.prod_pos fun k _ => hf k
      refine log_injOn_pos (Set.mem_Ioi.mpr (pow_pos height_bound_prod _))
        (Set.mem_Ioi.mpr (pow_pos hβ _)) ?_
      have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      rw [log_pow, log_pow, log_prod fun k _ => (hf k).ne', Nat.cast_sub hp1]
      rw [Finset.sum_neg_distrib] at hsum
      push_cast
      linear_combination -hsum

end Corollaries_1
