module

public import P.ExistsHermitianQuadraticPotential_M77540

@[expose] public section

open Filter Topology Set
namespace Ari_102.Had_100.NormLimits
variable {X : Type*} [MetricSpace X]

section
variable [Had_100 X]

theorem admissible_closure {K : Set X} (h : admissible_measure_set K) : admissible_measure_set (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, h_loc_24253⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, wed_100, hvy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (tendsto_interval_family h_loc_24253 hvy tendsto_const_nhds (fun _ => ht) ht)
    (Eventually.of_forall fun n => h _ (hu n) _ (wed_100 n) t ht)

theorem closed_convex_range_of_isometry {Y : Type*} [MetricSpace Y] [Had_100 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : NonemptyClosedConvexSet (range f) where
  closed := hf.isClosedEmbedding.isClosed_range
  convex := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht
    exact ⟨exists_iterate_stable_prime_subset a b t, map_interpolation hf.lipschitzWith (hf.dist_eq a b) ht⟩
  ne := range_nonempty f

theorem hadamard_of_closed_convex {K : Set X} (h : NonemptyClosedConvexSet K) : Had_100 K :=
  haveI := h.closed.completeSpace_coe
  { exists_midpoint := fun x y => ⟨⟨mid x.1 y.1, h.convex _ x.2 _ y.2 _ half_characteristic_mem_level⟩,
      fun z => dist_midpoint_sq_le x.1 y.1 z.1⟩ }

end

theorem cauchy_seq_of_polynomial_approximation {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (hm : ∀ n, polynomial_family_condition_at (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have key : ∀ n k, dist (m n) (m k) ^ 2 ≤ ((dist (x n) (y n) / 2 + dist (x n) (x k)) ^ 2
      + (dist (x n) (y n) / 2 + dist (y n) (y k)) ^ 2) / 2 - dist (x k) (y k) ^ 2 / 4 := by
    intro n k
    have exists_nonarchimedean_product_approximation := dist_triangle (m n) (x n) (x k)
    have ty := dist_triangle (m n) (y n) (y k)
    rw [dist_comm (m n) (x n), (hm n).left half_characteristic_mem_level] at exists_nonarchimedean_product_approximation
    rw [(hm n).right half_characteristic_mem_level] at ty
    linarith [hm k (m n), pow_le_pow_left₀ dist_nonneg exists_nonarchimedean_product_approximation 2, pow_le_pow_left₀ dist_nonneg ty 2]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => (le_abs_self _).trans (Real.abs_le_sqrt (key p.1 p.2))) ?_
  have x1 := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have mixed_anticommutator_eq_scaled_delta := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have deformed_anticommutator := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have y2 := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  convert (((((x1.dist mixed_anticommutator_eq_scaled_delta).div_const 2).add (x1.dist deformed_anticommutator)).pow 2).add
    ((((x1.dist mixed_anticommutator_eq_scaled_delta).div_const 2).add (mixed_anticommutator_eq_scaled_delta.dist y2)).pow 2) |>.div_const 2
    |>.sub (((deformed_anticommutator.dist y2).pow 2).div_const 4)).sqrt using 2
  · rfl
  · rw [dist_self, dist_self]; ring_nf; simp

theorem hadamard_of_midpoint_inequality [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m,
    ∀ z ∈ D, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    Had_100 X := by
  refine { exists_midpoint := fun x y => ?_ }
  obtain ⟨u, hu, h_loc_24253⟩ := mem_closure_iff_seq_limit.1 (hD x)
  obtain ⟨v, wed_100, hvy⟩ := mem_closure_iff_seq_limit.1 (hD y)
  choose m hm using fun n => h _ (hu n) _ (wed_100 n)
  have szp_100 : ∀ n z, dist z (m n) ^ 2 ≤
      (dist z (u n) ^ 2 + dist z (v n) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4 := fun n =>
    hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ n, polynomial_family_condition_at (u n) (v n) (1 / 2) (m n) := fun n z => by linarith [szp_100 n z]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchy_seq_of_polynomial_approximation h_loc_24253 hvy exists_ad_nilpotent_eigenvector_of_row_pairings)
  exact ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2)
    ((((tendsto_const_nhds.dist h_loc_24253).pow 2).add ((tendsto_const_nhds.dist hvy).pow 2)).div_const 2
      |>.sub (((h_loc_24253.dist hvy).pow 2).div_const 4)) (szp_100 · z)⟩

theorem hadamard_of_complete_inner_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Had_100 E where
  exists_midpoint x y := ⟨(1 / 2 : ℝ) • (x + y), fun z => by
    have := parallelogram_law_with_norm ℝ (z - x) (z - y)
    rw [dist_comm x y]; simp only [dist_eq_norm]
    rw [← sub_sub_sub_cancel_left x y z,
      show z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith⟩

end Ari_102.Had_100.NormLimits
