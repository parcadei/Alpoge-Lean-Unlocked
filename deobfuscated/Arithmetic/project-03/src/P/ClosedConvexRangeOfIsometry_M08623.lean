module

public import P.ExistsHermitianQuadraticPotential_M77540

@[expose] public section

open Filter Topology Set
namespace Ari_102.Had_100.NormLimits
variable {X : Type*} [MetricSpace X]

section
variable [Had_100 X]

theorem admissible_closure {K : Set X} (h : admissible_measure_set K) : admissible_measure_set (closure K) := by
  intro a ha b hb t ht
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 ha
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_seq_limit.1 hb
  exact mem_closure_iff_seq_limit.2 ⟨fun n => exists_iterate_stable_prime_subset (x n) (y n) t, fun n => h _ (hx n) _ (hy n) t ht,
    tendsto_interval_family hxa hyb tendsto_const_nhds (fun _ => ht) ht⟩

theorem closed_convex_range_of_isometry {Y : Type*} [MetricSpace Y] [Had_100 Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    NonemptyClosedConvexSet (range f) := by
  refine ⟨hf.isClosedEmbedding.isClosed_range, ?_, range_nonempty f⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ t ht
  exact ⟨exists_iterate_stable_prime_subset x y t, map_interpolation hf.lipschitzWith (hf.dist_eq x y) ht⟩

theorem hadamard_of_closed_convex {K : Set X} (h : NonemptyClosedConvexSet K) : Had_100 K where
  toCompleteSpace := h.closed.completeSpace_coe
  exists_midpoint x y := ⟨⟨mid (x : X) y, h.convex _ x.2 _ y.2 _ half_characteristic_mem_level⟩, fun z => dist_midpoint_sq_le (x : X) y z⟩

end

theorem cauchy_seq_of_polynomial_approximation {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hm : ∀ n, polynomial_family_condition_at (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have p₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have p₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have d₁ := (hx.dist hy).comp p₁
  have d₂ := (hx.dist hy).comp p₂
  have hlim := ((((((d₁.div_const 2).add ((hx.comp p₁).dist (hx.comp p₂))).pow 2).add
    (((d₁.div_const 2).add ((hy.comp p₁).dist (hy.comp p₂))).pow 2)).div_const 2).sub
    ((d₂.pow 2).div_const 4)).sqrt
  rw [dist_self, dist_self, show ((dist a b / 2 + 0) ^ 2 + (dist a b / 2 + 0) ^ 2) / 2 - dist a b ^ 2 / 4 = 0 by ring,
    Real.sqrt_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le ?_) hlim
  have h₁ : dist (m n.1) (x n.2) ≤ dist (x n.1) (y n.1) / 2 + dist (x n.1) (x n.2) := by
    linarith [(hm n.1).le_convolution_shift half_characteristic_mem_level, dist_triangle_left (m n.1) (x n.2) (x n.1)]
  have h₂ : dist (m n.1) (y n.2) ≤ dist (x n.1) (y n.1) / 2 + dist (y n.1) (y n.2) := by
    linarith [(hm n.1).dist_right_le_of_interpolation half_characteristic_mem_level, dist_triangle (m n.1) (y n.1) (y n.2)]
  simp only [Function.comp]
  linarith [hm n.2 (m n.1), pow_le_pow_left₀ dist_nonneg h₁ 2, pow_le_pow_left₀ dist_nonneg h₂ 2]

theorem hadamard_of_midpoint_inequality [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : Had_100 X := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 (hD a)
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_seq_limit.1 (hD b)
  choose m hm using fun n => h _ (hx n) _ (hy n)
  have hm' : ∀ n z, dist z (m n) ^ 2 ≤ (dist z (x n) ^ 2 + dist z (y n) ^ 2) / 2 - dist (x n) (y n) ^ 2 / 4 :=
    fun n z => hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop)) z
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchy_seq_of_polynomial_approximation (m := m) hxa hyb fun n z => by linarith [hm' n z])
  refine ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2) ?_ fun n => hm' n z⟩
  exact ((((tendsto_const_nhds.dist hxa).pow 2).add ((tendsto_const_nhds.dist hyb).pow 2)).div_const 2).sub
    (((hxa.dist hyb).pow 2).div_const 4)

theorem hadamard_of_complete_inner_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Had_100 E := ⟨fun x y => ⟨midpoint ℝ x y, fun z => by
  linarith [EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z x y]⟩⟩

end Ari_102.Had_100.NormLimits
