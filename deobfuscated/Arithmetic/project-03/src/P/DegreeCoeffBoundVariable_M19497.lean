module
public import P.Sized_M75717

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem relative_degree_unique {d e : ℕ} {x : relative_polynomial g} (hd : relative_degree_bound_2 d x)
    (he : relative_degree_bound_2 e x) (hx : x ≠ 0) : d = e := by
  by_contra hde
  have hs : ∀ k ∈ ({d, e} : Finset ℕ), relative_degree_bound_2 k (if k = d then x else -x) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hd
    · rw [Finset.mem_singleton.1 hk]
      have h := he.period_degree_nat_mul (-1)
      simpa [Ne.symm hde] using h
  have hsum : ∑ k ∈ ({d, e} : Finset ℕ), (if k = d then x else -x) = 0 := by
    simp [Finset.sum_pair hde, Ne.symm hde]
  have h := relative_degree_bound_2.integral_relation_of_relatively_closed hs hsum d (Finset.mem_insert_self _ _)
  simp only [↓reduceIte] at h
  exact hx h

private theorem weighted_sum_le_second_iterate {G : ℕ → ℕ} (hG : Num_100 G) (s : ℕ) : 1 ≤ G^[2] s ∧ s ≤ G^[2] s := by
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  constructor <;> linarith [hle s, hle (G s)]

private theorem degree_coeff_bound_variable {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded_1 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem bounded_zero_1 {σ : Type} (b : ℕ) : Bounded_1 b (0 : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_zero]; exact Nat.zero_le _, by simp⟩

private theorem exists_weighted_homogeneous_polynomial_1 {P : WeightedGenerators g M} {d n : ℕ} (hn : 0 < n) {F : polynomial_index_space_1 g}
    (hF : period_degree_condition d F) {y : P.η} (hy : P.gen y = n * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F) :
    ∃ W : MvPolynomial P.sta_100 ℤ, W.IsWeightedHomogeneous P.weighted_norm_mul_le d ∧ (W = 0 ∨ W = X (Sum.inr y)) ∧
      aeval P.standard_monomial W = n * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F := by
  by_cases h0 : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F = 0
  · exact ⟨0, isWeightedHomogeneous_zero _ _ _, Or.inl rfl, by rw [map_zero, h0, mul_zero]⟩
  · have hn' : (n : relative_polynomial g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (relative_polynomial g))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn.ne')
    have eva_108 : P.gen y ≠ 0 := by
      rw [hy]
      exact mul_ne_zero hn' h0
    have hfr : relative_degree_bound_2 d (P.gen y) := by
      rw [hy]
      exact_mod_cast (relative_degree_algebra_map hF).period_degree_nat_mul n
    have hwt : P.wt y = d := relative_degree_unique (P.generator_weight_condition y) hfr eva_108
    refine ⟨X (Sum.inr y), ?_, Or.inr rfl, by rw [aeval_X]; exact hy⟩
    have h := isWeightedHomogeneous_X ℤ P.weighted_norm_mul_le (Sum.inr y : P.sta_100)
    rwa [show P.weighted_norm_mul_le (Sum.inr y) = d from hwt] at h

theorem exists_weighted_frame_polynomials {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {P : WeightedGenerators g M} {s : ℕ}
    (hP : WeightedGeneratorSizeBound P s) (hlo_168 : polynomial_level_condition g M) :
    ∃ c : ℕ, 0 < c ∧ c ≤ G^[2] s ∧ ∃ W : Frame g M → MvPolynomial P.sta_100 ℤ,
      (∀ f, (W f).IsWeightedHomogeneous P.weighted_norm_mul_le (matrix_size_bound_3 g) ∧ Bounded_1 (G^[2] s) (W f)) ∧
      (∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f)) ∧
      ∃ D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ,
        (∀ E, (D E).IsWeightedHomogeneous P.weighted_norm_mul_le (g + 2) ∧ Bounded_1 (G^[2] s) (D E)) ∧
        ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E) := by
  obtain ⟨n, hn, hns, hf, hE⟩ := hP.filtered_piece_le_homogeneous_image
  choose adic_matrix_lifting_of_estimates hyf using hf
  choose specialized_y_eq_d h_loc_18099 using hE
  choose W hW using fun f => exists_weighted_homogeneous_polynomial_1 hn (frame_index_degree_1 M f) (hyf f)
  choose D hD using fun E => exists_weighted_homogeneous_polynomial_1 hn (period_degree_of_rank_index_polynomial M E) (h_loc_18099 E)
  obtain ⟨h1, hs⟩ := weighted_sum_le_second_iterate hG s
  have hb : ∀ (V : MvPolynomial P.sta_100 ℤ) (y : P.η), (V = 0 ∨ V = X (Sum.inr y)) → Bounded_1 (G^[2] s) V := by
    rintro V y (rfl | rfl)
    · exact bounded_zero_1 _
    · exact degree_coeff_bound_variable h1 _
  exact ⟨n, hn, hns.trans hs, W, fun f => ⟨(hW f).1, hb _ _ (hW f).2.1⟩, fun f => (hW f).2.2,
    D, fun E => ⟨(hD E).1, hb _ _ (hD E).2.1⟩, fun E => (hD E).2.2⟩

end w_arith.AbelianHeights_1.PolynomialRelations_11
