import P.Bounded_M85888

noncomputable section
namespace w_arith.F
open NumberField Module

section
variable {F : Type} [Field F] [NumberField F]

private theorem abc_height_zero : AbcStatement_1.ht (0 : F) = 0 := by
  simp [AbcStatement_1.ht]

private theorem abc_height_one : AbcStatement_1.ht (1 : F) = 0 := by
  simp [AbcStatement_1.ht]

private theorem abc_height_neg_one : AbcStatement_1.ht (-1 : F) = 0 := by
  simp [AbcStatement_1.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private theorem ne_zero_one_neg_one_of_height (X : F) (h : 5 ≤ AbcStatement_1.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [abc_height_zero] at h; norm_num at h
  · rw [abc_height_one] at h; norm_num at h
  · rw [abc_height_neg_one] at h; norm_num at h

private theorem map_bounded_degree_map (φ : F →+* ℂ) (X : F) : φ (exists_bounded_degree_map X) = chart_eval_hom (φ X) := by
  simp only [exists_bounded_degree_map, chart_eval_hom, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]

private theorem map_iterate_bounded_degree_map (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (exists_bounded_degree_map^[k] X) = chart_eval_hom^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_bounded_degree_map, ih]

private theorem card_infinite_places_le_finrank_1 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h

private theorem iterate_bound_at_infinite_places (x : F) (hC : ideal_class_bound) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖chart_eval_hom^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra eva_108
  push_neg at eva_108
  choose g hg using fun i : Fin (finrank ℚ F + 1) => eva_108 (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have wed_100 : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne wed_100 with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := card_infinite_places_le_finrank_1 (F := F)
  omega

end

private theorem two_mul_sixteen_pow_le_exp (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have spe_100 : (16 : ℝ) ≤ Real.exp 3 := by
    have h_loc_8971 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr

section
variable {F : Type} [Field F] [NumberField F]

private theorem height_iterate_bounds (hH : transformed_height_within_five_of_double) (hN : logarithmic_radical_map_le) (x : F) (hx : 5 ≤ AbcStatement_1.ht x) (k : ℕ) :
    5 ≤ AbcStatement_1.ht (exists_bounded_degree_map^[k] x) ∧ AbcStatement_1.ht x ≤ AbcStatement_1.ht (exists_bounded_degree_map^[k] x) ∧
    AbcStatement_1.ht (exists_bounded_degree_map^[k] x) + 5 ≤ 2 ^ k * (AbcStatement_1.ht x + 5) ∧
    AbcStatement_1.ht x - AbcStatement_1.logarithmicRadical_1 x - 7 * k ≤ AbcStatement_1.ht (exists_bounded_degree_map^[k] x) - AbcStatement_1.logarithmicRadical_1 (exists_bounded_degree_map^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, height_linear_forms_le, h_loc_20176⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := ne_zero_one_neg_one_of_height _ h5
    have h_le_7456 := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [h_le_7456.1], by linarith [h_le_7456.1], ?_, by linarith [h_le_7456.1, hN']⟩
    rw [pow_succ]
    linarith [h_le_7456.2]

end

theorem finite_ideal_condition_1 : ideal_height_condition_10 := by
  unfold ideal_height_condition_10 Bounded_1
  intro hH hN hC F _ _ x δ prime_bound_le hδ1 h_loc_1568 hx
  obtain ⟨k, hk, hw⟩ := iterate_bound_at_infinite_places x hC
  obtain ⟨h5, hle, height_linear_forms_le, h_loc_20176⟩ := height_iterate_bounds hH hN x hx k
  obtain ⟨h0, h1, -⟩ := ne_zero_one_neg_one_of_height _ h5
  refine ⟨exists_bounded_degree_map^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (exists_bounded_degree_map^[k] x), map_iterate_bounded_degree_map]
    exact (hw w).trans (two_mul_sixteen_pow_le_exp _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ AbcStatement_1.ht x + 5 := by linarith
    have h_loc_4741 : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : AbcStatement_1.ht (exists_bounded_degree_map^[k] x) ≤ 2 ^ finrank ℚ F * (AbcStatement_1.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right h_loc_4741 hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * AbcStatement_1.ht (exists_bounded_degree_map^[k] x) ≤ δ * (AbcStatement_1.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * AbcStatement_1.ht (exists_bounded_degree_map^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (AbcStatement_1.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (AbcStatement_1.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * AbcStatement_1.ht x := mul_nonneg prime_bound_le (by linarith)
    nlinarith

end w_arith.F
