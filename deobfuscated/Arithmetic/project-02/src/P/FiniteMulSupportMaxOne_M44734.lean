module
public import P.HomogeneousSystemBoundOfEmptyIndex_M72861
public import P.AlmostAllPlacesEqOne_M00253
public import P.FiniteMulSupportMaxOne_M26156
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1 GeneratedCotangent_1 GeneratedCotangent_1.ArithmeticExtensions_2

private theorem finite_mul_support_max_one_1 {F : Type} [Field F] [NumberField F] (θ : F) :
    (Function.mulSupport fun w : FinitePlace F => max 1 (w θ)).Finite := by
  by_cases h0 : θ = 0
  · simp [h0]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, max_self])

private theorem one_le_height_factor_1 (r g n : ℕ) (t : ℝ) :
    1 ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 t ^ g) ^ n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by have := r.cast_nonneg (α := ℝ); linarith) (one_le_pow₀ one_le_two))
    (one_le_pow₀ (le_max_left _ _)))

private theorem height_le_sum_place_bounds {F : Type} [Field F] [NumberField F] {r g n m : ℕ} (hr : r + 1 ≤ m)
    (hn : n ≤ m) (hg : g ≤ m) (θ : F) :
    ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) +
      ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) ≤
      2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ θ) := by
  have h_ne_zero_861 : (0 : ℝ) < r + 1 := by positivity
  have hB0 : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  have hc0 : 0 ≤ Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 := by
    have h1 : 0 ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have commute_adjoin_of_commute_pow : Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 ≤ 2 * m := by
    have h1 := Real.log_le_sub_one_of_pos h_ne_zero_861
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h3 : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
    have h4 : (g : ℝ) ≤ m := by exact_mod_cast hg
    have h5 : (0 : ℝ) ≤ g := g.cast_nonneg
    nlinarith
  have h_le_7367 : ∀ w : InfinitePlace F,
      Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
        n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) + (n * g) * Real.posLog (w θ) := by
    intro w
    have hw0 : 0 ≤ w θ := by rw [InfinitePlace.coe_apply]; exact w.1.nonneg θ
    have h1 : (0 : ℝ) < max 1 (w θ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [Real.log_pow, Real.log_mul (mul_pos h_ne_zero_861 hB0).ne' (pow_pos h1 g).ne',
      Real.log_mul h_ne_zero_861.ne' hB0.ne', Real.log_pow, Real.log_pow,
      ← Real.posLog_eq_log_max_one hw0]
    push_cast
    ring
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
      n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) * finrank ℚ F +
        (n * g) * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) := by
    simp_rw [h_le_7367]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsupp : Function.HasFiniteSupport fun w : FinitePlace F => Real.posLog (w θ) := by
    refine (finite_mul_support_max_one_1 θ).subset fun w hw => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    exact hw (by rw [Real.posLog_eq_log_max_one hw0, h, Real.log_one])
  have hB : ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) =
      ((g * n : ℕ) : ℝ) * ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
    rw [mul_finsum' _ _ hsupp]
    refine finsum_congr fun w => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    rw [Real.log_pow, ← Real.posLog_eq_log_max_one hw0]
  have hH := NumberField.logHeight₁_eq θ
  have hA1 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hB1 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hg' : (g : ℝ) ≤ m := by exact_mod_cast hg
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hconst : (n : ℝ) * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) ≤ 2 * (m + 1) ^ 2 := by
    nlinarith
  have hng : (n : ℝ) * g ≤ 2 * (m + 1) ^ 2 := by nlinarith
  have hconst' := mul_le_mul_of_nonneg_right hconst has_matrix_derivative_at_ratio
  have h_loc_8635 := mul_le_mul_of_nonneg_right hng (add_nonneg hA1 hB1)
  rw [hA, hB, hH]
  push_cast
  nlinarith

theorem homogeneous_family_degree_bound {G : ℕ → ℕ} (h_le_5518 : uniform_arithmetic_bounds_1 G (faltings_coset_bound G)) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {h_arg_4678 : Type} [Fintype h_arg_4678]
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ) (hD : LogCotangent_1.effective_coset_condition_1 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_ne_208 : z o = 1) (ho : ω.Λ o = ∅)
    (hz : ∀ i, aeval z (ρ i) = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (m : ℕ)
    (hm : ∀ i ∉ T, Bounded_1 m (coordinate_polynomials_1 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l) (h_loc_6906 : x h_mem_467 = algebraMap k F θ)
    (hcov : ∀ i, i = h_mem_467 ∨ ∃ l, i = definable_exists_of_reindexing l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (wed_100 : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (coordinate_polynomials_1 i)) = 0)
    (h_loc_17048 : ∀ s, w_arith.AmpleCotangent_1.Tangent_1 ρ z (fun l => v s (definable_exists_of_reindexing l))) {n : ℕ} (ν : Fin n ≃ T)
    (I₀ : Fin n → Fin ω.g) (hI₀ : indexed_vector_family_1 ω.generated_cotangent_of_homogeneous_system z o v definable_exists_of_reindexing ν I₀ ≠ 0)
    (stable_subspace_of_commuting_span : ¬ Exceptional_1 (G (EffectiveForm_1.growth_step G m)) fun t : T => x t) :
    logHeight (indexed_vector_family_1 ω.generated_cotangent_of_homogeneous_system z o v definable_exists_of_reindexing ν) ≤
      1 / ((EffectiveForm_1.growth_step G m : ℝ) + 1) *
          (5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (algebraMap k F θ) + m ^ 2 * finrank ℚ F) +
        faltings_coset_bound G (EffectiveForm_1.growth_step G m) (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ (algebraMap k F θ)) + ω.filtered_finite_place_log_norm_sum z := by
  classical
  have hr : r + 1 ≤ m := hD.generated_cotangent_of_homogeneous_system.succ_rank_le_genus.trans hgm
  have hn : n ≤ m := by
    have h1 := Fintype.card_congr ν
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    have h2 := T.card_le_univ
    omega
  choose a ha using fun w : InfinitePlace F =>
    homogeneous_system_bound_of_empty_index ω hD z o h_ne_208 ho hz T x definable_exists_of_reindexing v h_loc_17048 ν I₀ hI₀ w.1
  choose b hb using fun w : FinitePlace F =>
    homogeneous_system_bound_of_empty_index ω hD z o h_ne_208 ho hz T x definable_exists_of_reindexing v h_loc_17048 ν I₀ hI₀ w.1
  have hna : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w p q => FinitePlace.add_le w p q
  have hfin := finite_mul_support_max_one_1 (algebraMap k F θ)
  have h_loc_14536 := place_family_estimate (indexed_vector_family_1 ω.generated_cotangent_of_homogeneous_system z o v definable_exists_of_reindexing ν) I₀ hI₀
    (coordinate_minor (augmented_ratio_coordinates T x z) (extended_evaluation_vector T v definable_exists_of_reindexing z)) (fun J t => augmented_ratio_coordinates T x z (J t)) a b
    (fun w => (ha w).1) (fun w => (hb w).1) (fun w t => (hb w).2.1 t)
    (fun w : InfinitePlace F =>
      (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w (algebraMap k F θ)) ^ g) ^ n)
    (fun w => one_le_height_factor_1 r g n _) (fun w I => ((ha w).2.2.2 I).1)
    (fun w : FinitePlace F => max 1 (w (algebraMap k F θ)) ^ (g * n))
    (fun w => one_le_pow₀ (le_max_left _ _))
    (hfin.subset fun w hw => by
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h; exact hw (by rw [h, one_pow]))
    (fun w I => ((hb w).2.2.2 I).2 (hna w))
  beta_reduce at h_loc_14536
  have noe_100 := finite_place_comparison_of_empty_support ω z o h_ne_208 ho
    (fun w : FinitePlace F => ∃ t, w (augmented_ratio_coordinates T x z (b w t)) ≠ 1)
    (fun w hw => (hb w).2.2.1 (hna w) hw)
  have hsize : m + 3 ≤ EffectiveForm_1.growth_step G m := by
    unfold EffectiveForm_1.growth_step
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc m + 3 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (EffectiveForm_1.iterate_bound G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h_loc_22474 : Fintype.card (T ⊕ truncated_polynomial_index ι T r) ≤ EffectiveForm_1.growth_step G m := by
    rw [card_embeddings_extending_eq_finrank T r]
    have h1 : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hr 2
    unfold EffectiveForm_1.growth_step
    have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : m + 2 * m ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    calc Fintype.card ι + 2 * (r + 1) ^ 2 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (EffectiveForm_1.iterate_bound G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rcases h_le_5518 (EffectiveForm_1.growth_step G m) T (truncated_polynomial_index ι T r) (extended_coordinate_polynomials T coordinate_polynomials_1 definable_exists_of_reindexing z) h_loc_22474
      (fun i => (bounded_auxiliary_coordinates T coordinate_polynomials_1 hm definable_exists_of_reindexing z i).mono hsize) F (augmented_ratio_coordinates T x z)
      (extended_evaluation_vector T v definable_exists_of_reindexing z) (coordinate_solution_of_reindex T coordinate_polynomials_1 x hx definable_exists_of_reindexing z hxc v hv1 wed_100) with hex | hfr
  · exact (stable_subspace_of_commuting_span hex).elim
  have hF := hfr a b (fun w => (ha w).1) (fun w => (hb w).1)
  have hE := number_field_coordinate_cover T x z definable_exists_of_reindexing h_mem_467 hxc hcov hr
  rw [h_loc_6906] at hE
  have hle_121 := mul_le_mul_of_nonneg_left hE
    (by positivity : (0 : ℝ) ≤ 1 / ((EffectiveForm_1.growth_step G m : ℝ) + 1))
  have hS := height_le_sum_place_bounds hr hn hgm (algebraMap k F θ)
  linarith

end Corollaries_1.LogCotangent_1.ArithmeticExtensions_2
