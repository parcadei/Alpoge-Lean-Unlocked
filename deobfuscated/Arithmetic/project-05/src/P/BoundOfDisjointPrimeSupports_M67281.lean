module
public import P.BoundedProjectiveMap_M62262
public import P.FieldArithmeticAssertion_M71202
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open Module AbcStatement_1 ProjectiveLineMap w_arith.V.EffectiveForm_1

variable {F : Type} [Field F] {d : ℕ}

private theorem orbit_succ (f : ProjectiveLineMap F d) (α : Fin 2 → F) (m : ℕ) :
    f.theta_bound_of_reduced_periods α (m + 1) = f.apply (f.theta_bound_of_reduced_periods α m) :=
  Function.iterate_succ_apply' _ _ _

private theorem orbit_infinity_index_unique (f : ProjectiveLineMap F d) {α : Fin 2 → F}
    (hα : ¬ f.exists_zero_pair_determinant α) {m k : ℕ} (hm : f.theta_bound_of_reduced_periods α m 1 = 0) (hk : f.theta_bound_of_reduced_periods α k 1 = 0) :
    m = k := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with h | h
  · exact hα ⟨m, k, h, by simp [pair_determinant, hm, hk]⟩
  · exact hα ⟨k, m, h, by simp [pair_determinant, hm, hk]⟩

private theorem orbit_affine_coordinate_injective (f : ProjectiveLineMap F d) {α : Fin 2 → F} (hα : ¬ f.exists_zero_pair_determinant α)
    {m k : ℕ} (hm : f.theta_bound_of_reduced_periods α m 1 ≠ 0) (hk : f.theta_bound_of_reduced_periods α k 1 ≠ 0)
    (h : hypersurface_of_finite_trdeg (f.theta_bound_of_reduced_periods α m) = hypersurface_of_finite_trdeg (f.theta_bound_of_reduced_periods α k)) : m = k := by
  rw [hypersurface_of_finite_trdeg, hypersurface_of_finite_trdeg, div_eq_div_iff hm hk] at h
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with hlt | hlt
  · exact hα ⟨m, k, hlt, by rw [pair_determinant]; linear_combination h⟩
  · exact hα ⟨k, m, hlt, by rw [pair_determinant]; linear_combination -h⟩

variable [NumberField F]

private theorem pair_height_nonneg_1 (x : Fin 2 → F) : 0 ≤ pair_height x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

section Growth

variable {f : ProjectiveLineMap F d} {α : Fin 2 → F} {C : ℝ} (hd : 2 ≤ d)
  (h : ∀ x, d * pair_height x ≤ pair_height (f.apply x) + C)
include hd h

private theorem scaled_error_le_of_pow_le (m : ℕ) :
    2 * pair_height (f.theta_bound_of_reduced_periods α m) ≤ pair_height (f.theta_bound_of_reduced_periods α (m + 1)) + C := by
  rw [orbit_succ]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [h (f.theta_bound_of_reduced_periods α m), pair_height_nonneg_1 (f.theta_bound_of_reduced_periods α m)]

private theorem bound_of_disjoint_prime_supports (N : ℕ) :
    ∑ m ∈ Finset.range N, pair_height (f.theta_bound_of_reduced_periods α m) ≤
      pair_height (f.theta_bound_of_reduced_periods α N) - pair_height (f.theta_bound_of_reduced_periods α 0) + N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [scaled_error_le_of_pow_le hd h (α := α) N]

private theorem pow_finrank_mul_le_place_prod (m k : ℕ) :
    2 ^ k * (pair_height (f.theta_bound_of_reduced_periods α m) - C) ≤ pair_height (f.theta_bound_of_reduced_periods α (m + k)) - C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc]
    linarith [scaled_error_le_of_pow_le hd h (α := α) (m + k)]

end Growth

private theorem index_le_of_pair_height {G : ℕ → ℕ} (hpc : uniform_bounded_height_cardinality_bound G) {g : ℕ} (hF : finrank ℚ F ≤ g)
    {f : ProjectiveLineMap F d} {α : Fin 2 → F} (hα : ¬ f.exists_zero_pair_determinant α) {C n : ℕ}
    (hn : ∀ m ≤ n, pair_height (f.theta_bound_of_reduced_periods α m) ≤ C + 1) : n ≤ G (C + 1 + g) := by
  classical
  set S := (Finset.range (n + 1)).filter fun m => f.theta_bound_of_reduced_periods α m 1 ≠ 0
  have hT : ((Finset.range (n + 1)).filter fun m => ¬ f.theta_bound_of_reduced_periods α m 1 ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm k hk => ?_
    simp only [Finset.mem_filter, not_not] at hm hk
    exact orbit_infinity_index_unique f hα hm.2 hk.2
  have hS := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
    (fun m => f.theta_bound_of_reduced_periods α m 1 ≠ 0)
  have hinj : Set.InjOn (fun m => hypersurface_of_finite_trdeg (f.theta_bound_of_reduced_periods α m)) S := fun m hm k hk uniform_intermediate_valuation_condition_1 =>
    orbit_affine_coordinate_injective f hα (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hk).2 uniform_intermediate_valuation_condition_1
  have hsub : (↑(S.image fun m => hypersurface_of_finite_trdeg (f.theta_bound_of_reduced_periods α m)) : Set F) ⊆
      {x : F | ht x ≤ ((C + 1 + g : ℕ) : ℝ)} := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Set.mem_ofPred_eq]
    rw [field_arithmetic_assertion F _ hm.2]
    have := hn m (by omega)
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hcard := (Set.encard_le_encard hsub).trans (hpc (C + 1 + g) F (by omega))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hcard
  have := ENat.natCast_le_natCast.1 hcard
  rw [Finset.card_range] at hS
  change S.card + _ = n + 1 at hS
  omega

theorem finite_number_field_condition : dedekind_ideal_condition_32 := by
  intro G G' hGG' hei_109 hpc g F _ _ d f α hF hd hf _ hα N
  have hG := hGG'.1
  have h_loc_3292 := hei_109 g F d f (by omega) hf
  set K := G (G g + 1 + g)
  have h1 : G g ≤ G^[1] g := by simp
  have h0 : 1 ≤ G^[1] g := by
    have := hG.add_two_le_majorant_1 g
    rw [Function.iterate_one]
    omega
  have hK : K + 1 ≤ G' g := by
    have h2 : G g + 1 ≤ G^[2] g := hG.lev_100 h1 h0
    have h3 : G g + 1 + g ≤ G^[3] g := hG.lev_100 h2 (hG.le_iterate_of_growth 2 g)
    exact hGG'.le (hG.lev_100 (hG.apply_le_iterate_succ h3) (hG.up h0 (by norm_num))) (by norm_num)
  have h_lt_141 : 1 < pair_height (f.theta_bound_of_reduced_periods α (K + 1)) - G g := by
    by_contra hle
    refine absurd (index_le_of_pair_height hpc hF hα (n := K + 1) (C := G g) fun m hm => ?_) (by omega)
    have ten_101 := pow_finrank_mul_le_place_prod hd h_loc_3292 (α := α) m (K + 1 - m)
    rw [Nat.add_sub_cancel' hm] at ten_101
    have bounded_field_representation_one : (1 : ℝ) ≤ 2 ^ (K + 1 - m) := one_le_pow₀ one_le_two
    nlinarith [pair_height_nonneg_1 (f.theta_bound_of_reduced_periods α m)]
  refine ⟨(bound_of_disjoint_prime_supports hd h_loc_3292 N).trans ?_, fun hN => ?_⟩
  · have h_le_7729 : (G g : ℝ) ≤ G' g := by exact_mod_cast hGG'.le h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h_le_7729 (Nat.cast_nonneg (α := ℝ) N)
    linarith [pair_height_nonneg_1 (f.theta_bound_of_reduced_periods α         0)]
  · have ten_101 := pow_finrank_mul_le_place_prod hd h_loc_3292 (α := α) (K + 1) (N - (K + 1))
    rw [Nat.add_sub_cancel' (by omega)] at ten_101
    have h2 : (2 : ℝ) ^ (N - G' g) ≤ 2 ^ (N - (K + 1)) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos : (0 : ℝ) < 2 ^ (N - (K + 1)) := by positivity
    have := mul_lt_mul_of_pos_left h_lt_141 hpos
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]

end Corollaries_1.NumberFieldPolynomials_4
