module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

namespace logarithmic_bound_lifting

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem lie_word_height_nonneg {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

private theorem exists_integral_projective_family_2 {F : Type} [Field F] [NumberField F] {K : Type} [Field K]
    [Algebra F K] (n : ℕ) (h : ∃ (P : F[X][X]) (t y : K), IntegralProjectiveFamily P t y ∧ DegreeLe_1 P n) :
    ∃ (P : F[X][X]) (t y : K), IntegralProjectiveFamily P t y ∧ DegreeLe_1 P n ∧
      ∀ (P' : F[X][X]) (t' y' : K), IntegralProjectiveFamily P' t' y' → DegreeLe_1 P' n →
        height_1 P ≤ max 0 (height_1 P' + 1) := by
  classical
  have hP : ∃ k : ℕ, ∃ (P : F[X][X]) (t y : K), IntegralProjectiveFamily P t y ∧ DegreeLe_1 P n ∧
      height_1 P ≤ k := by
    obtain ⟨P, t, y, hm, hd⟩ := h
    obtain ⟨k, hk⟩ := exists_nat_ge (height_1 P)
    exact ⟨k, P, t, y, hm, hd, hk⟩
  obtain ⟨P, t, y, hm, hd, hk⟩ := Nat.find_spec hP
  refine ⟨P, t, y, hm, hd, fun P' t' y' hm' hd' => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · rw [h0, Nat.cast_zero] at hk
    exact le_max_of_le_left hk
  · have hlt := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
    have hgt : ¬ height_1 P' ≤ ((Nat.find hP - 1 : ℕ) : ℝ) := fun hle =>
      hlt ⟨P', t', y', hm', hd', hle⟩
    rw [Nat.cast_sub (show 1 ≤ Nat.find hP by omega), Nat.cast_one, not_le] at hgt
    exact le_max_of_le_right (by linarith)

private theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast this
  exact Real.log_nonneg h1

private theorem lt_prime_power_window_2 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := le_self_pow (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j b : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (lt_prime_power_window_2 hG b).le hij

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (maj_100 hG hij)

private theorem add_le_iterate_succ_of_le_iterate_2 {G : ℕ → ℕ} (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith

private theorem iterate_mul_iterate_le_succ {G : ℕ → ℕ} (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith [Nat.mul_le_mul hx hy]

private theorem map_and_succ_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem genus_bound_le_window {G : ℕ → ℕ} (hG : Num_100 G) {g : ℕ} (hg : 2 ≤ g) :
    genus_bound_1 g ≤ G g := by
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : 12 * g ^ 3 ≤ (g + 2) ^ 4 := by
    nlinarith [Nat.mul_le_mul hg hg, sq_nonneg (g * g)]
  exact (h.trans h4).trans (hG.2 g)

private theorem nested_sum_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {n b : ℕ} (hn : n ≤ G b) :
    G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[99] b := by
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := map_and_succ_le_iterate hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact add_le_iterate_succ_of_le_iterate_2 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_growth hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := map_and_succ_le_iterate hG h4
  have abv_100 : G (G (n + 2 * G n)) ≤ G^[6] b := map_and_succ_le_iterate hG h5
  have h7 : n + 2 * G n + G (G (n + 2 * G n)) ≤ G^[7] b :=
    add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_growth hG h4 (by norm_num)) abv_100
  have h_loc_9582 : G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[8] b := map_and_succ_le_iterate hG h7
  have h_loc_24669 : G (G n) ≤ G^[3] b := map_and_succ_le_iterate hG h2
  have h_loc_2751 : n + G (G n) ≤ G^[4] b := add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_growth hG h1 (by norm_num)) h_loc_24669
  have h_le_825 : G (n + G (G n)) ≤ G^[5] b := map_and_succ_le_iterate hG h_loc_2751
  exact le_iterate_of_growth hG (add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_growth hG h_le_825 (by norm_num)) h_loc_9582) (by norm_num)

private theorem pol_103 {G : ℕ → ℕ} (hG : Num_100 G) {n b d : ℕ} (hn : n ≤ G b) (hd : d ≤ b)
    (hb : 2 ≤ b) :
    2 + G (G n + d) + 2 * (G n * G (G (n + 2 * G n) + d)) + 2 * G (n + 2 * G n) ≤
      G^[99] b := by
  have h0 : d ≤ G^[0] b := hd
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := map_and_succ_le_iterate hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact add_le_iterate_succ_of_le_iterate_2 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_growth hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := map_and_succ_le_iterate hG h4
  have abv_100 : G (n + 2 * G n) + d ≤ G^[6] b :=
    add_le_iterate_succ_of_le_iterate_2 hG h5 (le_iterate_of_growth hG h0 (by norm_num))
  have h7 : G (G (n + 2 * G n) + d) ≤ G^[7] b := map_and_succ_le_iterate hG abv_100
  have h_loc_9582 : G n * G (G (n + 2 * G n) + d) ≤ G^[8] b :=
    iterate_mul_iterate_le_succ hG (le_iterate_of_growth hG h2 (by norm_num)) h7
  have h_loc_102 : 2 * (G n * G (G (n + 2 * G n) + d)) ≤ G^[9] b := by
    rw [two_mul]; exact add_le_iterate_succ_of_le_iterate_2 hG h_loc_9582 h_loc_9582
  have h_loc_24669 : G n + d ≤ G^[3] b := add_le_iterate_succ_of_le_iterate_2 hG h2 (le_iterate_of_growth hG h0 (by norm_num))
  have h_loc_2751 : G (G n + d) ≤ G^[4] b := map_and_succ_le_iterate hG h_loc_24669
  have h_le_825 : 2 + G (G n + d) ≤ G^[5] b :=
    add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_growth hG (show 2 ≤ G^[0] b from hb) (by norm_num)) h_loc_2751
  have h_ne_zero_575 : 2 * G (n + 2 * G n) ≤ G^[6] b := by rw [two_mul]; exact add_le_iterate_succ_of_le_iterate_2 hG h5 h5
  have hlo_156 := add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_growth hG h_le_825 (by norm_num)) h_loc_102
  exact le_iterate_of_growth hG (add_le_iterate_succ_of_le_iterate_2 hG hlo_156 (le_iterate_of_growth hG h_ne_zero_575 (by norm_num))) (by norm_num)

end logarithmic_bound_lifting

open logarithmic_bound_lifting in
theorem lift_logarithmic_bound : logarithmic_bound_lifting := by
  intro h_le_5382 G G' h_le_8207 hL hK hF F _ _ K _ _ h_loc_11649 hg2 hN
  obtain ⟨hG, hGG'⟩ := h_le_8207
  have h_lt_325 := log_abs_discr_nonneg_2 F
  obtain ⟨P₁, t₁, y₁, hm₁, hd₁⟩ := h_le_5382 F K h_loc_11649 hg2
  obtain ⟨P, t, y, hm, hdP, stable_subspace_of_commuting_span⟩ := exists_integral_projective_family_2 (K := K) _ ⟨P₁, t₁, y₁, hm₁, hd₁⟩
  have hP0 := lie_word_height_nonneg P
  set n := genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) with hn
  set d := finrank ℚ F with hd
  set L := Real.log |(discr F : ℝ)| with h_loc_21268
  set e₁ : ℝ := max 0 ((G (G n + d) : ℝ) * (1 + L)) with he₁
  have h_loc_9509 := hL G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n
    (G n) h_loc_11649 hg2 hm hdP le_rfl trivial
  set WeightedPullbackData : ℝ := (G n : ℝ) * (1 + height_1 P + e₁) with h_loc_2998
  set T : Set (poi_100 F K) := {O | ht (value_1 O t) ≤ WeightedPullbackData} with hT
  have h_loc_20465 : G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G' (prime_matrix_condition_of_siegel_geometry F K) :=
    (nested_sum_le_iterate hG (genus_bound_le_window hG hg2)).trans (hGG' _)
  have h_loc_18314 : ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) < T.encard := by
    by_contra hle
    rw [not_lt] at hle
    have hsub : (Set.univ : Set (poi_100 F K)) ⊆
        T ∪ {O | (G n : ℝ) * (1 + height_1 P + e₁) < ht (value_1 O t) + ht (value_1 O y)} := by
      intro O _
      by_cases hO : ht (value_1 O t) ≤ WeightedPullbackData
      · exact Or.inl hO
      · right
        have := ht_nonneg_of_number_field (value_1 O y)
        change (G n : ℝ) * (1 + height_1 P + e₁) < ht (value_1 O t) + ht (value_1 O y)
        rw [not_le] at hO
        linarith
    have h1 := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
    have huniv : (Set.univ : Set (poi_100 F K)).encard = (poi_100 F K).encard := by
      rw [← Subtype.val_injective.encard_image]
      simp
    rw [huniv] at h1
    have hle' : (poi_100 F K).encard ≤ (G' (prime_matrix_condition_of_siegel_geometry F K) : ℕ∞) := by
      calc (poi_100 F K).encard ≤ _ := h1
        _ ≤ ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) + ((G (n + G (G n)) : ℕ) : ℕ∞) :=
          add_le_add hle h_loc_9509
        _ ≤ (G' (prime_matrix_condition_of_siegel_geometry F K) : ℕ∞) := by
          have hsum : G (n + 2 * G n + G (G (n + 2 * G n))) + G (n + G (G n)) ≤
              G' (prime_matrix_condition_of_siegel_geometry F K) := by omega
          exact_mod_cast hsum
    exact absurd hN (not_lt.mpr hle')
  have h_le_7775 : (1 : ℝ) ≤ G n := by
    have := lt_prime_power_window_2 hG n
    exact_mod_cast (show 1 ≤ G n by omega)
  have h_le_3985 : 0 ≤ e₁ := le_max_left _ _
  have h_le_6798 : height_1 P ≤ WeightedPullbackData := by rw [h_loc_2998]; nlinarith
  obtain ⟨⟨P', t', y', hm', hd', hh'⟩, -⟩ := hK G (fun _ _ => True)
    (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (2 * G n) (G (n + 2 * G n)) WeightedPullbackData _ T
    h_loc_11649 hg2 hm hdP h_le_6798 (fun O hO => hO) le_rfl trivial h_loc_18314 le_rfl
  have h_ne_zero_1206 := lie_word_height_nonneg P'
  have hmn : height_1 P ≤ height_1 P' + 1 :=
    (stable_subspace_of_commuting_span P' t' y' hm' hd').trans (max_le (by linarith) le_rfl)
  have h_le_2130 : n ≤ G' (prime_matrix_condition_of_siegel_geometry F K) :=
    (genus_bound_le_window hG hg2).trans ((maj_100 hG (b := prime_matrix_condition_of_siegel_geometry F K) (i := 1) (j := 99)
      (by norm_num)).trans (hGG' _))
  have hC := (pol_103 hG ((genus_bound_le_window hG hg2).trans (hG.1 (Nat.le_add_right _ d)))
    (Nat.le_add_left d (prime_matrix_condition_of_siegel_geometry F K)) (by omega)).trans (hGG' _)
  have h_loc_1261 : (2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
      2 * (G (n + 2 * G n) : ℝ) ≤ G' (prime_matrix_condition_of_siegel_geometry F K + d) := by exact_mod_cast hC
  obtain ⟨h_loc_3611, h_arg_13617⟩ := hd'
  refine ⟨P', t', y', hm', ⟨h_loc_3611.trans h_le_2130, fun i => (h_arg_13617 i).trans h_le_2130⟩, ?_⟩
  have hB : (0 : ℝ) ≤ G (G (n + 2 * G n) + d) := Nat.cast_nonneg _
  have hg₂ : (0 : ℝ) ≤ G (n + 2 * G n) := Nat.cast_nonneg _
  have h_loc_17232 : e₁ = (G (G n + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  have he₂ : max 0 ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L)) =
      (G (G (n + 2 * G n) + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  rw [he₂] at hh'
  have height_ratio_le : WeightedPullbackData / (((2 * G n : ℕ) : ℝ) + 1) ≤ (1 + height_1 P + e₁) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), h_loc_2998]
    push_cast
    nlinarith
  have hlo_102 : height_1 P' ≤ 2 + (G (G n + d) : ℝ) * (1 + L) +
      2 * ((G n : ℝ) * ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L))) +
      2 * (G (n + 2 * G n) : ℝ) := by
    rw [h_loc_17232] at height_ratio_le
    linarith
  calc height_1 P' ≤ ((2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
        2 * (G (n + 2 * G n) : ℝ)) * (1 + L) := by
        nlinarith [mul_nonneg hg₂ h_lt_325, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ G n) hB) h_lt_325]
    _ ≤ G' (prime_matrix_condition_of_siegel_geometry F K + d) * (1 + L) := mul_le_mul_of_nonneg_right h_loc_1261 (by linarith)

end Corollaries_1.Curves_1
