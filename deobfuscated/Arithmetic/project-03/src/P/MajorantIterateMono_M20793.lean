module
public import P.DedekindIntegralityCondition_M09629
public import P.LieWordHeightNonneg_M94224

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

namespace growth_condition_of_dedekind_bounds

private theorem encard_image_le_of_finite_subsets {α β : Type} (f : α → β) {A : Set α} {B : ℕ}
    (h : ∀ P ⊆ A, P.Finite → (f '' P).encard ≤ B) : (f '' A).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (f '' A).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, h_loc_8274⟩ := Set.exists_subset_encard_eq hk
  have h_loc_16121 : X.Finite := Set.finite_of_encard_eq_coe h_loc_8274
  obtain ⟨P, h_loc_14536, hPf, h_loc_19477⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, h_loc_16121, rfl⟩
  have := h P h_loc_14536 hPf
  rw [← h_loc_19477, h_loc_8274] at this
  norm_cast at this
  omega

private theorem add_two_sq_le_window {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : x ≤ G x := by
  have := add_two_sq_le_window hG x
  nlinarith

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤
    b') :
    G^[i] b ≤ G^[j] b' := by
  refine ((hG.1.iterate i) hb).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => prime_power_window_bounds_1 hG x) m _

private theorem le_iterate_of_le_of_le {G : ℕ → ℕ} (hG : Num_100 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij :
    i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (maj_100 hG hij le_rfl)

private theorem add_le_iterate_succ_of_le_iterate_2 {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_sq_le_window hG (G^[i] b)
  nlinarith

private theorem iterate_mul_iterate_le_succ {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_sq_le_window hG (G^[i] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem map_and_succ_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem le_first_iterate_of_le_four {G : ℕ → ℕ} (hG : Num_100 G) {x : ℕ} (b : ℕ) (hx : x ≤ 4) : x ≤ G^[1]
    b := by
  have := add_two_sq_le_window hG b
  have h4 : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Function.iterate_one]
  omega

private theorem height_error_absorption_1 {a e c κ h σ m w u E₁ p : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hm0 : 0 ≤ m) (hw : 4 * (a + 2) * a * w ≤ 1 + h + σ)
    (hm : m ≤ w + e) (hκ : 4 * (a + 2) ^ 2 ≤ κ) (hu : u * κ = a * (1 + h + m) + h) (hE : E₁ = u + a
        * m + c)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : σ ≤ a * h + E₁) (orbit_height : h ≤ p + 1) (hp : p ≤ E₁) :
    h + σ ≤ 1 + 2 * (a * e + (a + 2) * (a * e + c) + a + 1) := by
  have h_loc_8506 : 0 < κ := by nlinarith
  have haw : a * w ≤ 1 + h + σ := by nlinarith
  have hH : a * (1 + h + m) + h ≤ (a + 2) * (1 + h + σ) + a * e := by
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have : u * κ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) h_loc_8506
    nlinarith [mul_nonneg ha hm0]
  have h1 : (a + 2) * u * (4 * (a + 2) ^ 2) ≤ (a + 2) * u * κ :=
    mul_le_mul_of_nonneg_left hκ (by positivity)
  have h2 : (a + 2) * u * κ = (a + 2) * (a * (1 + h + m) + h) := by rw [mul_assoc, hu]
  have h3 : (a + 2) * (a * (1 + h + m) + h) ≤ (a + 2) * ((a + 2) * (1 + h + σ) + a * e) :=
    mul_le_mul_of_nonneg_left hH (by linarith)
  have h4 : (a + 2) * (a * e) ≤ 4 * (a + 2) ^ 2 * (a * e) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg ha he)
  have hu' : (a + 2) * u ≤ (1 + h + σ) / 4 + a * e := by
    by_contra hlt
    have h5 := mul_lt_mul_of_pos_right (not_le.mp hlt) (by positivity : (0 : ℝ) < 4 * (a + 2) ^ 2)
    nlinarith
  have h_le_3727 : (a + 2) * (a * w) ≤ (1 + h + σ) / 4 := by nlinarith
  have hle_121 : (a + 2) * E₁ ≤ (a + 2) * u + (a + 2) * (a * w) + (a + 2) * (a * e + c) := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have abv_100 : (a + 1) * h ≤ (a + 1) * (E₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by
      linarith)
  nlinarith


private def prime_condition_of_meromorphic (G : ℕ → ℕ) (g : ℕ) : ℕ := G (genus_bound_1 g)

private def genus_growth_bound (G : ℕ → ℕ) (g : ℕ) : ℕ := 4 * (prime_condition_of_meromorphic G g + 2) ^ 2

private def iterated_field_bound (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (genus_bound_1 g + genus_growth_bound G g + k) + 4 * (prime_condition_of_meromorphic G g + 2) * prime_condition_of_meromorphic G g * G k

private def extension_iteration_bound (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  1 + 2 * (prime_condition_of_meromorphic G g * G (iterated_field_bound G g k) +
    (prime_condition_of_meromorphic G g + 2) * (prime_condition_of_meromorphic G g * G (iterated_field_bound G g k) + G (genus_bound_1 g + genus_growth_bound G
        g)) +
      prime_condition_of_meromorphic G g + 1)

private def iterated_degree_bound (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  prime_condition_of_meromorphic G g * (1 + G k) * (1 + extension_iteration_bound G g k) + prime_condition_of_meromorphic G g * G (iterated_field_bound G g k)

private def growth_function_bound (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (genus_bound_1 g) + (G (genus_bound_1 g + G (iterated_field_bound G g k)) +
    (G (genus_bound_1 g + genus_growth_bound G g + G (iterated_field_bound G g k)) + G (k + iterated_degree_bound G g k)))

private theorem scaled_div_le_self {a c γ X : ℝ} (hγ : 0 < γ) (hX : 0 ≤ X) (h : 4 * (a + 2) * a * c ≤
    γ) :
    4 * (a + 2) * a * (c * X / γ) ≤ X := by
  rw [mul_div_assoc', div_le_iff₀ hγ]
  nlinarith [mul_le_mul_of_nonneg_right h hX]

private theorem max_zero_div_add_le {L c X γ e : ℝ} (hγ : 0 < γ) (h_subset_83 : 0 ≤ c * X) (he : 0 ≤ e)
    (hL : L ≤ c * X) : max 0 (L / γ + e) ≤ c * X / γ + e :=
  max_le (by positivity) (by linarith [div_le_div_of_nonneg_right hL hγ.le])

private theorem affine_height_majorant {a c e h σ m M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hm : m ≤ c * (1 + h + σ) + e) (hM : h + σ ≤ M) : a * (1 + h + m) ≤ a * (1 + c) * (1 + M) + a *
        e := by
  have e0 : c * (1 + h + σ) ≤ c * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc
  have e1 : 1 + h + m ≤ (1 + c) * (1 + M) + e := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e1 ha]

private theorem card_small_linear_combinations_le {G : ℕ → ℕ} (hG : Num_100 G) (hW : field_growth_function_condition G) (hK : number_field_norm_condition G)
    (hB : degree_bound_condition_1 G) {g : ℕ} (hg : 2 ≤ g) {E K₀ : Type} [Field E] [NumberField E] [Field K₀]
    [Algebra E K₀] (G₁ : E[X][X]) (t₀ y₀ : K₀) (hK₀ : IsCurveFunctionField E K₀) (hg₀ : prime_matrix_condition_of_siegel_geometry E K₀ = g)
    (hm₀ : IntegralProjectiveFamily G₁ t₀ y₀) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 G₁ (genus_bound_1 g)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_le_5738 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + height_1 G₁ + σ))
    (stable_subspace_of_commuting_span : ∀ (P : E[X][X]) (t' y' : K₀), IntegralProjectiveFamily P t' y' → DegreeLe_1 P (genus_bound_1 g) →
      height_1 G₁ ≤ height_1 P + 1) :
    ((fun O => value_1 O t₀) '' {O : poi_100 E K₀ | σ ≤ ht (value_1 O t₀) + ht (value_1 O y₀) ∧
      ht (value_1 O t₀) + ht (value_1 O y₀) ≤ G (genus_bound_1 g) * (1 + height_1 G₁ +
        max 0 (Real.log |(discr E : ℝ)| / ((iterated_field_bound G g (finrank ℚ E) : ℝ) + 1) +
          G (iterated_field_bound G g (finrank ℚ E))))}).encard ≤
      ((G (genus_bound_1 g + genus_growth_bound G g + G (iterated_field_bound G g (finrank ℚ E))) +
        G (finrank ℚ E + iterated_degree_bound G g (finrank ℚ E)) : ℕ) : ℕ∞) := by
  set n := genus_bound_1 g with hn
  set k := finrank ℚ E with hk
  set a := G n with ha
  set c := G k with hc
  set k' := genus_growth_bound G g with hk'
  set g' := iterated_field_bound G g k with hg'
  set e := G g' with he
  set is_admissible_complex_vector := G (n + k') with h_arg_7030
  set h := height_1 G₁ with h_arg_10915
  have h0 : 0 ≤ h := local_absolute_value_bound_5.lie_word_height_nonneg G₁
  have h_loc_15676 : n + k' + k ≤ g' := (prime_power_window_bounds_1 hG _).trans (Nat.le_add_right _ _)
  have h_lt_130 : k ≤ g' := by omega
  have h_le_3380 : is_admissible_complex_vector ≤ g' := (hG.1 (by omega : n + k' ≤ n + k' + k)).trans (Nat.le_add_right _ _)
  have hgg : 4 * (a + 2) * a * c ≤ g' := Nat.le_add_left _ _
  set L := Real.log |(discr E : ℝ)| with h_loc_21268
  set m := max 0 (L / ((g' : ℝ) + 1) + (e : ℝ)) with h_arg_5314
  have hm0 : 0 ≤ m := le_max_left _ _
  set Λ₀ := (a : ℝ) * (1 + h + m) with h_le_7423
  set Small := {O : poi_100 E K₀ | σ ≤ ht (value_1 O t₀) + ht (value_1 O y₀) ∧
    ht (value_1 O t₀) + ht (value_1 O y₀) ≤ Λ₀} with h_loc_5159
  by_cases hN : ((G (n + k' + e)) : ℕ∞) < Small.encard
  · have h_le_3902 : 0 ≤ Λ₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    set H := Λ₀ + h with hH
    set E₁ := H / ((k' : ℝ) + 1) + (a : ℝ) * m + (is_admissible_complex_vector : ℝ) with h_loc_9427
    obtain ⟨⟨P', t', y', h_monic_46, h_loc_23956, h_arg_13688⟩, O, h_loc_22810, hO⟩ := hK G (fun g d => d ≤ g)
      (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀ n k' g' H E₁ Small hK₀ (by rw [hg₀]; exact
          hg) hm₀ exists_weighted_homogeneous_monic_relation
      (by linarith) (fun O hO => by linarith [hO.2, local_absolute_value_bound_5.ht_nonneg_of_number_field (value_1 O y₀)]) h_le_3380
          h_lt_130 hN le_rfl
    rw [hg₀] at h_loc_23956
    have h_loc_21585 := stable_subspace_of_commuting_span P' t' y' h_monic_46 h_loc_23956
    have hX : 0 ≤ 1 + h + σ := by linarith
    have hγ : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hgg' : 4 * ((a : ℝ) + 2) * a * c ≤ (g' : ℝ) + 1 := by
      have : ((4 * (a + 2) * a * c : ℕ) : ℝ) ≤ g' := by exact_mod_cast hgg
      push_cast at this
      linarith
    have h_subset_83 : (0 : ℝ) ≤ c * (1 + h + σ) := mul_nonneg (Nat.cast_nonneg _) hX
    have hw := scaled_div_le_self hγ hX hgg'
    have hmw : m ≤ c * (1 + h + σ) / ((g' : ℝ) + 1) + e :=
      max_zero_div_add_le hγ h_subset_83 (Nat.cast_nonneg _) h_le_5738
    have hκ : 4 * ((a : ℝ) + 2) ^ 2 ≤ (k' : ℝ) + 1 := by
      have : (k' : ℝ) = 4 * ((a : ℝ) + 2) ^ 2 := by simp [hk', genus_growth_bound, prime_condition_of_meromorphic, ha, hn]
      linarith
    have hu : H / ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = a * (1 + h + m) + h :=
      div_mul_cancel₀ _ (by positivity)
    have hsum := height_error_absorption_1 (e := (e : ℝ)) (c := (is_admissible_complex_vector : ℝ)) (Nat.cast_nonneg a) (Nat.cast_nonneg
        e)
      h0 hσ hm0 hw hmw hκ hu rfl (by linarith [h_loc_22810.1]) h_loc_21585 h_arg_13688
    have hM : h + σ ≤ extension_iteration_bound G g k := by
      have : (extension_iteration_bound G g k : ℝ) = 1 + 2 * (a * e + (a + 2) * (a * e + is_admissible_complex_vector) + a + 1) := by
        simp [extension_iteration_bound, prime_condition_of_meromorphic, ha, he, h_arg_7030, hk', hg', hn]
      linarith
    have hm' : m ≤ c * (1 + h + σ) + e := by
      have : c * (1 + h + σ) / ((g' : ℝ) + 1) ≤ c * (1 + h + σ) :=
        div_le_self h_subset_83 (by linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')])
      linarith
    have hΛ : Λ₀ ≤ iterated_degree_bound G g k := by
      have wed_100 : (iterated_degree_bound G g k : ℝ) = a * (1 + c) * (1 + extension_iteration_bound G g k) + a * e := by
        simp [iterated_degree_bound, prime_condition_of_meromorphic, ha, hc, he, hg', hn]
      rw [wed_100]
      exact affine_height_majorant (Nat.cast_nonneg _) (Nat.cast_nonneg _) hσ hm' hM
    have hsub : (fun O => value_1 O t₀) '' Small ⊆ {x : E | ht x ≤ (iterated_degree_bound G g k : ℕ)} := by
      rintro _ ⟨O, hO, rfl⟩
      change ht (value_1 O t₀) ≤ _
      linarith [hO.2, local_absolute_value_bound_5.ht_nonneg_of_number_field (value_1 O y₀)]
    refine (Set.encard_le_encard hsub).trans (((hW E).2 _).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  · refine (Set.encard_image_le _ _).trans ((not_lt.mp hN).trans ?_)
    exact_mod_cast Nat.le_add_right _ _

private theorem extension_growth_estimate {G : ℕ → ℕ} (hG : Num_100 G) (hF : LocalHeightEstimates) (hW :
    field_growth_function_condition G)
    (hSub : curve_model_descent_with_point_lifting G) (hL : exceptional_height_cardinality_bound G) (hK : number_field_norm_condition G) (hB : degree_bound_condition_1 G) {g : ℕ}
        (hg : 2 ≤ g)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K) (T :
        Set F) (σ : ℝ)
    (Q : Set (poi_100 F K)) (hKc : IsCurveFunctionField F K) (h_le_2524 : prime_matrix_condition_of_siegel_geometry F K = g) (hm : IntegralProjectiveFamily G₀ t y)
    (hd : DegreeLe_1 G₀ (genus_bound_1 g))
    (stable_subspace_of_commuting_span : ∀ (P : F[X][X]) (t' y' : K), IntegralProjectiveFamily P t' y' → DegreeLe_1 P (genus_bound_1 g) →
      height_1 G₀ ≤ height_1 P + 1)
    (hσ : 0 ≤ σ) (hT : ∀ x ∈ T, ht x ≤ height_1 G₀ + σ) (h_loc_16179 : ∀ i j, (G₀.coeff i).coeff j ∈ adjoin
        ℚ T)
    (hQ : ∀ O ∈ Q, value_1 O t ∈ adjoin ℚ T ∧ value_1 O y ∈ adjoin ℚ T ∧ σ ≤ ht (value_1 O t) + ht (value_1
        O y)) :
    ((fun O => value_1 O t) '' Q).encard ≤ growth_function_bound G g (finrank ℚ (adjoin ℚ T)) := by
  set E := adjoin ℚ T
  set f : E →+* F := algebraMap E F with hf
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := local_absolute_value_bound_5.frobenius_substitution_bound E G₀ h_loc_16179
  have orbit_height : IntegralProjectiveFamily (G₁.map (mapRingHom (algebraMap E F))) t y := by rw [hG₁]; exact hm
  have exists_weighted_homogeneous_monic_relation : DegreeLe_1 G₁ (genus_bound_1 g) := 
    (local_absolute_value_bound_5.degree_le_map_iff f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : height_1 G₁ = height_1 G₀ := by rw [← hG₁, local_absolute_value_bound_5.height_map_1 f h3]
  obtain ⟨K₀, _, _, t₀, y₀, B, hK₀, hm₀, hgen, hBc, h_loc_9801, h_mem_1423⟩ :=
    hSub E F K G₁ t y (genus_bound_1 g) hKc exists_weighted_homogeneous_monic_relation orbit_height
  have hg₀ : prime_matrix_condition_of_siegel_geometry E K₀ = g := hgen.trans h_le_2524
  have h2 : 2 ≤ prime_matrix_condition_of_siegel_geometry E K₀ := by rw [hg₀]; exact hg
  have h_le_5738 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + height_1 G₁ + σ) := by
    have := (hW E).1 (((↑) : E → F) ⁻¹' T) (height_1 G₀ + σ) (local_absolute_value_bound_5.adjoin_preimage_eq_top
        T)
      (by linarith [local_absolute_value_bound_5.lie_word_height_nonneg G₀]) fun x hx => by rw [← h3 x]; exact hT _ hx
    rw [hh₁]
    linarith
  have h_loc_17703 : ∀ (P : E[X][X]) (t' y' : K₀), IntegralProjectiveFamily P t' y' → DegreeLe_1 P (genus_bound_1 g) →
      height_1 G₁ ≤ height_1 P + 1 := by
    intro P t' y' hP h_loc_13041
    obtain ⟨t'', y'', h_lt_340⟩ := h_loc_9801 P t' y' hP
    have := stable_subspace_of_commuting_span _ t'' y'' h_lt_340 ((local_absolute_value_bound_5.degree_le_map_iff f P _).2 h_loc_13041)
    rwa [local_absolute_value_bound_5.height_map_1 f h3, ← hh₁] at this
  have h_loc_15676 : genus_bound_1 g + genus_growth_bound G g + finrank ℚ E ≤ iterated_field_bound G g (finrank ℚ E) :=
    (prime_power_window_bounds_1 hG _).trans (Nat.le_add_right _ _)
  have h_le_7775 : G (genus_bound_1 g) ≤ iterated_field_bound G g (finrank ℚ E) :=
    (hG.1 (by omega)).trans (Nat.le_add_right _ _)
  have h_loc_18716 := card_small_linear_combinations_le hG hW hK hB hg G₁ t₀ y₀ hK₀ hg₀ hm₀ exists_weighted_homogeneous_monic_relation hσ h_le_5738 h_loc_17703
  have h_loc_16619 := hL G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀
      (genus_bound_1 g)
    (iterated_field_bound G g (finrank ℚ E)) hK₀ h2 hm₀ exists_weighted_homogeneous_monic_relation h_le_7775 (show finrank ℚ E ≤ _ by omega)
  set Λ₀ : ℝ := G (genus_bound_1 g) * (1 + height_1 G₁ +
    max 0 (Real.log |(discr E : ℝ)| / ((iterated_field_bound G g (finrank ℚ E) : ℝ) + 1) +
      G (iterated_field_bound G g (finrank ℚ E)))) with h_le_7423
  set s : poi_100 E K₀ → ℝ := fun O => ht (value_1 O t₀) + ht (value_1 O y₀) with hs
  have hsub : (fun O => value_1 O t) '' Q ⊆ (fun O => value_1 O t) '' B ∪
      f '' ((fun O => value_1 O t₀) '' {O | Λ₀ < s O} ∪
        (fun O => value_1 O t₀) '' {O | σ ≤ s O ∧ s O ≤ Λ₀}) := by
    rintro _ ⟨O, h_loc_13286, rfl⟩
    by_cases h_mem_1786 : O ∈ B
    · exact Or.inl ⟨O, h_mem_1786, rfl⟩
    · right
      obtain ⟨ht', hy', h_mem_537⟩ := hQ O h_loc_13286
      obtain ⟨h_loc_21430, e1, e2⟩ := h_mem_1423 O h_mem_1786 ⟨value_1 O t, ht'⟩ ⟨value_1 O y, hy'⟩ rfl rfl
      refine ⟨value_1 h_loc_21430 t₀, ?_, by rw [e1]; rfl⟩
      have h_loc_7349 : σ ≤ s h_loc_21430 := by
        have spe_100 : ht (value_1 h_loc_21430 t₀) = ht (value_1 O t) := by rw [e1, ← h3]; rfl
        have finite_prime_condition_of_max_valuation_diff : ht (value_1 h_loc_21430 y₀) = ht (value_1 O y) := by rw [e2, ← h3]; rfl
        change σ ≤ ht (value_1 h_loc_21430 t₀) + ht (value_1 h_loc_21430 y₀)
        rw [spe_100, finite_prime_condition_of_max_valuation_diff]
        exact h_mem_537
      by_cases hΛ : s h_loc_21430 ≤ Λ₀
      · exact Or.inr ⟨h_loc_21430, ⟨h_loc_7349, hΛ⟩, rfl⟩
      · exact Or.inl ⟨h_loc_21430, not_le.mp hΛ, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add ((Set.encard_image_le _ _).trans hBc)
    ((Set.encard_image_le _ _).trans ((Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans h_loc_16619) h_loc_18716)))).trans ?_
  simp only [growth_function_bound]
  push_cast
  exact le_rfl

private theorem degree_dependent_growth_bound {G : ℕ → ℕ} (hG : Num_100 G) (hF : LocalHeightEstimates) (hW : field_growth_function_condition G)
    (hSub : curve_model_descent_with_point_lifting G) (hL : exceptional_height_cardinality_bound G) (hK : number_field_norm_condition G) (hB : degree_bound_condition_1 G) {g : ℕ}
        (hg : 2 ≤ g)
    (d : ℕ) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
    (h_diff_80 : finrank ℚ F = d) (hKc : IsCurveFunctionField F K) (h_le_2524 : prime_matrix_condition_of_siegel_geometry F K = g) (hm : IntegralProjectiveFamily G₀ t y)
    (hd : DegreeLe_1 G₀ (genus_bound_1 g))
    (stable_subspace_of_commuting_span : ∀ (P : F[X][X]) (t' y' : K), IntegralProjectiveFamily P t' y' → DegreeLe_1 P (genus_bound_1 g) →
      height_1 G₀ ≤ height_1 P + 1)
    (S : Set (poi_100 F K)) (hS : S.Finite) :
    ((fun O => value_1 O t) '' S).encard ≤ ∑ k ∈ Finset.range (d + 1), growth_function_bound G g k := by
  set s : poi_100 F K → ℝ := fun O => ht (value_1 O t) + ht (value_1 O y) with h_arg_579
  have hs0 : ∀ O, 0 ≤ s O := fun O => add_nonneg (local_absolute_value_bound_5.ht_nonneg_of_number_field _)
      (local_absolute_value_bound_5.ht_nonneg_of_number_field _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : poi_100 F K → Set F :=
    fun O => Z ∪ {x | ∃ O' ∈ S, s O' ≤ s O ∧ (x = value_1 O' t ∨ x = value_1 O' y)}
  set Φ : poi_100 F K → IntermediateField ℚ F := fun O => adjoin ℚ (T O)
  have hmono : ∀ O O', s O ≤ s O' → Φ O ≤ Φ O' := fun O O' h_arg_258 =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans
        h_arg_258, hx⟩)
  have hle : ∀ O, finrank ℚ (Φ O) ≤ d := fun O =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans h_diff_80)
  have hcov : (fun O => value_1 O t) '' S ⊆
      ⋃ k ∈ Finset.range (d + 1), (fun O => value_1 O t) '' {O ∈ S | finrank ℚ (Φ O) = k} := by
    rintro _ ⟨O, hO, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle O))) ⟨O, ⟨hO, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((local_absolute_value_bound_5.encard_bi_union_le_iterate _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {O ∈ S | finrank ℚ (Φ O) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨h_loc_21430, h_loc_11990, h_arg_996⟩ := Set.exists_min_image R s (hS.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ O ∈ R, Φ O = Φ h_loc_21430 := fun O hO => by
    rcases le_total (s O) (s h_loc_21430) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hO.2.trans h_loc_11990.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (h_loc_11990.2.trans hO.2.symm)).symm
  have hT : ∀ x ∈ T h_loc_21430, ht x ≤ height_1 G₀ + s h_loc_21430 := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨O, hO, h_arg_8313, rfl | rfl⟩)
    · linarith [local_absolute_value_bound_5.coeff_height_le_of_root_bound G₀ hx, hs0 h_loc_21430]
    · linarith [local_absolute_value_bound_5.ht_nonneg_of_number_field (value_1 O y), local_absolute_value_bound_5.lie_word_height_nonneg G₀]
    · linarith [local_absolute_value_bound_5.ht_nonneg_of_number_field (value_1 O t), local_absolute_value_bound_5.lie_word_height_nonneg G₀]
  have h_loc_16179 : ∀ i j, (G₀.coeff i).coeff j ∈ Φ h_loc_21430 := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]
      exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ O ∈ R, value_1 O t ∈ Φ h_loc_21430 ∧ value_1 O y ∈ Φ h_loc_21430 := fun O hO => by
    rw [← hΦ O hO]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inr rfl⟩)⟩
  have := extension_growth_estimate hG hF hW hSub hL hK hB hg G₀ t y (T h_loc_21430) (s h_loc_21430) R hKc h_le_2524 hm hd
      stable_subspace_of_commuting_span
    (hs0 h_loc_21430) hT h_loc_16179 fun O hO => ⟨(hmem O hO).1, (hmem O hO).2, h_arg_996 O hO⟩
  rwa [show finrank ℚ (adjoin ℚ (T h_loc_21430)) = k from h_loc_11990.2] at this

private theorem growth_bound_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g k b : ℕ} (hgb : g ≤ b) (residue_matrix_finset_property : k ≤ b) :
    growth_function_bound G g k ≤ G^[28] b := by
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => le_iterate_of_le_of_le hG
      hx hij
  have hg0 : g ≤ G^[0] b := hgb
  have matrix_comparison_of_local_data : k ≤ G^[0] b := residue_matrix_finset_property
  have h4 : 4 ≤ G^[1] b := le_first_iterate_of_le_four hG b le_rfl
  have h1 : 1 ≤ G^[1] b := le_first_iterate_of_le_four hG b (by norm_num)
  have h2 : 2 ≤ G^[1] b := le_first_iterate_of_le_four hG b (by norm_num)
  have hgg : g * g ≤ G^[1] b := iterate_mul_iterate_le_succ hG hg0 hg0
  have h_le_5438 : g * g * g ≤ G^[2] b := iterate_mul_iterate_le_succ hG hgg (up hg0 (by norm_num))
  have h_lt_382 : 4 * 4 ≤ G^[2] b := iterate_mul_iterate_le_succ hG h4 h4
  have hn : genus_bound_1 g ≤ G^[3] b := by
    have := iterate_mul_iterate_le_succ hG h_lt_382 h_le_5438
    calc genus_bound_1 g = 12 * (g * g * g) := by simp only [genus_bound_1]; ring
      _ ≤ 4 * 4 * (g * g * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := this
  have ha : G (genus_bound_1 g) ≤ G^[4] b := map_and_succ_le_iterate hG hn
  have hc : G k ≤ G^[1] b := map_and_succ_le_iterate hG matrix_comparison_of_local_data
  have polynomial_differentiation : G (genus_bound_1 g) + 2 ≤ G^[5] b := add_le_iterate_succ_of_le_iterate_2 hG ha (up h2 (by norm_num))
  have hsq : (G (genus_bound_1 g) + 2) ^ 2 ≤ G^[6] b := by
    rw [pow_two]
    exact iterate_mul_iterate_le_succ hG polynomial_differentiation polynomial_differentiation
  have hk' : genus_growth_bound G g ≤ G^[7] b := iterate_mul_iterate_le_succ hG (up h4 (by norm_num)) hsq
  have h_loc_4838 : genus_bound_1 g + genus_growth_bound G g ≤ G^[8] b := add_le_iterate_succ_of_le_iterate_2 hG (up hn (by norm_num)) hk'
  have h_le_4440 : genus_bound_1 g + genus_growth_bound G g + k ≤ G^[9] b := add_le_iterate_succ_of_le_iterate_2 hG h_loc_4838 (up matrix_comparison_of_local_data (by
      norm_num))
  have h_le_3848 : 4 * (G (genus_bound_1 g) + 2) ≤ G^[6] b := iterate_mul_iterate_le_succ hG (up h4 (by norm_num)) polynomial_differentiation
  have h_le_589 : 4 * (G (genus_bound_1 g) + 2) * G (genus_bound_1 g) ≤ G^[7] b :=
    iterate_mul_iterate_le_succ hG h_le_3848 (up ha (by norm_num))
  have h_le_4123 : 4 * (G (genus_bound_1 g) + 2) * G (genus_bound_1 g) * G k ≤ G^[8] b :=
    iterate_mul_iterate_le_succ hG h_le_589 (up hc (by norm_num))
  have hg' : iterated_field_bound G g k ≤ G^[11] b :=
    add_le_iterate_succ_of_le_iterate_2 hG (up (map_and_succ_le_iterate hG h_le_4440) (by norm_num)) (up h_le_4123 (by norm_num))
  have he : G (iterated_field_bound G g k) ≤ G^[12] b := map_and_succ_le_iterate hG hg'
  have h_loc_16619 : G (genus_bound_1 g + G (iterated_field_bound G g k)) ≤ G^[14] b :=
    map_and_succ_le_iterate hG (add_le_iterate_succ_of_le_iterate_2 hG (up hn (by norm_num)) he)
  have hlo_102 : G (genus_bound_1 g + genus_growth_bound G g + G (iterated_field_bound G g k)) ≤ G^[14] b :=
    map_and_succ_le_iterate hG (add_le_iterate_succ_of_le_iterate_2 hG (up h_loc_4838 (by norm_num)) he)
  have hKc : G (genus_bound_1 g + genus_growth_bound G g) ≤ G^[9] b := map_and_succ_le_iterate hG h_loc_4838
  have hae : G (genus_bound_1 g) * G (iterated_field_bound G g k) ≤ G^[13] b := iterate_mul_iterate_le_succ hG (up ha (by
      norm_num)) he
  have hs1 : G (genus_bound_1 g) * G (iterated_field_bound G g k) + G (genus_bound_1 g + genus_growth_bound G g) ≤ G^[14]
      b :=
    add_le_iterate_succ_of_le_iterate_2 hG hae (up hKc (by norm_num))
  have det_eq_weight_two_minor : (G (genus_bound_1 g) + 2) *
      (G (genus_bound_1 g) * G (iterated_field_bound G g k) + G (genus_bound_1 g + genus_growth_bound G g)) ≤ G^[15] b :=
    iterate_mul_iterate_le_succ hG (up polynomial_differentiation (by norm_num)) hs1
  have h_le_7763 := add_le_iterate_succ_of_le_iterate_2 hG (up hae (by norm_num)) det_eq_weight_two_minor
  have h_le_1065 := add_le_iterate_succ_of_le_iterate_2 hG h_le_7763 (up ha (by norm_num))
  have h_le_6222 := add_le_iterate_succ_of_le_iterate_2 hG h_le_1065 (up h1 (by norm_num))
  have h_lt_1280 := iterate_mul_iterate_le_succ hG (up h2 (by norm_num)) h_le_6222
  have hM : extension_iteration_bound G g k ≤ G^[20] b := add_le_iterate_succ_of_le_iterate_2 hG (up h1 (by norm_num)) h_lt_1280
  have hc1 : 1 + G k ≤ G^[5] b := add_le_iterate_succ_of_le_iterate_2 hG (up h1 (by norm_num)) (up hc (by norm_num))
  have hac : G (genus_bound_1 g) * (1 + G k) ≤ G^[6] b := iterate_mul_iterate_le_succ hG (up ha (by norm_num)) hc1
  have hM1 : 1 + extension_iteration_bound G g k ≤ G^[21] b := add_le_iterate_succ_of_le_iterate_2 hG (up h1 (by norm_num)) hM
  have h_loc_11297 := iterate_mul_iterate_le_succ hG (up hac (by norm_num)) hM1
  have hΛ : iterated_degree_bound G g k ≤ G^[23] b := add_le_iterate_succ_of_le_iterate_2 hG h_loc_11297 (up hae (by norm_num))
  have h_le_4016 : G (k + iterated_degree_bound G g k) ≤ G^[25] b :=
    map_and_succ_le_iterate hG (add_le_iterate_succ_of_le_iterate_2 hG (up matrix_comparison_of_local_data (by norm_num)) hΛ)
  have ist_101 := add_le_iterate_succ_of_le_iterate_2 hG (up hlo_102 (by norm_num)) h_le_4016
  have ite_101 := add_le_iterate_succ_of_le_iterate_2 hG (up h_loc_16619 (by norm_num)) ist_101
  exact add_le_iterate_succ_of_le_iterate_2 hG (up ha (by norm_num)) ite_101

private theorem lifting_degree_decomposition {G : ℕ → ℕ} (hG : Num_100 G) (g d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), growth_function_bound G g k) * (2 * genus_bound_1 g) ≤ G^[99] (g + d) := by
  set b := g + d
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => le_iterate_of_le_of_le hG
      hx hij
  have hsum : ∑ k ∈ Finset.range (d + 1), growth_function_bound G g k ≤ (d + 1) * G^[28] b := by
    calc ∑ k ∈ Finset.range (d + 1), growth_function_bound G g k ≤ ∑ _k ∈ Finset.range (d + 1), G^[28] b :=
          Finset.sum_le_sum fun k hk => growth_bound_le_iterate hG (by omega)
            (by have := Finset.mem_range.1 hk; omega)
      _ = (d + 1) * G^[28] b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have exists_normalized_moment_derivative : d + 1 ≤ G^[2] b := add_le_iterate_succ_of_le_iterate_2 hG (up (show d ≤ G^[0] b by simp [b]) (by norm_num))
    (le_first_iterate_of_le_four hG b (by norm_num))
  have hs := iterate_mul_iterate_le_succ hG (up exists_normalized_moment_derivative (by norm_num)) (le_refl (G^[28] b))
  have hg0 : g ≤ G^[0] b := by simp [b]
  have hgg : g * g ≤ G^[1] b := iterate_mul_iterate_le_succ hG hg0 hg0
  have h_le_5438 : g * g * g ≤ G^[2] b := iterate_mul_iterate_le_succ hG hgg (up hg0 (by norm_num))
  have h4 : 4 ≤ G^[1] b := le_first_iterate_of_le_four hG b le_rfl
  have h_lt_382 : 4 * 4 ≤ G^[2] b := iterate_mul_iterate_le_succ hG h4 h4
  have h2 : 2 ≤ G^[1] b := le_first_iterate_of_le_four hG b (by norm_num)
  have h2n : 2 * genus_bound_1 g ≤ G^[4] b := by
    have h_loc_12770 := iterate_mul_iterate_le_succ hG h_lt_382 h_le_5438
    have := iterate_mul_iterate_le_succ hG (up h2 (by norm_num)) h_loc_12770
    calc 2 * genus_bound_1 g = 2 * (12 * (g * g * g)) := by simp only [genus_bound_1]; ring
      _ ≤ 2 * (4 * 4 * (g * g * g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ _ := this
  have height_bound_prod := iterate_mul_iterate_le_succ hG (hsum.trans hs) (up h2n (by norm_num))
  exact up height_bound_prod (by norm_num)

end growth_condition_of_dedekind_bounds

theorem bounded_number_field_extension : growth_condition_of_dedekind_bounds := by
  intro hV hM hF G G' hGG' hW hSub hL hK hB F _ _ K _ _ hKc hg2
  obtain ⟨hG, hG'⟩ := hGG'
  obtain ⟨G₀, t, y, hm, exists_weighted_homogeneous_monic_relation, stable_subspace_of_commuting_span⟩ := local_absolute_value_bound_5.exists_bounded_integral_projective_family hM hKc rfl hg2
  set n := genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) with hn
  set has_normalized_inverse_data := ∑ k ∈ Finset.range (finrank ℚ F + 1), growth_condition_of_dedekind_bounds.growth_function_bound G (prime_matrix_condition_of_siegel_geometry F K) k
      with h_le_2249
  have h_ne_126 : ((fun O : poi_100 F K => value_1 O t) '' Set.univ).encard ≤ has_normalized_inverse_data :=
    growth_condition_of_dedekind_bounds.encard_image_le_of_finite_subsets _ fun S _ hS =>
      growth_condition_of_dedekind_bounds.degree_dependent_growth_bound hG hF hW hSub hL hK hB hg2 _ G₀ t y rfl hKc rfl hm exists_weighted_homogeneous_monic_relation
          stable_subspace_of_commuting_span S hS
  have hfin : ((fun O : poi_100 F K => value_1 O t) '' Set.univ).Finite := Set.finite_of_encard_le_coe
      h_ne_126
  have hpos : 0 < finrank F⟮t⟯ K := by
    rw [← hm.natDegree_eq]
    exact hm.natDegree_pos
  have hfd : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hlo_133 : ∀ c : F, {O : poi_100 F K | value_1 O t = c}.encard ≤ ((2 * n : ℕ) : ℕ∞) := by
    intro c
    refine ((hV F K).2 t hm.transcendental hfd c).trans ?_
    have : finrank F⟮t⟯ K ≤ n := by
      rw [← hm.natDegree_eq]
      exact exists_weighted_homogeneous_monic_relation.1
    exact_mod_cast (by omega : 2 * finrank F⟮t⟯ K ≤ 2 * n)
  have hcover : (Set.univ : Set (poi_100 F K)) ⊆ ⋃ c ∈ hfin.toFinset, {O | value_1 O t = c} := by
    intro O _
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨O, trivial, rfl⟩) rfl
  have h_loc_18314 : (poi_100 F K).encard ≤ ((has_normalized_inverse_data * (2 * n) : ℕ) : ℕ∞) := by
    have e1 : (poi_100 F K).encard = (Set.univ : Set (poi_100 F K)).encard := by
      rw [Set.encard_univ]
      rfl
    rw [e1]
    refine (Set.encard_le_encard hcover).trans ((local_absolute_value_bound_5.encard_bi_union_le_iterate _ _).trans ?_)
    refine (Finset.sum_le_sum fun c _ => hlo_133 c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (hfin.toFinset.card : ℕ∞) ≤ has_normalized_inverse_data := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card]
      exact h_ne_126
    push_cast
    gcongr
  refine h_loc_18314.trans ?_
  exact_mod_cast (growth_condition_of_dedekind_bounds.lifting_degree_decomposition hG (prime_matrix_condition_of_siegel_geometry F K) (finrank ℚ F)).trans (hG' _)

end Corollaries_1.Curves_1
