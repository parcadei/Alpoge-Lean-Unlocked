import P.MultiindexOfDegree_M77075
import P.Jump_M35996
import P.NumberFieldPolynomialBoundHolds_M93010

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.is_adapted_family.ArithmeticSpecialization_2
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

namespace multivariate_field_equation

variable {G : ℕ → ℕ} {b : ℕ}

theorem prime_power_window_iterate_bound (h : Num_100 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x + y ≤ G^[l] b :=
  h.up (h.lev_100 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem prime_power_window_iterate_bound_1 (h : Num_100 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x * y ≤ G^[l] b :=
  h.up (h.mat_101 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem add_le_iterate_of_max_le (h : Num_100 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x ^ y ≤ G^[l] b :=
  h.up (h.pow_le_span_bounded_monomials (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem iterate_bound_of_succ_le (h : Num_100 G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) : G x ≤ G^[l] b :=
  h.up (h.apply_le_iterate_succ hx) hl

theorem iterate_window_comparison (h : Num_100 G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) :
    x.factorial ≤ G^[l] b :=
  h.up (h.factorial_mul_exp_pow_le hx) hl

theorem le_prime_power_window_iterate (h : Num_100 G) (c : ℕ) : c ≤ G^[c] b := (Nat.le_add_left c b).trans (h.add_le_iterate_succ_of_le_iterate_2 c b)

theorem iterate_bound_of_theta_locus {G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {i x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99 := by omega) :
    x ≤ G' b :=
  (theta_locus_at.lift (i := 0) blo_104).le hx hi

theorem matrix_bound_mono_3 {d : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {C C' : ℝ} (hC : C ≤ C')
    (h : uniform_interpolation_bound d μ C) : uniform_interpolation_bound d μ C' := by
  intro F _ _ hd y w L Y hL hy exh_100 hind
  have h_le_8600 : 1 ≤ number_field_log_bound F := (number_field_polynomial_bound_holds_6 F).1
  have h_le_1259 : C * number_field_log_bound F ≤ C' * number_field_log_bound F := mul_le_mul_of_nonneg_right hC (by linarith)
  obtain ⟨t, v, dif_105, hb⟩ := h F hd y w L Y hL hy (by linarith) hind
  exact ⟨t, v, dif_105, fun b i => ⟨(hb b i).1.trans (by linarith), (hb b i).2⟩⟩

theorem one_le_mul_min {x y z : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ x * y) (hz : 1 ≤ x * z) : 1 ≤ x * min y z := by
  rw [mul_min_of_nonneg _ _ hx]; exact le_min hy hz

end multivariate_field_equation


set_option maxHeartbeats 800000 in
open multivariate_field_equation in
theorem multivariate_field_equation_holds : multivariate_field_equation := by
  intro h_arg_10424 h_le_8207 h_arg_10989 h_loc_18205 hP G G' blo_104 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g r
    hn hsize hden hnum hgr
  have hG : Num_100 G := blo_104.1
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hgr)
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨r₀, hr₀⟩ : ∃ x : ℝ, x = 1 / g := ⟨_, rfl⟩
  have h_lt_1276 : 0 < r₀ := by rw [hr₀]; positivity
  have h_loc_11584 : (g : ℝ) * r₀ = 1 := by rw [hr₀]; field_simp
  have h_le_1400 : r₀ ≤ 1 := by nlinarith
  have hr₀r : r₀ ≤ r := by nlinarith
  have hN₀ : parameter_polynomial_size_condition γ α den (G g) := by
    obtain ⟨h1, h2⟩ := bound γ α den g hden
    exact ⟨fun R _ c => (h1 R c).trans (hG.weight_lt_of_boundary_bound g).le, h2⟩
  have h_loc_21562 : ∀ q, parameter_polynomial_size_condition γ (parameter_index_type α β (multiindex_of_degree σ κ))
      (auxiliary_relation_polynomials den num e u a E (Subtype.val : multiindex_of_degree σ κ → σ →₀ ℕ) q) (G (g + 2)) := by
    intro q
    obtain ⟨h1, h2⟩ := bound _ _ _ (g + 2) (h_le_8207 γ α β σ den num e u a E κ g hden hnum (by omega) q)
    exact ⟨fun R _ c => (h1 R c).trans (hG.weight_lt_of_boundary_bound _).le, h2⟩
  obtain ⟨C, h_le_5179, hC⟩ := short d (multiindex_of_degree σ κ)
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  have h_loc_7097 : 0 ≤ C₀ := hC₀ ▸ le_max_right C 0
  have h_loc_16799 : |C₀| = C₀ := abs_of_nonneg h_loc_7097
  have h_loc_7314 : uniform_interpolation_bound d (multiindex_of_degree σ κ) C₀ := matrix_bound_mono_3 (hC₀ ▸ le_max_left C 0) hC
  have h_le_7327 : C₀ ≤ (G (d + card (multiindex_of_degree σ κ)) : ℝ) := hC₀ ▸ max_le h_le_5179 (Nat.cast_nonneg _)
  obtain ⟨c₀, h_le_5016, hc₀⟩ := algebra d (G g) n k a a' κ E hn
  obtain ⟨W₀, h_loc_19809⟩ : ∃ x : ℝ, x = r₀ + κ * k + |C₀| + 1 := ⟨_, rfl⟩
  obtain ⟨ModularBranchData, h_mem_1963⟩ : ∃ x : ℝ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = k + a * k + (d + 1 + E) * ModularBranchData + 2 * W₀ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = k + d * (2 * ModularBranchData + W₀ + card (multiindex_of_degree σ κ) * W₀ +
      (card (multiindex_of_degree σ κ)).factorial) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℕ, x = 2 + κ * k + G (d + card (multiindex_of_degree σ κ)) := ⟨_, rfl⟩
  obtain ⟨exists_factorial_unit_bound, hpn⟩ : ∃ x : ℕ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℕ, x = k + a * k + (d + 1 + E) * exists_factorial_unit_bound + 2 * w := ⟨_, rfl⟩
  obtain ⟨theta_conjugation_inverse_matrix, haN⟩ : ∃ x : ℕ, x = c₀ * t + 1 + a' * w + d * a' * w := ⟨_, rfl⟩
  obtain ⟨map_polynomial_family_comp, h_ne_zero_1195⟩ : ∃ x : ℕ, x = theta_conjugation_inverse_matrix + w + g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = k + d * (2 * exists_factorial_unit_bound + w + card (multiindex_of_degree σ κ) * w +
      (card (multiindex_of_degree σ κ)).factorial) := ⟨_, rfl⟩
  have h_loc_22636 : (0 : ℝ) ≤ κ * k := by positivity
  have h_le_8614 : 0 ≤ W₀ := by rw [h_loc_19809]; linarith [abs_nonneg C₀]
  have h_le_8623 : W₀ ≤ w := by rw [h_loc_19809, h_loc_16799, hw]; push_cast; linarith
  have h_loc_15622 : ModularBranchData = exists_factorial_unit_bound := by rw [h_mem_1963, hpn]; push_cast; ring
  have h_loc_10696 : T ≤ t := by rw [hT, ht, h_loc_15622]; push_cast; linarith
  have adj_101 : 0 ≤ T := by
    rw [hT, h_loc_15622]
    have : (0 : ℝ) ≤ (d + 1 + E) * exists_factorial_unit_bound := by positivity
    have : (0 : ℝ) ≤ a * k := by positivity
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h_le_4735 : K₁ ≤ K := by
    rw [hK₁, hK, h_loc_15622]
    have := mul_le_mul_of_nonneg_left h_le_8623 (by positivity : (0 : ℝ) ≤ d * (1 + card (multiindex_of_degree σ κ)))
    push_cast; linarith
  have hAa : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ theta_conjugation_inverse_matrix := by
    have := mul_le_mul_of_nonneg_left h_loc_10696 (by positivity : (0 : ℝ) ≤ c₀)
    have := mul_le_mul_of_nonneg_left h_le_8623 (by positivity : (0 : ℝ) ≤ a' + d * a')
    rw [haN]; push_cast; linarith
  have h_ne_zero_861 : 0 ≤ c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c₀) adj_101
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ a' + d * a') h_le_8614
    linarith
  have h_le_6722 : g ≤ map_polynomial_family_comp := by rw [h_ne_zero_1195]; omega
  have h_le_2436 : w ≤ map_polynomial_family_comp := by rw [h_ne_zero_1195]; omega
  have h_le_3651 : theta_conjugation_inverse_matrix ≤ map_polynomial_family_comp := by rw [h_ne_zero_1195]; omega
  have h_loc_23078 : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ map_polynomial_family_comp := hAa.trans (by exact_mod_cast h_le_3651)
  have h_le_6269 : W₀ ≤ map_polynomial_family_comp := h_le_8623.trans (by exact_mod_cast h_le_2436)
  have hdb : d ≤ map_polynomial_family_comp := by omega
  have h_loc_19016 : 1 ≤ (map_polynomial_family_comp : ℝ) * r₀ := by
    have := mul_le_mul_of_nonneg_right (show (g : ℝ) ≤ map_polynomial_family_comp by exact_mod_cast h_le_6722) h_lt_1276.le
    linarith
  obtain ⟨Γ, hΓ, h_loc_23877⟩ := h_loc_18205 _ W₀ r₀ d map_polynomial_family_comp h_ne_zero_861 h_le_8614 h_lt_1276 h_loc_23078 h_le_6269 hdb h_loc_19016
  have h_le_292 : ∑ j ∈ Finset.range d, Γ j ≤ d * (6 * map_polynomial_family_comp ^ 3 + 2) ^ (d + 1) := by
    calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ _j ∈ Finset.range d, (6 * map_polynomial_family_comp ^ 3 + 2) ^ (d + 1) :=
          Finset.sum_le_sum fun j hj => (h_loc_23877 j).trans
            (Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hj; omega))
      _ = d * (6 * map_polynomial_family_comp ^ 3 + 2) ^ (d + 1) := by simp
  obtain ⟨k₀, hk₀⟩ : ∃ x : ℕ, x = G (d + G g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) := ⟨_, rfl⟩
  have h_loc_3680 : auxiliary_parameter_condition d (G g) n k a a' κ E c₀ Γ k₀ := by rw [hk₀]; exact hc₀ Γ
  obtain ⟨k', hk'⟩ : ∃ x : ℕ, x = k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j +
      ∑ _q : β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ, G (g + 2) + ⌈K₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρ', h_arg_9856, h_loc_17569⟩ := wide d (parameter_index_type α β (multiindex_of_degree σ κ))
    (β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ) n (d + 1) k' hn (by omega)
  have h_lt_785 : 0 < ρ' := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  have eta_100 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have transcendence_basis_specialization_step : k ≤ G^[0] g := by show k ≤ g; omega
  have ld : d ≤ G^[0] g := by show d ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have h_le_710 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have h_loc_24667 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have h_le_7245 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have exists_square_decomposition_of_quartic : 2 ≤ G^[2] g := le_prime_power_window_iterate hG 2
  have exi_119 : 3 ≤ G^[3] g := le_prime_power_window_iterate hG 3
  have exists_affine_fourth_power_repr : 4 ≤ G^[4] g := le_prime_power_window_iterate hG 4
  have height_succ_le_pow_two : 6 ≤ G^[6] g := le_prime_power_window_iterate hG 6
  have h_loc_10482 : 8 ≤ G^[8] g := le_prime_power_window_iterate hG 8
  have h_le_6366 : κ + 1 ≤ G^[1] g := prime_power_window_iterate_bound hG h_le_710 l1
  have lm : card (multiindex_of_degree σ κ) ≤ G^[2] g := (h_arg_10989 σ κ).trans (add_le_iterate_of_max_le hG h_le_6366 h_le_7245)
  have h_le_1399 : G g ≤ G^[1] g := iterate_bound_of_succ_le hG eta_100
  have h_le_5680 : G (d + card (multiindex_of_degree σ κ)) ≤ G^[4] g := iterate_bound_of_succ_le hG (prime_power_window_iterate_bound (l := 3) hG ld lm)
  have lw : w ≤ G^[5] g := by
    rw [hw]; exact prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 3) hG exists_square_decomposition_of_quartic (prime_power_window_iterate_bound_1 (l := 1) hG h_le_710 transcendence_basis_specialization_step)) h_le_5680
  have h_le_801 : exists_factorial_unit_bound ≤ G^[4] g := by
    rw [hpn]; exact prime_power_window_iterate_bound hG (prime_power_window_iterate_bound_1 (l := 2) hG h_le_1399 (prime_power_window_iterate_bound (l := 1) hG transcendence_basis_specialization_step l1)) (prime_power_window_iterate_bound_1 (l := 3) hG exists_square_decomposition_of_quartic ld)
  have differential_integral_condition_of_trace : d + 1 ≤ G^[1] g := prime_power_window_iterate_bound hG ld l1
  have lt : t ≤ G^[7] g := by
    rw [ht]
    exact prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 6) hG (prime_power_window_iterate_bound (l := 2) hG transcendence_basis_specialization_step (prime_power_window_iterate_bound_1 (l := 1) hG la transcendence_basis_specialization_step))
      (prime_power_window_iterate_bound_1 (l := 5) hG (prime_power_window_iterate_bound (l := 2) hG differential_integral_condition_of_trace lE) h_le_801)) (prime_power_window_iterate_bound_1 (l := 6) hG exists_square_decomposition_of_quartic lw)
  have h_le_5787 : d + G g + n + k + a + a' + κ + E ≤ G^[8] g :=
    prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 7) hG (prime_power_window_iterate_bound (l := 6) hG (prime_power_window_iterate_bound (l := 5) hG (prime_power_window_iterate_bound (l := 4) hG
      (prime_power_window_iterate_bound (l := 3) hG (prime_power_window_iterate_bound (l := 2) hG ld h_le_1399) ln) transcendence_basis_specialization_step) la) la') h_le_710) lE
  have h_le_5440 : c₀ ≤ G^[9] g := h_le_5016.trans (iterate_bound_of_succ_le hG h_le_5787)
  have h_le_3572 : theta_conjugation_inverse_matrix ≤ G^[13] g := by
    rw [haN]
    exact prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 12) hG (prime_power_window_iterate_bound (l := 11) hG (prime_power_window_iterate_bound_1 (l := 10) hG h_le_5440 lt) l1)
      (prime_power_window_iterate_bound_1 (l := 6) hG la' lw)) (prime_power_window_iterate_bound_1 (l := 6) hG (prime_power_window_iterate_bound_1 (l := 1) hG ld la') lw)
  have h_loc_12401 : map_polynomial_family_comp ≤ G^[15] g := by rw [h_ne_zero_1195]; exact prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 14) hG h_le_3572 lw) eta_100
  have h_le_2401 : ∑ j ∈ Finset.range d, Γ j ≤ G^[20] g := h_le_292.trans (prime_power_window_iterate_bound_1 hG ld (add_le_iterate_of_max_le (l := 19) hG
    (prime_power_window_iterate_bound (l := 18) hG (prime_power_window_iterate_bound_1 (l := 17) hG height_succ_le_pow_two (add_le_iterate_of_max_le (l := 16) hG h_loc_12401 exi_119)) exists_square_decomposition_of_quartic) differential_integral_condition_of_trace))
  have h_le_5615 : k₀ ≤ G^[22] g := by rw [hk₀]; exact iterate_bound_of_succ_le hG (prime_power_window_iterate_bound (l := 21) hG h_le_5787 h_le_2401)
  have h_le_7708 : ⌈T⌉₊ ≤ G^[7] g := (Nat.ceil_le.2 h_loc_10696).trans lt
  have h_le_2713 : card (multiindex_of_degree σ κ) * card (multiindex_of_degree σ κ) ≤ G^[3] g := prime_power_window_iterate_bound_1 hG lm lm
  have h_mem_738 : card (β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ) =
      card β + (2 + card (multiindex_of_degree σ κ) * card (multiindex_of_degree σ κ)) := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod]
  have h_le_4062 : card (β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ) ≤ G^[5] g := by
    rw [h_mem_738]; exact prime_power_window_iterate_bound hG h_loc_24667 (prime_power_window_iterate_bound (l := 4) hG exists_square_decomposition_of_quartic h_le_2713)
  have h_loc_3203 : ∑ _q : β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ, G (g + 2) =
      card (β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ) * G (g + 2) := by
    simp [Finset.sum_const, Finset.card_univ]
  have h_loc_15243 : ∑ _q : β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ, G (g + 2) ≤ G^[6] g := by
    rw [h_loc_3203]; exact prime_power_window_iterate_bound_1 hG h_le_4062 (iterate_bound_of_succ_le (l := 4) hG (prime_power_window_iterate_bound (l := 3) hG eta_100 exists_square_decomposition_of_quartic))
  have h_loc_24946 : ⌈K₁⌉₊ ≤ G^[10] g := by
    refine (Nat.ceil_le.2 h_le_4735).trans ?_
    rw [hK]
    exact prime_power_window_iterate_bound hG transcendence_basis_specialization_step (prime_power_window_iterate_bound_1 (l := 9) hG ld (prime_power_window_iterate_bound (l := 8) hG (prime_power_window_iterate_bound (l := 7) hG
      (prime_power_window_iterate_bound (l := 6) hG (prime_power_window_iterate_bound_1 (l := 5) hG exists_square_decomposition_of_quartic h_le_801) lw) (prime_power_window_iterate_bound_1 (l := 6) hG lm lw)) (iterate_window_comparison (l := 3) hG lm)))
  have h_loc_10834 : k' ≤ G^[28] g := by
    rw [hk']
    exact prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 27) hG (prime_power_window_iterate_bound (l := 26) hG (prime_power_window_iterate_bound (l := 25) hG (prime_power_window_iterate_bound (l := 24) hG
      (prime_power_window_iterate_bound (l := 23) hG h_le_5615 transcendence_basis_specialization_step) exists_square_decomposition_of_quartic) h_le_7708) h_le_2401) h_loc_15243) h_loc_24946
  have h_le_7038 : card (parameter_index_type α β (multiindex_of_degree σ κ)) = card α + card β +
      (4 + (card (multiindex_of_degree σ κ) + card (multiindex_of_degree σ κ) * (card (multiindex_of_degree σ κ) * 2))) := by
    simp only [parameter_index_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h_le_8271 : card (parameter_index_type α β (multiindex_of_degree σ κ)) ≤ G^[7] g := by
    rw [h_le_7038]
    exact prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 1) hG lα h_loc_24667) (prime_power_window_iterate_bound (l := 6) hG exists_affine_fourth_power_repr (prime_power_window_iterate_bound (l := 5) hG lm
      (prime_power_window_iterate_bound_1 (l := 4) hG lm (prime_power_window_iterate_bound_1 (l := 3) hG lm exists_square_decomposition_of_quartic))))
  have h_loc_4045 : G (d + card (parameter_index_type α β (multiindex_of_degree σ κ)) +
      card (β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ) + n + (d + 1) + k') ≤ G^[30] g :=
    iterate_bound_of_succ_le hG (prime_power_window_iterate_bound (l := 29) hG (prime_power_window_iterate_bound (l := 11) hG (prime_power_window_iterate_bound (l := 10) hG (prime_power_window_iterate_bound (l := 9) hG
      (prime_power_window_iterate_bound (l := 8) hG ld h_le_8271) h_le_4062) ln) differential_integral_condition_of_trace) h_loc_10834)
  have h_le_6531 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg.trans (iterate_bound_of_theta_locus blo_104 eta_100)
  have h_loc_13045 : ((4 * g * (G (d + card (multiindex_of_degree σ κ)) + 1) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast iterate_bound_of_theta_locus blo_104 (prime_power_window_iterate_bound_1 (l := 6) hG (prime_power_window_iterate_bound_1 (l := 5) hG exists_affine_fourth_power_repr eta_100) (prime_power_window_iterate_bound (l := 5) hG h_le_5680 l1))
  have h_loc_21386 : ((8 * E * d ^ 2 + 1 : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast iterate_bound_of_theta_locus blo_104 (prime_power_window_iterate_bound (l := 11) hG (prime_power_window_iterate_bound_1 (l := 10) hG (prime_power_window_iterate_bound_1 (l := 9) hG h_loc_10482 lE)
      (add_le_iterate_of_max_le (l := 3) hG ld exists_square_decomposition_of_quartic)) l1)
  have h_loc_4288 := iterate_bound_of_theta_locus blo_104 (prime_power_window_iterate_bound_1 (l := 31) hG
    (prime_power_window_iterate_bound (l := 7) hG h_loc_15243 l1) h_loc_4045)
  have h_loc_13813 : (0 : ℝ) ≤ G' g := by linarith
  have h₁ : (1 : ℝ) ≤ G' g * 1 := by linarith
  have h₂ : (1 : ℝ) ≤ G' g * (r₀ / (4 * (|C₀| + 1))) := by
    rw [h_loc_16799, hr₀, div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    push_cast at h_loc_13045
    have := mul_le_mul_of_nonneg_left h_le_7327 (by positivity : (0 : ℝ) ≤ 4 * g)
    linarith
  have h₃ : (1 : ℝ) ≤ G' g * (1 / (8 * E * d ^ 2 + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h_loc_21386
  have h₄ : (1 : ℝ) ≤ G' g *
      (ρ' / (((∑ _q : β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ, G (g + 2) : ℕ) : ℝ) + 1)) := by
    generalize ∑ _q : β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ, G (g + 2) = S at h_loc_4288 ⊢
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have h4 : ((S + 1 : ℝ)) * G (d + card (parameter_index_type α β (multiindex_of_degree σ κ)) +
        card (β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ) + n + (d + 1) + k') ≤ G' g := by
      exact_mod_cast h_loc_4288
    have := mul_le_mul_of_nonneg_right h4 h_lt_785.le
    have := mul_le_mul_of_nonneg_left h_arg_9856 (by positivity : (0 : ℝ) ≤ S + 1)
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = min (min 1 (r₀ / (4 * (|C₀| + 1))))
      (min (1 / (8 * E * d ^ 2 + 1))
        (ρ' / (((∑ _q : β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ, G (g + 2) : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
  have h_lt_112 : 0 < ρ := by
    rw [hρ]
    refine lt_min (lt_min one_pos (div_pos h_lt_1276 (by positivity))) (lt_min (by positivity) (div_pos h_lt_785
      (by positivity)))
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]
    exact one_le_mul_min h_loc_13813 (one_le_mul_min h_loc_13813 h₁ h₂) (one_le_mul_min h_loc_13813 h₃ h₄)
  have h_loc_21646 := h_arg_10424 number_field_polynomial_bound_holds_6 hP γ α β σ den num e u n k d a a' κ E r₀ hn h_lt_1276 (G g) c₀ k₀ k' C₀ ρ' ρ
    (fun _ => G (g + 2)) Γ hN₀ h_loc_21562 h_loc_7314 h_loc_3680 (by subst h_loc_19809 h_mem_1963 hT hK₁; exact ⟨hΓ, hk'.ge⟩) h_lt_785 h_loc_17569 h_lt_112
    (hρ ▸ (min_le_left _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_left _ _).trans (min_le_right _ _))
    (hρ ▸ (min_le_right _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_right _ _).trans (min_le_right _ _))
  intro F _ _ hd J γ' c z τ M hIP hγ' h_loc_15676 h_loc_5765
  obtain ⟨H, hH, hhom, co_mul_vec_eq_map_of_real_mul_vec, exi_115⟩ := h_loc_21646 F hd J γ' c z τ M hIP hγ' h_loc_15676 h_loc_5765
  have h_loc_16021 : 0 ≤ J := by
    have h1 := hIP.discr
    have h2 := (number_field_polynomial_bound_holds_6 F).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h2.trans h1)) h_lt_112.le).le
  exact ⟨H, hH, hhom, fun i => (co_mul_vec_eq_map_of_real_mul_vec i).trans (mul_le_mul_of_nonneg_right hr₀r h_loc_16021), exi_115⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.FiniteIndexData
