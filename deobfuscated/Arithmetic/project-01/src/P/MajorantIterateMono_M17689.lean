import P.PolynomialHeightBound_M83515

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht)

namespace is_absolutely_irreducible

theorem monotone_power_growth_zero : Monotone (power_growth_bound 0) := fun a b h => by
  unfold power_growth_bound
  exact Nat.pow_le_pow_left (by omega) _

theorem self_le_power_growth (b : ℕ) : b ≤ power_growth_bound 0 b := by
  unfold power_growth_bound
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem maj_100 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (power_growth_bound 0)^[i] b ≤ (power_growth_bound 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map monotone_power_growth_zero (self_le_power_growth b) h

theorem successor_cube_le_power_growth (g : ℕ) : (g + 1) ^ 3 ≤ power_growth_bound 0 g := by
  unfold power_growth_bound
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem cubic_input_le_iterated_growth (g : ℕ) : hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) ≤ (power_growth_bound 0)^[10] g := by
  unfold hom_congruence_of_trace_nondegenerate
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact monotone_power_growth_zero.iterate 9 (successor_cube_le_power_growth g)

theorem nested_product_le_power_growth (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ power_growth_bound 0 X := by
  unfold power_growth_bound
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem nested_growth_le_next_bound {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by
  set X := (power_growth_bound 0)^[10] g with hX
  have h_le_6348 : g ≤ X := maj_100 (i := 0) g (Nat.zero_le 10)
  have h₁ : hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) ≤ X := cubic_input_le_iterated_growth g
  calc k * (N * (hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ power_growth_bound 0 X := nested_product_le_power_growth X
    _ = (power_growth_bound 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ hom_congruence_of_trace_nondegenerate 0 2 g := maj_100 g (by norm_num)

theorem finite_place_apply_integer_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem absolute_value_le_exp_log_height {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (translated_modular_norm.lie_hom_of_commutator t) := by
  unfold translated_modular_norm.lie_hom_of_commutator
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem height_div_le_2 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold AbcStatement_1.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem logarithmic_field_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logarithmic_field_height F := by
  unfold logarithmic_field_height
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ log_discriminant F := by
    unfold log_discriminant
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold AbcStatement_1.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end is_absolutely_irreducible

open is_absolutely_irreducible in
theorem absolute_irreducibility : is_absolutely_irreducible := by
  intro _ h_arg_791 har_101 F _ _ k s r g 𝓛 c x V A J hk hs h_lt_130 hsr _ hV blo_104 h_loc_18716
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply h_loc_18716
  have ultrafilter_prime_weight : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℕ) := by exact_mod_cast nested_growth_le_next_bound h_lt_130 hsr
  have h_lt_1250 : 0 < ((hom_congruence_of_trace_nondegenerate 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < power_growth_bound 0 g := by unfold power_growth_bound; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (maj_100 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((hom_congruence_of_trace_nondegenerate 0 2 g : ℕ) : ℝ) with h_loc_7129
  set G₁ : ℝ := ((hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with h_arg_13892
  set N : ℝ := ((s + r : ℕ) : ℝ) with h_loc_22791
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := logarithmic_field_height_nonneg F
  have h_loc_6867 : 1 ≤ height_1 c := by
    unfold height_1
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg_of_number_field (c k)]
  rw [mul_add] at blo_104
  have h_le_8006 : G * height_1 c ≤ J := by nlinarith
  have h_le_448 : G * logarithmic_field_height F ≤ J := by nlinarith
  have h_loc_16021 : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [h_loc_22791]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (height_1 c + ∑ l, ht (x l)) := by
    intro l
    have h := har_101 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← h_arg_13892] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (height_1 c + ∑ l, ht (x l)) := by unfold height_1; ring
  have uniform_points_of_field_descent : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := height_div_le_2 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (height_1 c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * height_1 c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => uniform_points_of_field_descent l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [h_loc_22791]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F) ≤ J := by
    have h_le_2615 : G * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * logarithmic_field_height F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ h_lt_1250
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have h_le_3745 : ∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := h_arg_791 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have h_loc_18213 : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [h_loc_18213, zero_mul, sub_zero]
    exact finite_place_apply_integer_le_one w _
  · intro w l
    rw [h_loc_18213]
    exact le_trans (absolute_value_le_exp_log_height w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 h_le_3745))

end w_arith.FixedDegree_1
