module
public import P.IdealBoundOfNormAndFactorization_M48077

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V.is_adapted_family NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

namespace number_field_ideal_norm_condition

theorem height_le_of_log_place_bound (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ L) : lie_hom_of_commutator x ≤ L := by
  obtain ⟨-, -, -, -, -, -, -, -, hiff, -⟩ := (exists_bihomogeneous_coordinates F).2 x x
  refine (hiff L hL).mpr fun v => ?_
  rcases (v.1.nonneg (x : F)).eq_or_lt with h0 | hpos
  · rw [show v (x : F) = 0 from h0.symm]
    exact (Real.exp_pos L).le
  · exact (Real.log_le_iff_le_exp hpos).mp (h v)

theorem log_plus_le_degree_mul_height (eventually_uniform_galois_estimate : number_ring_ideal_condition) {F : Type} [Field F] [NumberField F] {d : ℕ} (hd : finrank ℚ F = d)
    {x : F} {H : ℝ} (hH : 0 ≤ H) (hx : ht x ≤ H) (v : InfinitePlace F) : max 0 (Real.log (v x)) ≤ d * H := by
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine max_le (mul_nonneg has_matrix_derivative_at_ratio hH) ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using mul_nonneg has_matrix_derivative_at_ratio hH
  · have := (eventually_uniform_galois_estimate F).2 x hx0 v
    rw [hd] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left hx has_matrix_derivative_at_ratio))

theorem dominant_term_le_twice_sum {F φ : Type} [Field F] [NumberField F] [Fintype φ] (v : InfinitePlace F) (x : φ → F)
    (f₀ : φ) (h : ∀ f, f ≠ f₀ → 2 * Fintype.card φ * v (x f) ≤ v (x f₀)) : v (x f₀) ≤ 2 * v (∑ f, x f) := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ f₀)
  have heq : x f₀ = ∑ f, x f + -∑ f ∈ Finset.univ.erase f₀, x f := by rw [← hsplit]; ring
  have h1 : v (x f₀) ≤ v (∑ f, x f) + ∑ f ∈ Finset.univ.erase f₀, v (x f) :=
    calc v (x f₀) = v (∑ f, x f + -∑ f ∈ Finset.univ.erase f₀, x f) := congrArg v heq
      _ ≤ v (∑ f, x f) + v (-∑ f ∈ Finset.univ.erase f₀, x f) := v.1.add_le _ _
      _ = v (∑ f, x f) + v (∑ f ∈ Finset.univ.erase f₀, x f) := congrArg (v (∑ f, x f) + ·) (v.1.map_neg _)
      _ ≤ v (∑ f, x f) + ∑ f ∈ Finset.univ.erase f₀, v (x f) := add_le_add le_rfl (v.1.sum_le _ _)
  have h2 : (Fintype.card φ : ℝ) * (2 * ∑ f ∈ Finset.univ.erase f₀, v (x f)) ≤ Fintype.card φ * v (x f₀) :=
    calc (Fintype.card φ : ℝ) * (2 * ∑ f ∈ Finset.univ.erase f₀, v (x f))
        = ∑ f ∈ Finset.univ.erase f₀, 2 * (Fintype.card φ : ℝ) * v (x f) := by rw [Finset.mul_sum, Finset.mul_sum]; ring_nf
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v (x f₀) := Finset.sum_le_sum fun f hf => h f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ _f : φ, v (x f₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => v.1.nonneg _
      _ = Fintype.card φ * v (x f₀) := by simp
  have hm : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨f₀⟩
  have h3 := le_of_mul_le_mul_left h2 hm
  linarith

theorem log_place_mul_pow_div {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y n β : F} (A : ℕ) (hy : y ≠ 0)
    (hn : n ≠ 0) (hβ : β ≠ 0) :
    Real.log (v (y * n ^ A / β)) = Real.log (v y) + A * Real.log (v n) - Real.log (v β) := by
  have hy' := (show 0 < v y from InfinitePlace.pos_iff.mpr hy).ne'
  have hn' := (show 0 < v n from InfinitePlace.pos_iff.mpr hn).ne'
  have hβ' := (show 0 < v β from InfinitePlace.pos_iff.mpr hβ).ne'
  rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero hy' (pow_ne_zero _ hn')) hβ',
    Real.log_mul hy' (pow_ne_zero _ hn'), Real.log_pow]

theorem mul_le_of_log_add_le {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : Real.log c + Real.log x ≤ Real.log y) : c * x ≤ y := by
  rw [← Real.log_mul hc.ne' hx.ne'] at h
  exact (Real.log_le_log_iff (mul_pos hc hx) hy).mp h

theorem monic_specialization_bound (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (eventually_uniform_galois_estimate : number_ring_ideal_condition) {F ζ : Type} [Field F] [NumberField F]
    [Fintype ζ] {d : ℕ} (hd : finrank ℚ F = d) {K : ℝ}
    (hK : ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
      K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
        ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * number_field_log_bound F)
    (z : ζ → F) {H T₁ : ℝ} (hH : 0 ≤ H) (hz : ∀ i, ht (z i) ≤ H) (hT₁ : 0 ≤ T₁)
    (hK₁ : max K 0 * H + d * (Fintype.card ζ * (d * H)) ≤ d * T₁) :
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * number_field_log_bound F) ∧
      lie_hom_of_commutator n ≤ T₁ + 2 * d * number_field_log_bound F ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i ∧ lie_hom_of_commutator y ≤ T₁ + 2 * d * number_field_log_bound F) ∧
      ∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → T₁ - 2 * d * number_field_log_bound F ≤ Real.log (v (n : F)) := by
  obtain ⟨S, hS⟩ : ∃ S : InfinitePlace F → ℝ, S = fun v => ∑ i, max 0 (Real.log (v (z i))) := ⟨_, rfl⟩
  have hS0 : ∀ v, 0 ≤ S v := fun v => by rw [hS]; exact Finset.sum_nonneg fun i _ => le_max_left _ _
  have h_le_7875 : ∀ v, S v ≤ Fintype.card ζ * (d * H) := fun v => by
    rw [hS]
    calc ∑ i, max 0 (Real.log (v (z i))) ≤ ∑ _i : ζ, (d : ℝ) * H :=
          Finset.sum_le_sum fun i _ => log_plus_le_degree_mul_height eventually_uniform_galois_estimate hd hH (hz i) v
      _ = _ := by simp
  have h_mem_158 : ∀ v i, max 0 (Real.log (v (z i))) ≤ S v := fun v i => by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => max 0 (Real.log (v (z i)))) (fun j _ => le_max_left _ _)
      (Finset.mem_univ i)
  have h_loc_2456 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have h_le_3987 : K * H ≤ ∑ v : InfinitePlace F, v.mult * (T₁ - S v) :=
    calc K * H ≤ max K 0 * H := mul_le_mul_of_nonneg_right (le_max_left _ _) hH
      _ ≤ d * (T₁ - Fintype.card ζ * (d * H)) := by linarith
      _ = ∑ v : InfinitePlace F, v.mult * (T₁ - Fintype.card ζ * (d * H)) := by rw [← Finset.sum_mul, h_loc_2456]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by linarith [h_le_7875 v]) (Nat.cast_nonneg _)
  obtain ⟨n, form_nonneg_of_mem, hy, hn⟩ := hK z H hH hz (fun v => T₁ - S v) h_le_3987
  have h_le_8600 : 0 ≤ 2 * (d : ℝ) * number_field_log_bound F := by have := (exists_bihomogeneous_coordinates F).1; positivity
  have height_linear_forms_le : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ - S v + 2 * d * number_field_log_bound F := fun v => by
    linarith [(abs_le.mp (hn v)).2]
  have h_loc_4055 : (n : F) ≠ 0 := by exact_mod_cast form_nonneg_of_mem
  have h_loc_20714 : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * number_field_log_bound F := fun v => by
    linarith [height_linear_forms_le v, hS0 v]
  refine ⟨n, form_nonneg_of_mem, h_loc_20714, height_le_of_log_place_bound exists_bihomogeneous_coordinates (by linarith) h_loc_20714, fun i => ?_, fun v wed_100 => ?_⟩
  · obtain ⟨y, hyz⟩ := hy i
    refine ⟨y, hyz, height_le_of_log_place_bound exists_bihomogeneous_coordinates (by linarith) fun v => ?_⟩
    rw [hyz, map_mul]
    rcases eq_or_ne (z i) 0 with h0 | h0
    · simp only [h0, map_zero, mul_zero, Real.log_zero]
      linarith
    · have h_loc_21909 := (show 0 < v (n : F) from InfinitePlace.pos_iff.mpr h_loc_4055).ne'
      have bounded_specialize_integer_variables := (show 0 < v (z i) from InfinitePlace.pos_iff.mpr h0).ne'
      rw [Real.log_mul h_loc_21909 bounded_specialize_integer_variables]
      linarith [height_linear_forms_le v, h_mem_158 v i, le_max_right 0 (Real.log (v (z i)))]
  · have h_loc_24510 : S v = 0 := by
      rw [hS]
      exact Finset.sum_eq_zero fun i _ => max_eq_left (Real.log_nonpos (v.1.nonneg _) (wed_100 i))
    linarith [(abs_le.mp (hn v)).1]

theorem small_range_convex_hull (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (witt_variable_renaming_of_polynomial_bounds : witt_variable_renaming_condition) {F φ : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (a : InfinitePlace F → φ) (f : φ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ y : 𝓞 F, y ≠ 0 ∧ lie_hom_of_commutator y ≤ Y + 2 * d * number_field_log_bound F ∧
      (∀ v, a v = f → Y - 2 * d * number_field_log_bound F ≤ Real.log (v (y : F))) ∧
      ∀ v, a v ≠ f → Real.log (v (y : F)) ≤ 2 * d * number_field_log_bound F := by
  classical
  have h_le_8600 : 0 ≤ 2 * (d : ℝ) * number_field_log_bound F := by have := (exists_bihomogeneous_coordinates F).1; positivity
  obtain ⟨y, -, hy0, hy⟩ := witt_variable_renaming_of_polynomial_bounds F ⊤ top_ne_bot (fun v => if a v = f then Y else 0) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  rw [hd] at hy
  have height_linear_forms_le : ∀ v : InfinitePlace F, Real.log (v (y : F)) ≤ Y + 2 * d * number_field_log_bound F := fun v => by
    have := (abs_le.mp (hy v)).2
    split_ifs at this <;> linarith
  refine ⟨y, hy0, height_le_of_log_place_bound exists_bihomogeneous_coordinates (by linarith) height_linear_forms_le, fun v wed_100 => ?_, fun v wed_100 => ?_⟩
  · have := (abs_le.mp (hy v)).1
    simp only [wed_100, ↓reduceIte] at this
    linarith
  · have := (abs_le.mp (hy v)).2
    simp only [wed_100, ↓reduceIte] at this
    linarith

end number_field_ideal_norm_condition

open number_field_ideal_norm_condition in
theorem ideal_norm_bound_8 : number_field_ideal_norm_condition := by
  intro exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds eventually_uniform_galois_estimate sized ζ φ _ _ d A C
  obtain ⟨K, hK⟩ := sized d ζ
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ x : ℝ, x = C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ x : ℝ, x = 4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1 :=
    ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ x : ℝ, x = d * (4 * d + 4 * A * d + 1) := ⟨_, rfl⟩
  refine ⟨⌈a₁ + (b₁ + 2 * d) + e₁⌉₊, ?_⟩
  intro F _ _ hd J T z β a blo_104 hz hβ ha adj_101 h_lt_1099
  have h_le_1291 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have hJ1 : 1 ≤ J := h_le_1291.trans blo_104
  have h_loc_16021 : 0 ≤ J := by linarith
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by rw [← hd]; exact Nat.one_le_cast.mpr Module.finrank_pos
  have h_loc_7097 : 0 ≤ C₀ := hC₀ ▸ le_max_right _ _
  have hK₀ : 0 ≤ max K 0 := le_max_right _ _
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hm1 : (1 : ℝ) ≤ Fintype.card φ := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨a v₀⟩)
  have h_le_4430 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by linarith)
  have h_le_3681 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right (hC₀ ▸ le_max_left _ _) h_loc_16021
  have h_loc_2456 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have hN : a₁ + (b₁ + 2 * d) + e₁ ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) := Nat.le_ceil _
  have h_ne_zero_515 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have h_le_2550 : 0 ≤ b₁ := by
    have : 0 ≤ 4 * (d : ℝ) + 4 * A * d + 2 * d * C₀ + 1 := by positivity
    linarith
  have h_le_3985 : 0 ≤ e₁ := by rw [he₁]; positivity
  have h_loc_11221 : (d : ℝ) * number_field_log_bound F ≤ d * J := mul_le_mul_of_nonneg_left blo_104 (by linarith)
  obtain ⟨T₁, hT₁⟩ : ∃ x : ℝ, x = T + (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := ⟨_, rfl⟩
  have h_le_8424 : T ≤ T₁ := by
    have : 0 ≤ (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := by positivity
    linarith
  have hH : 0 ≤ C₀ * J := mul_nonneg h_loc_7097 h_loc_16021
  have hK₁ : max K 0 * (C₀ * J) + d * (Fintype.card ζ * (d * (C₀ * J))) ≤ d * T₁ := by
    have h1 : max K 0 * (C₀ * J) ≤ d * (max K 0 * (C₀ * J)) := le_mul_of_one_le_left (by positivity) exists_normalized_moment_derivative
    have h2 : 0 ≤ d * T := mul_nonneg (by linarith) adj_101
    rw [hT₁]
    linarith
  choose n form_nonneg_of_mem h_loc_9618 h_arg_11477 hw h_loc_11501 using fun f =>
    monic_specialization_bound exists_bihomogeneous_coordinates eventually_uniform_galois_estimate hd (hK F hd) (z f) hH (fun i => (hz f i).trans h_le_3681) (by linarith) hK₁
  choose w hwz h_loc_13724 using hw
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = b₁ * J := ⟨_, rfl⟩
  choose y hy0 h_le_2257 h_loc_23267 h_arg_755 using fun f => small_range_convex_hull exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds hd a f (hY ▸ mul_nonneg h_le_2550 h_loc_16021)
  have h_ne_zero_1056 : ∀ f, β f ≠ 0 := fun f => (hβ f).1
  have h_loc_4055 : ∀ f, (n f : F) ≠ 0 := fun f => by exact_mod_cast form_nonneg_of_mem f
  have h_loc_1219 : ∀ f, (y f : F) ≠ 0 := fun f => by exact_mod_cast hy0 f
  have h_loc_12144 : ∀ (v : InfinitePlace F) f, |Real.log (v (β f))| ≤ d * (C₀ * J) := fun v f => by
    have := (eventually_uniform_galois_estimate F).2 (β f) (h_ne_zero_1056 f) v
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((hβ f).2.trans h_le_3681) (Nat.cast_nonneg _))
  have hpos : ∀ (v : InfinitePlace F) f, 0 < v ((y f : F) * n f ^ A / β f) := fun v f =>
    InfinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero (h_loc_1219 f) (pow_ne_zero _ (h_loc_4055 f))) (h_ne_zero_1056 f))
  have exh_100 : ∀ (v : InfinitePlace F) f, Real.log (v ((y f : F) * n f ^ A / β f)) =
      Real.log (v (y f : F)) + A * Real.log (v (n f : F)) - Real.log (v (β f)) := fun v f =>
    log_place_mul_pow_div v A (h_loc_1219 f) (h_loc_4055 f) (h_ne_zero_1056 f)
  have hei_109 : ∀ v : InfinitePlace F, Y - 2 * d * number_field_log_bound F + A * (T₁ - 2 * d * number_field_log_bound F) - Real.log (v (β (a v))) ≤
      Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) := fun v => by
    rw [exh_100]
    have := mul_le_mul_of_nonneg_left (h_loc_11501 (a v) v (ha v)) h_ne_zero_861
    linarith [h_loc_23267 (a v) v rfl]
  have hdom : ∀ (v : InfinitePlace F) f, f ≠ a v →
      2 * Fintype.card φ * v ((y f : F) * n f ^ A / β f) ≤ v ((y (a v) : F) * n (a v) ^ A / β (a v)) :=
    fun v f hf => by
    refine mul_le_of_log_add_le (by linarith) (hpos v f) (hpos v (a v)) ?_
    have h1 := hei_109 v
    rw [exh_100]
    have h2 := mul_le_mul_of_nonneg_left (h_loc_9618 f v) h_ne_zero_861
    have h3 := h_arg_755 f v (Ne.symm hf)
    have h4 := abs_le.mp (h_loc_12144 v f)
    have h5 := abs_le.mp (h_loc_12144 v (a v))
    have h7 : (A : ℝ) * d * number_field_log_bound F ≤ A * d * J := mul_le_mul_of_nonneg_left blo_104 (by positivity)
    have h_loc_9582 : Real.log (2 * Fintype.card φ) ≤ Real.log (2 * Fintype.card φ) * J := le_mul_of_one_le_right h_le_4430 hJ1
    have h_diff_28 : Y = (4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1) * J := by rw [hY, hb₁]
    linarith
  have hΘ : ∀ v : InfinitePlace F,
      v ((y (a v) : F) * n (a v) ^ A / β (a v)) ≤ 2 * v (∑ f, (y f : F) * n f ^ A / β f) := fun v =>
    dominant_term_le_twice_sum v (fun f => (y f : F) * n f ^ A / β f) (a v) (hdom v)
  have hX : ∀ v : InfinitePlace F, Y + 2 * d * number_field_log_bound F + A * (T₁ + 2 * d * number_field_log_bound F) - (4 * d + 4 * A * d + 1) * number_field_log_bound F ≤
      Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v))) := fun v => by
    have h1 : Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) - Real.log 2 ≤
        Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) := by
      rw [← Real.log_div (hpos v (a v)).ne' two_ne_zero]
      exact Real.log_le_log (div_pos (hpos v (a v)) two_pos) (by linarith [hΘ v])
    have h2 := hei_109 v
    have h3 : Real.log 2 ≤ number_field_log_bound F := (Real.log_two_lt_d9.le.trans (by norm_num)).trans h_le_1291
    linarith
  refine ⟨n, w, y, T₁ + 2 * d * number_field_log_bound F, Y + 2 * d * number_field_log_bound F, fun f => ⟨form_nonneg_of_mem f, h_arg_11477 f, fun i => ⟨hwz f i, h_loc_13724 f i⟩⟩,
    h_le_2257, ?_, ?_, ?_, InfinitePlace.pos_iff.mp (by linarith [hΘ v₀, hpos v₀ (a v₀)]), ?_⟩
  · have : 0 ≤ 2 * (d : ℝ) * number_field_log_bound F := by positivity
    linarith
  · have : a₁ * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) h_loc_16021
    have e : a₁ * J = (C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d) * J := by rw [ha₁]
    rw [hT₁]
    linarith
  · have : (b₁ + 2 * d) * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) h_loc_16021
    rw [hY]
    linarith
  · have hs : ∑ v : InfinitePlace F, v.mult * (Y + 2 * d * number_field_log_bound F + A * (T₁ + 2 * d * number_field_log_bound F) -
        (4 * d + 4 * A * d + 1) * number_field_log_bound F) ≤ ∑ v : InfinitePlace F, v.mult *
        (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hX v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_loc_2456] at hs
    have : e₁ * number_field_log_bound F ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * number_field_log_bound F := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : e₁ * number_field_log_bound F = d * (4 * d + 4 * A * d + 1) * number_field_log_bound F := by rw [he₁]
    linarith

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
