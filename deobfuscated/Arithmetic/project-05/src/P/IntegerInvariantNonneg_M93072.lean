module
public import P.IdealBoundOfNormAndFactorization_M48077

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V w_arith.V.is_adapted_family NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

namespace ideal_factorization_condition_3

variable {F : Type} [Field F] [NumberField F]

theorem height_prod_le_add (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := ((exists_bihomogeneous_coordinates F).2 x y).1

theorem commutator_size_add_le (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x y : 𝓞 F) : lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 := ((exists_bihomogeneous_coordinates F).2 x y).2.1

theorem integer_invariant_nonneg (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x := ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.1

theorem log_height_le_add_log_three (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x y : 𝓞 F) (hy : y ≠ 0) :
    lie_hom_of_commutator x ≤ lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y := ((exists_bihomogeneous_coordinates F).2 x y).2.2.2.2.1 hy

theorem norm_factor_sum_over_places (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x : 𝓞 F) (hx : x ≠ 0) :
    derivation_finset_prod (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.2.2.2.2.1 hx

theorem log_bound_iff (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    lie_hom_of_commutator x ≤ L ↔ ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L := ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem lie_hom_map_zero (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h := ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 0
  simpa [derivation_finset_prod] using h

theorem translated_modular_norm_one (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h := ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 1
  simpa [derivation_finset_prod] using h

theorem commutator_height_pow_le (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  induction n with
  | zero => simp [translated_modular_norm_one exists_bihomogeneous_coordinates]
  | succ n ih =>
    rw [pow_succ]
    have := height_prod_le_add exists_bihomogeneous_coordinates (x ^ n) x
    push_cast
    linarith

theorem height_sum_le_6 (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} (s : Finset ι) (x : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, lie_hom_of_commutator (x i) ≤ B) : lie_hom_of_commutator (∑ i ∈ s, x i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lie_hom_map_zero exists_bihomogeneous_coordinates, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := commutator_size_add_le exists_bihomogeneous_coordinates (x a) (∑ i ∈ s, x i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (lie_hom_of_commutator (x a)) (lie_hom_of_commutator (∑ i ∈ s, x i)) ≤ B + s.card := max_le (by linarith) h3
    push_cast
    linarith

theorem height_clear_denominator_le (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (eventually_uniform_galois_estimate : number_ring_ideal_condition) (n y : 𝓞 F) (x : F) (B : ℝ) (hB : 0 ≤ B)
    (hx : ht x ≤ B) (hy : (y : F) = n * x) : lie_hom_of_commutator y ≤ lie_hom_of_commutator n + finrank ℚ F * B := by
  have hL : 0 ≤ lie_hom_of_commutator n + finrank ℚ F * B := add_nonneg (integer_invariant_nonneg exists_bihomogeneous_coordinates n) (by positivity)
  refine (log_bound_iff exists_bihomogeneous_coordinates y _ hL).2 fun v => ?_
  have hn := (log_bound_iff exists_bihomogeneous_coordinates n (lie_hom_of_commutator n) (integer_invariant_nonneg exists_bihomogeneous_coordinates n)).1 le_rfl v
  have hxv : v x ≤ Real.exp (finrank ℚ F * B) := by
    by_cases hx0 : x = 0
    · simp [hx0, Real.exp_nonneg]
    · have hpos : 0 < v x := InfinitePlace.pos_iff.2 hx0
      have habs := (eventually_uniform_galois_estimate F).2 x hx0 v
      have exh_100 : Real.log (v x) ≤ finrank ℚ F * B :=
        (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      exact (Real.log_le_iff_le_exp hpos).1 exh_100
  rw [hy, map_mul, Real.exp_add]
  exact mul_le_mul hn hxv (apply_nonneg v x) (Real.exp_nonneg _)

theorem finite_place_apply_integer_le_one_3 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem log_finite_place_nonpos (w : FinitePlace F) (x : 𝓞 F) : Real.log (w (x : F)) ≤ 0 :=
  Real.log_nonpos (apply_nonneg w _) (finite_place_apply_integer_le_one_3 w x)

theorem exists_local_integral_chart {ι : Type} [Fintype ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S → ∀ i, w (x i) = 1 := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (FinitePlace.hasFiniteMulSupport (hx i)).toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 h⟩)

theorem finsum_eq_sum_of_vanish_outside {S : Finset (FinitePlace F)} (g : FinitePlace F → ℝ) (hg : ∀ w, w ∉ S → g w = 0) :
    ∑ᶠ w, g w = ∑ w ∈ S, g w :=
  finsum_eq_sum_of_support_subset g fun w hw => by
    by_contra h
    exact hw (hg w h)


theorem finite_place_sum_bound_1 {ζ φ : Type} [Fintype φ] (S : Finset (FinitePlace F)) (n : φ → 𝓞 F) (z : φ → ζ → F)
    (b : FinitePlace F → φ) (K : ℝ) (hb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hK : ∀ f, -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) ≤ K * number_field_log_bound F)
    (hS : ∀ w, w ∉ S → ∀ f, w (n f : F) = 1) :
    -(Fintype.card φ * (K * number_field_log_bound F)) ≤ ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
  classical
  have hf : ∀ f, ∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) =
      ∑ w ∈ S, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 := fun f => by
    calc _ = ∑ᶠ w : FinitePlace F, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 :=
          finsum_congr fun w => finsum_eq_if
      _ = _ := finsum_eq_sum_of_vanish_outside _ fun w hw => by simp [hS w hw f]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w : FinitePlace F,
      ∑ f, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤ Real.log (w (n (b w) : F)) := by
    intro w
    calc _ ≤ ∑ f, if f = b w then Real.log (w (n f : F)) else 0 := Finset.sum_le_sum fun f _ => by
          by_cases hfb : f = b w
          · subst hfb
            simp [hb w]
          · simp only [hfb, ↓reduceIte]
            split_ifs
            · exact log_finite_place_nonpos w _
            · exact le_rfl
      _ = _ := by simp
  have h1 : ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤
      ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => exists_ad_nilpotent_eigenvector_of_row_pairings w
  have h2 : ∑ _f : φ, -(K * number_field_log_bound F) ≤
      ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) :=
    Finset.sum_le_sum fun f _ => by
      rw [← hf f]
      linarith [hK f]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem log_valuation_power_quotient (w : FinitePlace F) (n N β : F) (A : ℕ) (hn : n ≠ 0) (hN : N ≠ 0) (hβ : β ≠ 0) :
    Real.log (w (n ^ A * (N * β⁻¹))) = A * Real.log (w n) + Real.log (w N) - Real.log (w β) := by
  have h1 : 0 < w n := FinitePlace.pos_iff.2 hn
  have h2 : 0 < w N := FinitePlace.pos_iff.2 hN
  have h3 : 0 < w β := FinitePlace.pos_iff.2 hβ
  simp only [map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (pow_pos h1 A).ne' (mul_pos h2 (inv_pos.2 h3)).ne', Real.log_mul h2.ne' (inv_pos.2 h3).ne',
    Real.log_pow, Real.log_inv]
  ring

omit [NumberField F] in
theorem log_place_mul (v : InfinitePlace F) (N Θ : F) (hN : N ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (v (N * Θ)) = Real.log (v N) + Real.log (v Θ) := by
  rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hN).ne' (InfinitePlace.pos_iff.2 hΘ).ne']


end ideal_factorization_condition_3

open ideal_factorization_condition_3 in
theorem ideal_factorization_parts : ideal_factorization_condition_3 := by
  intro exists_bihomogeneous_coordinates common eventually_uniform_galois_estimate product absNorm coprime quotient reduce infinite ζ φ _ _ d A C
  classical
  obtain ⟨K₁, hK₁⟩ := coprime d ζ
  obtain ⟨C₀, hC₀, h_loc_12429⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C ≤ C₀ := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨K₁', h_le_4399, h_loc_21391⟩ : ∃ K : ℝ, 0 ≤ K ∧ K₁ ≤ K := ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨analytic_family_at, h_le_2447⟩ := infinite ζ φ d A (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1)
  obtain ⟨h_arg_11687, h_le_4909⟩ := quotient d φ
  obtain ⟨zilber_pink_height_conjecture, h_loc_5254⟩ := reduce d φ
  obtain ⟨h_arg_8686, h_le_7052, h_arg_891⟩ : ∃ K : ℝ, 0 ≤ K ∧ h_arg_11687 ≤ K := ⟨max h_arg_11687 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨h_arg_11134, h_le_8830, h_arg_10615⟩ : ∃ K : ℝ, 0 ≤ K ∧ zilber_pink_height_conjecture ≤ K := ⟨max zilber_pink_height_conjecture 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c, h_arg_12545⟩ : ∃ c : ℝ, c = Fintype.card φ := ⟨_, rfl⟩
  have hc : 0 ≤ c := h_arg_12545 ▸ Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h_le_4395 : (0 : ℝ) ≤ analytic_family_at := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨h_le_4317, h_arg_4100⟩ : ∃ B : ℝ, B = 2 * d * c * C₀ := ⟨_, rfl⟩
  have h_le_1006 : 0 ≤ h_le_4317 := by rw [h_arg_4100]; positivity
  obtain ⟨X₀, h_arg_14118⟩ : ∃ X : ℝ, X = analytic_family_at + A * analytic_family_at + h_le_4317 + c := ⟨_, rfl⟩
  have h_le_5730 : 0 ≤ X₀ := by rw [h_arg_14118]; positivity
  have hAK : 0 ≤ (A : ℝ) * K₁' * (C₀ + 1) := by positivity
  have h_le_5659 : 0 ≤ (d : ℝ) * h_arg_8686 * (X₀ + 1) := by positivity
  obtain ⟨Y, h_loc_21456⟩ : ∃ Y : ℝ, Y = X₀ + 1 + A * K₁' * (C₀ + 1) + h_le_4317 + h_arg_8686 + d * h_arg_8686 * (X₀ + 1) := ⟨_, rfl⟩
  have hY : X₀ + 1 ≤ Y := by linarith
  have h_mem_1528 : 0 ≤ Y := by linarith
  have h_le_6661 : 0 ≤ h_arg_8686 * (X₀ + 1) := by positivity
  have h_le_8147 : 0 ≤ h_arg_11134 * Y := by positivity
  have h_le_2986 : 0 ≤ (A : ℝ) * c * K₁' := by positivity
  obtain ⟨rational_matrix_point_condition, h_arg_1293⟩ : ∃ N : ℝ, N = analytic_family_at + h_arg_8686 * (X₀ + 1) + h_arg_11134 * Y + h_arg_8686 + A * c * K₁' := ⟨_, rfl⟩
  refine ⟨⌈rational_matrix_point_condition⌉₊, ?_⟩
  have h_le_1286 : rational_matrix_point_condition ≤ (⌈rational_matrix_point_condition⌉₊ : ℝ) := Nat.le_ceil _
  intro F _ _ hd J z β a b blo_104 hz hβ hb ha
  have h_le_8600 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have h_loc_16021 : 0 ≤ J := by linarith
  have hd' : (finrank ℚ F : ℝ) = d := by exact_mod_cast hd
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    rw [← hd']
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have h_le_3681 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right h_loc_12429 h_loc_16021
  have h_le_8088 : 0 ≤ C₀ * J := by positivity
  have hzC₀ : ∀ f i, ht (z f i) ≤ C₀ * J := fun f i => (hz f i).trans h_le_3681
  have hH : number_field_log_bound F ≤ (C₀ + 1) * J := by linarith
  choose n₀ hn₀ using fun f => hK₁ F hd (z f) ((C₀ + 1) * J) hH fun i => by linarith [hzC₀ f i]
  choose w₀ hw₀ using fun f i => (hn₀ f).2.1 i
  have h_le_1785 : ∀ f, lie_hom_of_commutator (n₀ f) ≤ K₁' * ((C₀ + 1) * J) := fun f =>
    (hn₀ f).2.2.1.trans (mul_le_mul_of_nonneg_right h_loc_21391 (by positivity))
  obtain ⟨T, h_arg_14208⟩ : ∃ T : ℝ, T = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) := ⟨_, rfl⟩
  have h_loc_9808 : 0 ≤ (d : ℝ) * (C₀ * J) := by positivity
  have hKC : 0 ≤ K₁' * ((C₀ + 1) * J) := by positivity
  have adj_101 : 0 ≤ T := by linarith
  have h_le_3201 : ∀ f, lie_hom_of_commutator (n₀ f) ≤ T := fun f => by linarith [h_le_1785 f]
  have h_mem_997 : ∀ f i, lie_hom_of_commutator (w₀ f i) ≤ T := fun f i => by
    have h := height_clear_denominator_le exists_bihomogeneous_coordinates eventually_uniform_galois_estimate (n₀ f) (w₀ f i) (z f i) (C₀ * J) h_le_8088 (hzC₀ f i) (hw₀ f i)
    rw [hd'] at h
    linarith [h_le_1785 f]
  have h_le_3758 : C₀ * J ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  have h_loc_12130 : T ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  obtain ⟨n₁, w₁, y, ν, ν', hn₁, hy, hTν, h_lt_461, h_arg_14643, hΘ, hinf⟩ := h_le_2447 F hd J T z β a blo_104
    (fun f i => (hzC₀ f i).trans h_le_3758) (fun f => ⟨(hβ f).1, ((hβ f).2.trans h_le_3681).trans h_le_3758⟩) ha adj_101 h_loc_12130
  obtain ⟨h_arg_9175, map_polynomial_family_comp, h_arg_6263, -, h_ne_zero_1195⟩ := common F φ fun f => (β f)⁻¹
  have h_le_5593 : ∑ f, ht (β f)⁻¹ ≤ c * (C₀ * J) := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((eventually_uniform_galois_estimate F).1 (β f)).trans_le ((hβ f).2.trans h_le_3681)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_arg_12545] at h
    exact h
  have h_le_7060 : ∀ f, lie_hom_of_commutator (map_polynomial_family_comp f) ≤ h_le_4317 * J := fun f => by
    have h := (h_ne_zero_1195 f).2
    rw [hd'] at h
    have h2 : 2 * (d : ℝ) * ∑ f, ht (β f)⁻¹ ≤ 2 * d * (c * (C₀ * J)) :=
      mul_le_mul_of_nonneg_left h_le_5593 (by positivity)
    have h3 : h_le_4317 * J = 2 * d * (c * (C₀ * J)) := by rw [h_arg_4100]; ring
    linarith
  have h_loc_6315 : (h_arg_9175 : F) ≠ 0 := Nat.cast_ne_zero.2 h_arg_6263.ne'
  obtain ⟨Θ, h_arg_925⟩ : ∃ Θ : F, Θ = ∑ f, (y f : F) * n₁ f ^ A / β f := ⟨_, rfl⟩
  rw [← h_arg_925] at hΘ hinf
  obtain ⟨L₀, h_arg_9095⟩ : ∃ L₀ : 𝓞 F, L₀ = ∑ f, y f * n₁ f ^ A * map_polynomial_family_comp f := ⟨_, rfl⟩
  obtain ⟨L, h_loc_21268⟩ : ∃ L : φ → 𝓞 F, L = fun f => n₀ f ^ A * map_polynomial_family_comp f := ⟨_, rfl⟩
  have h_loc_25160 : (L₀ : F) = h_arg_9175 * Θ := by
    rw [h_arg_9095, h_arg_925, Finset.mul_sum]
    simp only [map_sum, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [(h_ne_zero_1195 f).1]
    ring
  have h_le_8086 : ∀ f, (L f : F) = (n₀ f : F) ^ A * (h_arg_9175 * (β f)⁻¹) := fun f => by
    rw [h_loc_21268]
    simp only [map_mul, map_pow, (h_ne_zero_1195 f).1]
  have h_lt_952 : L₀ ≠ 0 := by
    intro h
    apply mul_ne_zero h_loc_6315 hΘ
    rw [← h_loc_25160, h]
    simp
  have h_loc_20668 : ∀ f, (n₀ f : F) ≠ 0 := fun f h => (hn₀ f).1 (by exact_mod_cast h)
  have hL : ∀ f, L f ≠ 0 := fun f h => by
    have h' := h_le_8086 f
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h, h0] at h'
    exact mul_ne_zero (pow_ne_zero _ (h_loc_20668 f)) (mul_ne_zero h_loc_6315 (inv_ne_zero (hβ f).1)) h'.symm
  have h_le_399 : lie_hom_of_commutator L₀ ≤ X₀ * J := by
    have hB : 0 ≤ (analytic_family_at + A * analytic_family_at + h_le_4317) * J := by positivity
    have h := height_sum_le_6 exists_bihomogeneous_coordinates Finset.univ (fun f => y f * n₁ f ^ A * map_polynomial_family_comp f) _ hB fun f _ => by
      have h1 := height_prod_le_add exists_bihomogeneous_coordinates (y f * n₁ f ^ A) (map_polynomial_family_comp f)
      have h2 := height_prod_le_add exists_bihomogeneous_coordinates (y f) (n₁ f ^ A)
      have h3 := commutator_height_pow_le exists_bihomogeneous_coordinates (n₁ f) A
      have h4 : (A : ℝ) * lie_hom_of_commutator (n₁ f) ≤ A * (analytic_family_at * J) := mul_le_mul_of_nonneg_left (((hn₁ f).2.1).trans h_lt_461) hA
      have h5 := (hy f).trans h_arg_14643
      have abv_100 := h_le_7060 f
      have h7 : (analytic_family_at + A * analytic_family_at + h_le_4317) * J = analytic_family_at * J + A * (analytic_family_at * J) + h_le_4317 * J := by ring
      linarith
    rw [Finset.card_univ, ← h_arg_12545] at h
    have h_loc_9582 : X₀ * J = (analytic_family_at + A * analytic_family_at + h_le_4317) * J + c * J := by rw [h_arg_14118]; ring
    have h_loc_102 : c ≤ c * J := le_mul_of_one_le_right hc (h_le_8600.trans blo_104)
    rw [h_arg_9095]
    linarith
  have h_loc_12512 : ∀ f, lie_hom_of_commutator (L f) ≤ A * (K₁' * ((C₀ + 1) * J)) + h_le_4317 * J := fun f => by
    have h1 := height_prod_le_add exists_bihomogeneous_coordinates (n₀ f ^ A) (map_polynomial_family_comp f)
    have h2 := commutator_height_pow_le exists_bihomogeneous_coordinates (n₀ f) A
    have h3 : (A : ℝ) * lie_hom_of_commutator (n₀ f) ≤ A * (K₁' * ((C₀ + 1) * J)) := mul_le_mul_of_nonneg_left (h_le_1785 f) hA
    have h4 := h_le_7060 f
    rw [h_loc_21268]
    linarith
  have h_le_7503 : 0 ≤ X₀ * J := by positivity
  have h_loc_2650 : number_field_log_bound F ≤ (X₀ + 1) * J := by linarith
  obtain ⟨U, M, x, hU, hM, h_loc_2730, adm_100, hxI, h_le_69, hnorm⟩ :=
    h_le_4909 F hd L₀ L ((X₀ + 1) * J) h_lt_952 h_loc_2650 (by linarith)
  have h_loc_4872 : lie_hom_of_commutator U ≤ h_arg_8686 * ((X₀ + 1) * J) := h_loc_2730.trans (mul_le_mul_of_nonneg_right h_arg_891 (by positivity))
  have h_le_4071 : lie_hom_of_commutator M ≤ h_arg_8686 * number_field_log_bound F := adm_100.trans (mul_le_mul_of_nonneg_right h_arg_891 (by linarith))
  have h_loc_828 : (d * h_arg_8686 * (X₀ + 1) + h_arg_8686 + X₀ + 1 + A * K₁' * (C₀ + 1) + h_le_4317) * J = Y * J := by rw [h_loc_21456]; ring
  have hp1 : 0 ≤ d * h_arg_8686 * ((X₀ + 1) * J) := by positivity
  have hp2 : 0 ≤ h_arg_8686 * J := by positivity
  have hp3 : 0 ≤ A * K₁' * ((C₀ + 1) * J) := by positivity
  have h_le_3848 : 0 ≤ h_le_4317 * J := by positivity
  have hxB : lie_hom_of_commutator x ≤ Y * J := by
    have h1 := log_height_le_add_log_three exists_bihomogeneous_coordinates x U hU
    rw [mul_comm x U, ← h_le_69, hd'] at h1
    have h2 := height_prod_le_add exists_bihomogeneous_coordinates M L₀
    have h3 : ((d : ℝ) - 1) * lie_hom_of_commutator U ≤ d * (h_arg_8686 * ((X₀ + 1) * J)) := by
      have h5 := integer_invariant_nonneg exists_bihomogeneous_coordinates U
      have abv_100 : ((d : ℝ) - 1) * lie_hom_of_commutator U ≤ (d - 1) * (h_arg_8686 * ((X₀ + 1) * J)) :=
        mul_le_mul_of_nonneg_left h_loc_4872 (by linarith)
      have h7 : 0 ≤ h_arg_8686 * ((X₀ + 1) * J) := by positivity
      linarith
    have h4 : h_arg_8686 * number_field_log_bound F ≤ h_arg_8686 * J := mul_le_mul_of_nonneg_left blo_104 h_le_7052
    linarith
  obtain ⟨g, μ, hxg, hg, hμ⟩ := h_loc_5254 F hd L₀ L x (Y * J) h_lt_952 (by linarith) (by linarith)
    (fun f => (h_loc_12512 f).trans (by linarith)) hxB hxI
  have local_valuation_transfer_of_variable_family : (M : F) * Θ = U * (∑ f, (g f : F) * n₀ f ^ A / β f + μ * Θ) := by
    have h := congrArg (fun t : 𝓞 F => (t : F)) h_le_69
    simp only [hxg, map_add, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap] at h
    rw [h_loc_25160] at h
    simp only [h_le_8086] at h
    have hs : ∑ f, (g f : F) * ((n₀ f : F) ^ A * (h_arg_9175 * (β f)⁻¹)) = h_arg_9175 * ∑ f, (g f : F) * n₀ f ^ A / β f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    apply mul_left_cancel₀ h_loc_6315
    linear_combination h
  obtain ⟨S₁, hS₁⟩ := exists_local_integral_chart (fun f => (n₀ f : F)) h_loc_20668
  obtain ⟨S₂, hS₂⟩ := exists_local_integral_chart β fun f => (hβ f).1
  obtain ⟨S₃, h_loc_18089⟩ := exists_local_integral_chart (fun _ : Unit => (h_arg_9175 : F)) fun _ => h_loc_6315
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S →
      (∀ f, w (n₀ f : F) = 1) ∧ (∀ f, w (β f) = 1) ∧ w (h_arg_9175 : F) = 1 := by
    refine ⟨S₁ ∪ S₂ ∪ S₃, fun w hw => ?_⟩
    simp only [Finset.mem_union, not_or] at hw
    exact ⟨hS₁ w hw.1.1, hS₂ w hw.1.2, h_loc_18089 w hw.2 ()⟩
  have local_measure_eq : ∑ᶠ w : FinitePlace F, Real.log (w (L (b w) : F)) = A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) +
      ∑ w ∈ S, Real.log (w (h_arg_9175 : F)) - ∑ w ∈ S, Real.log (w (β (b w))) := by
    rw [finsum_eq_sum_of_vanish_outside (S := S) _ fun w hw => by
      rw [h_le_8086, log_valuation_power_quotient w _ _ _ A (h_loc_20668 _) h_loc_6315 (hβ _).1, (hS w hw).1, (hS w hw).2.1, (hS w hw).2.2]
      simp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [h_le_8086, log_valuation_power_quotient w _ _ _ A (h_loc_20668 _) h_loc_6315 (hβ _).1]
  have height_bound_prod := product F (h_arg_9175 : F) h_loc_6315
  rw [finsum_eq_sum_of_vanish_outside (S := S) _ fun w hw => by rw [(hS w hw).2.2, Real.log_one]] at height_bound_prod
  have habs := absNorm F φ (Ideal.span (insert L₀ (Set.range L))) L
    (fun f => ⟨Ideal.subset_span (Set.mem_insert_of_mem _ ⟨f, rfl⟩), hL f⟩) b
  have hFn := finite_place_sum_bound_1 S n₀ z b K₁ hb (fun f => (hn₀ f).2.2.2) fun w hw => (hS w hw).1
  rw [← h_arg_12545] at hFn
  have hP : derivation_finset_prod (Algebra.norm ℤ L₀) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v (h_arg_9175 : F)) + ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    rw [norm_factor_sum_over_places exists_bihomogeneous_coordinates L₀ h_lt_952, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [h_loc_25160, log_place_mul v _ _ h_loc_6315 hΘ]; ring
  have hQR : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_loc_11950 : place_selection_height β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    rw [place_selection_height, finsum_eq_sum_of_vanish_outside (S := S) _ fun w hw => by rw [(hS w hw).2.1, Real.log_one]]
  have h_le_6620 : 0 ≤ number_field_log_bound F := by linarith
  have hAF : -(A * (c * (K₁' * number_field_log_bound F))) ≤ A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) := by
    have h1 : c * (K₁ * number_field_log_bound F) ≤ c * (K₁' * number_field_log_bound F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_21391 h_le_6620) hc
    have h2 := mul_le_mul_of_nonneg_left
      (show -(c * (K₁' * number_field_log_bound F)) ≤ ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) by linarith) hA
    linarith
  have h_le_8545 : h_arg_11687 * number_field_log_bound F ≤ h_arg_8686 * number_field_log_bound F := mul_le_mul_of_nonneg_right h_arg_891 h_le_6620
  have h_loc_16179 : ((analytic_family_at : ℝ) + h_arg_8686 + A * c * K₁') * number_field_log_bound F ≤ ⌈rational_matrix_point_condition⌉₊ * number_field_log_bound F :=
    mul_le_mul_of_nonneg_right (by linarith) h_le_6620
  have h_loc_8441 : ∀ t : ℝ, t ≤ rational_matrix_point_condition → t * J ≤ ⌈rational_matrix_point_condition⌉₊ * J := fun t ht => mul_le_mul_of_nonneg_right (ht.trans h_le_1286) h_loc_16021
  have h_le_1817 : 0 ≤ Y * J := by positivity
  have h_loc_11898 : ∀ f, lie_hom_of_commutator (g f) ≤ ⌈rational_matrix_point_condition⌉₊ * J := fun f => by
    have h2 : zilber_pink_height_conjecture * (Y * J) ≤ h_arg_11134 * (Y * J) := mul_le_mul_of_nonneg_right h_arg_10615 h_le_1817
    have h3 := h_loc_8441 (h_arg_11134 * Y) (by linarith)
    linarith [hg f]
  have h_le_7918 : lie_hom_of_commutator μ ≤ ⌈rational_matrix_point_condition⌉₊ * J := by
    have h2 : zilber_pink_height_conjecture * (Y * J) ≤ h_arg_11134 * (Y * J) := mul_le_mul_of_nonneg_right h_arg_10615 h_le_1817
    have h3 := h_loc_8441 (h_arg_11134 * Y) (by linarith)
    linarith
  have h_le_6095 : lie_hom_of_commutator U ≤ ⌈rational_matrix_point_condition⌉₊ * J := by
    have h3 := h_loc_8441 (h_arg_8686 * (X₀ + 1)) (by linarith)
    linarith
  have hMN : lie_hom_of_commutator M ≤ ⌈rational_matrix_point_condition⌉₊ * number_field_log_bound F := h_le_4071.trans (mul_le_mul_of_nonneg_right (by linarith) h_le_6620)
  refine ⟨fun f s => cond s (n₁ f) (n₀ f), fun f s i => cond s (w₁ f i) (w₀ f i), y, g, U, M, μ, ν, ν', ?_,
    fun f => ⟨hy f, h_loc_11898 f⟩, h_lt_461.trans (h_loc_8441 analytic_family_at (by linarith)), h_arg_14643.trans (h_loc_8441 analytic_family_at (by linarith)), hU, h_le_6095, hM, hMN,
    h_le_7918, ?_, ?_, ?_⟩
  · intro f s
    cases s
    · exact ⟨(hn₀ f).1, (h_le_3201 f).trans hTν, fun i => ⟨hw₀ f i, (h_mem_997 f i).trans hTν⟩⟩
    · exact hn₁ f
  · simp only [Bool.cond_true]
    rw [← h_arg_925]
    exact hΘ
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← h_arg_925]
    exact local_valuation_transfer_of_variable_family
  · linarith

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
