import P.SharpMordellAllNestedBoundIffGrowth_M84640

noncomputable section
namespace w_arith.CoprimeSumHypotheses
open NumberField IsDedekindDomain Height Module WithZero IntermediateField w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field ValueGroupArithmetic
open w_arith.LevelSeven_1.Field.number_field_finiteness_condition_holds

section
variable {M : Type} [Field M] [NumberField M] {x y : M}

theorem log_height_add_le (x y : M) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + finrank ℚ M := by
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem log_height_nat_cast_le_1 (n : ℕ) : logHeight₁ (n : M) ≤ n * finrank ℚ M := by
  induction n with
  | zero => simp
  | succ n ih => have := log_height_add_le (n : M) 1; rw [logHeight₁_one] at this; push_cast; linarith

theorem log_height_nat_le (n : ℕ) [n.AtLeastTwo] : logHeight₁ (ofNat(n) : M) ≤ ofNat(n) * finrank ℚ M := log_height_nat_cast_le_1 n

theorem quadratic_root_height_le {a b : M} (e : x ^ 2 = a * x + -b) : logHeight₁ x ≤ logHeight₁ a + logHeight₁ b + finrank ℚ M := by
  have := log_height_add_le (a * x) (-b)
  rw [← e, logHeight₁_pow, logHeight₁_neg] at this
  push_cast at this
  linarith [logHeight₁_mul_le a x]

theorem log_height_le_sum_coordinate_heights_1 (t : Fin 4 → M) : logHeight t ≤ ∑ j, logHeight₁ (t j) := by
  have k : ∀ j, logHeight (![t j, 1] ∘ fun i => if i = j then 0 else 1) ≤ logHeight₁ (t j) := fun j =>
    (logHeight_comp_le _ _).trans_eq (logHeight₁_eq_logHeight _).symm
  refine (congrArg logHeight (funext fun i => ?_)).trans_le (((logHeight_mul_le _ _).trans (add_le_add
    ((logHeight_mul_le _ _).trans (add_le_add ((logHeight_mul_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)))
    (k 3))).trans_eq (Fin.sum_univ_four fun j => logHeight₁ (t j)).symm)
  fin_cases i <;> simp

theorem binary_cubic_coordinate_height_le (x y : M) (j : Fin 4) :
    logHeight₁ (binary_cubic_coordinates x y j) ≤ 4 * (logHeight₁ x + logHeight₁ y) + 4 * finrank ℚ M := by
  have a0 := log_height_nat_le (M := M) 2
  have a1 := log_height_add_le x 1
  have a2 := logHeight₁_mul_le (2 * x ^ 4) (y ^ 2)
  have a3 := logHeight₁_mul_le 2 (x ^ 4)
  have le_one_sub_inv_mul := logHeight₁_mul_le 2 (y ^ 2)
  have iterate_two_pow_le_ack := logHeight₁_mul_le (y ^ 4) ((x + 1) ^ 4)
  have := zero_le_logHeight₁ x
  have := zero_le_logHeight₁ y
  have := zero_le_logHeight₁ (2 : M)
  simp only [logHeight₁_pow, logHeight₁_one, Nat.cast_ofNat] at a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack
  fin_cases j <;> simp [binary_cubic_coordinates, logHeight₁_pow, logHeight₁_neg] <;> linarith

theorem paired_log_height_bound (hx : x ≠ 0) (hy : y ≠ 0) (g : map_111 x y) : logHeight₁ y ≤ 3 * logHeight₁ x + 8 * finrank ℚ M ∧
    logHeight₁ x + logHeight₁ y ≤ 2 * logHeight₁ (2 * x / (x + 1) ^ 2) + 10 * finrank ℚ M := by
  unfold map_111 at g
  have x1 : x + 1 ≠ 0 := fun z => by simp [z, hx, hy] at g
  have a0 := log_height_nat_le (M := M) 2
  have a1 := quadratic_root_height_le (x := y) (a := 2 * x / (x + 1) ^ 2 + -2) (b := 1) (by field_simp; linear_combination g)
  have a2 := quadratic_root_height_le (x := x) (a := 2 * (2 * x / (x + 1) ^ 2)⁻¹ + -2) (b := 1) (by field_simp; ring)
  have a3 := log_height_add_le (2 * x / (x + 1) ^ 2) (-2)
  have le_one_sub_inv_mul := log_height_add_le (2 * (2 * x / (x + 1) ^ 2)⁻¹) (-2)
  have iterate_two_pow_le_ack := logHeight₁_mul_le 2 (2 * x / (x + 1) ^ 2)⁻¹
  have iterate_ack_le_higher_ack := logHeight₁_mul_le (2 * x) ((x + 1) ^ 2)⁻¹
  have a7 := log_height_add_le x 1
  simp only [logHeight₁_pow, logHeight₁_one, logHeight₁_neg, logHeight₁_inv, Nat.cast_ofNat] at a1 a2 a3 le_one_sub_inv_mul iterate_ack_le_higher_ack a7
  rw [logHeight₁_inv] at iterate_two_pow_le_ack
  rw [← div_eq_mul_inv] at iterate_ack_le_higher_ack
  constructor <;> linarith [logHeight₁_mul_le 2 x]

theorem log_height_pair_le (hx : x ≠ 0) (hy : y ≠ 0) (g : map_111 x y) (h : Lw (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) :
    logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M := by
  have u : ∀ z : M, z ^ 8 = 1 → logHeight₁ z = 0 := fun z e => by simpa [logHeight₁_pow] using congrArg logHeight₁ e
  have a0 := log_height_nat_le (M := M) 2
  have := zero_le_logHeight₁ (2 : M)
  obtain ⟨a1, a2⟩ := paired_log_height_bound hx hy g
  rcases h with h | h | h
  · generalize 2 * x / (x + 1) ^ 2 = w at h a2
    simp only [Lw, mul_eq_zero] at h
    rcases h with (h | h) | h
    · have := quadratic_root_height_le (x := w) (a := 0) (b := 2) (by linear_combination h)
      rw [logHeight₁_zero] at this; linarith
    · linarith [quadratic_root_height_le (x := w) (a := 4) (b := 8) (by linear_combination h), log_height_nat_le (M := M) 4, log_height_nat_le (M := M) 8]
    · have := quadratic_root_height_le (x := w) (a := 1) (b := 2⁻¹) (by linear_combination h / 2)
      rw [logHeight₁_one, logHeight₁_inv] at this; linarith
  · linarith [u x h]
  · linarith [u y h, (paired_log_height_bound hy hx (product_degree_filtration_symm x y g)).1]
end

variable {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
include hS

theorem count_exceptional_places_le {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hG : map_111 x y) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0)
    (h_loc_9582 : integral_outside_places_2 S (binary_cubic_coordinates x y)) : (count_1 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
      v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + count_1 (· ∈ S) + 18 * finrank ℚ F := by
  have hI : logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + 32 * finrank ℚ F := by
    have a1 := logHeight₁_mul_le ((4 * x + 3) ^ 2 + 7) 8⁻¹
    have a2 := log_height_add_le ((4 * x + 3) ^ 2) 7
    rw [logHeight₁_inv, show ((4 * x + 3) ^ 2 + 7) * 8⁻¹ = 2 * x ^ 2 + 3 * x + 2 by ring] at a1
    rw [logHeight₁_pow, Nat.cast_ofNat] at a2
    linarith [log_height_add_le (4 * x) 3, logHeight₁_mul_le 4 x, log_height_nat_le (M := F) 3, log_height_nat_le (M := F) 4, log_height_nat_le (M := F) 7,
      log_height_nat_le (M := F) 8]
  have f2 := finite_valuation_support_2 (2 : F) two_ne_zero
  have c1 := place_count_union_le (· ∈ S) _ hS f2
  have c2 := (place_count_mul_le_height (2 : F) 1 (fun v => v.valuation F 2 ≠ 1) two_ne_zero fun v h => by
    obtain ⟨k, hk⟩ := exists_valuation_eq_exp v (two_ne_zero (α := F))
    have : v.valuation F 2 < 1 := lt_of_le_of_ne (v.valuation_le_one (K := F) 2) h
    rw [hk, ← exp_zero, exp_lt_exp] at this
    rw [hk, exp_le_exp]; omega).trans (log_height_nat_le 2)
  have h_finite_2 : {v | v ∈ S ∨ v.valuation F 2 ≠ 1}.Finite := hS.union f2
  rw [Nat.cast_one, one_mul] at c2
  obtain ⟨A, hA, c1⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop, (∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1)) ∧
      count_1 A ≤ _ := ⟨_, fun v => Iff.rfl, c1⟩
  replace h_finite_2 : {v | A v}.Finite := h_finite_2.subset fun v wed_100 => (hA v).1 wed_100
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v wed_100 => by
    rw [hA, not_or, not_not] at wed_100; exact wed_100
  obtain ⟨Z, int_109⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨local_subgroup_bound, h_loc_3456⟩ : ∃ local_subgroup_bound : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, local_subgroup_bound v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have h_le_452 : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v wed_100
    obtain ⟨h_lt_65, hlt⟩ := (int_109 v).1 wed_100
    obtain ⟨h_mem_1658, h2⟩ := hoff v h_lt_65
    obtain ⟨m, hm, hxm, h_ne_88⟩ := (local_quadratic_order_estimate v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at h_ne_88
      exact h_loc_9582 v h_mem_1658 h_ne_88
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v wed_100
    obtain ⟨h_lt_65, hlt⟩ := (hPl v).1 wed_100
    obtain ⟨h_mem_1658, h2⟩ := hoff v h_lt_65
    obtain ⟨m, hm, hxm⟩ := (local_quadratic_order_estimate v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have h_loc_1919 : ∀ v, local_subgroup_bound v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v wed_100
    obtain ⟨h_lt_65, hlt⟩ := (h_loc_3456 v).1 wed_100
    obtain ⟨h_mem_1658, h2⟩ := hoff v h_lt_65
    obtain ⟨m, hm, hgm⟩ := (local_quadratic_order_estimate v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have h_loc_5869 := place_count_mul_le_height x 4 Z hx h_le_452
  have h_loc_21733 := place_count_mul_le_height x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have combine_polynomial_atlases := place_count_mul_le_height _ 2 local_subgroup_bound hg h_loc_1919
  rw [logHeight₁_inv] at h_loc_21733
  have hxf := finite_valuation_support_2 x hx
  have h_loc_4560 : {v | Z v}.Finite := hxf.subset fun v wed_100 => ne_of_lt ((int_109 v).1 wed_100).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v wed_100 => ne_of_gt ((hPl v).1 wed_100).2
  have hGf : {v | local_subgroup_bound v}.Finite :=
    (finite_valuation_support_2 _ hg).subset fun v wed_100 => ne_of_lt ((h_loc_3456 v).1 wed_100).2
  have h_finite_106 : {v | Pl v ∨ local_subgroup_bound v}.Finite := (hPf.union hGf).subset fun v wed_100 => wed_100
  have h_finite_112 : {v | Z v ∨ (Pl v ∨ local_subgroup_bound v)}.Finite := (h_loc_4560.union h_finite_106).subset fun v wed_100 => wed_100
  have h_finite_111 : {v | A v ∨ (Z v ∨ (Pl v ∨ local_subgroup_bound v))}.Finite := (h_finite_2.union h_finite_112).subset fun v wed_100 => wed_100
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ local_subgroup_bound v)) := by
    intro v wed_100
    by_cases h_lt_65 : A v
    · exact Or.inl h_lt_65
    right
    rcases wed_100 with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨h_lt_65, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((int_109 v).2 ⟨h_lt_65, hx1⟩)
      · refine Or.inr (Or.inr ((h_loc_3456 v).2 ⟨h_lt_65, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := prime_count_mono _ _ h_finite_111 hcov
  have h2 := place_count_union_le A _ h_finite_2 h_finite_112
  have h3 := place_count_union_le Z _ h_loc_4560 h_finite_106
  have h4 := place_count_union_le Pl local_subgroup_bound hPf hGf
  push_cast at h_loc_5869 h_loc_21733 combine_polynomial_atlases
  linarith

theorem valuation_condition_outside_places {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : polynomial_bound_spec_2 A) {s : Fin 4 → F} (i : Fin 4) (s0 : ∀ j, s j ≠ 0)
    (hY : field_tower_principle_1 fun j => algebraMap F (AlgebraicClosure F) (s j))
    (h_loc_9582 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    logHeight s ≤ 512 * count_1 (· ∈ S) +
      (finrank ℚ F * (84 ^ 2 * A 3 3 (finrank ℚ F) 8 + 84 ^ 3) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_loc_19327 : 0 ≤ Real.log |(discr F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have c0 : 0 ≤ count_1 (· ∈ S) := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have p1 : 0 ≤ finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|)) := by positivity
  have p2 := mul_nonneg d0.le h_loc_19327
  push_cast
  obtain ⟨σ, X, Y, l, hX, h_mem_1528, hl, hG, hs⟩ := exists_scaled_binary_cubic_coordinates _ _ (fun j => (map_ne_zero _).2 (s0 j)) hY
  by_cases e : Lw (2 * X / (X + 1) ^ 2) = 0 ∨ X ^ 8 = 1 ∨ Y ^ 8 = 1
  · have := finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral (R := F) X) (Algebra.IsIntegral.isIntegral Y)
    have := NumberField.of_module_finite F F⟮X, Y⟯
    have m : X ∈ F⟮X, Y⟯ ∧ Y ∈ F⟮X, Y⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    generalize F⟮X, Y⟯ = M at *
    lift X to M using m.1
    lift Y to M using m.2
    have b := log_height_pair_le (x := X) (y := Y) (by simpa using hX) (by simpa using h_mem_1528) (Subtype.ext hG)
      (e.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    have r : ∀ j, logHeight₁ (((s (σ 0))⁻¹ • s ∘ σ) j) ≤ 296 * finrank ℚ F := fun j => by
      have o : ∀ j, ((binary_cubic_coordinates X Y j : M) : AlgebraicClosure F) = binary_cubic_coordinates (X : AlgebraicClosure F) Y j := fun j => by
        fin_cases j <;> rfl
      have u := number_field_extension_principle_2 F M (algebraMap F M) ((s (σ 0))⁻¹ * s (σ j))
      rw [show algebraMap F M ((s (σ 0))⁻¹ * s (σ j)) = (binary_cubic_coordinates X Y 0)⁻¹ * binary_cubic_coordinates X Y j from Subtype.ext (by
        show algebraMap F _ _ = ((binary_cubic_coordinates X Y 0 : M) : AlgebraicClosure F)⁻¹ * (binary_cubic_coordinates X Y j : M)
        rw [map_mul, map_inv₀, hs, hs, o, o, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hl, one_mul])] at u
      have a := logHeight₁_mul_le (binary_cubic_coordinates X Y 0)⁻¹ (binary_cubic_coordinates X Y j)
      rw [logHeight₁_inv] at a
      refine (div_le_iff₀ d0).1 (u.symm.trans_le ((div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).2 ?_))
      linarith [binary_cubic_coordinate_height_le X Y 0, binary_cubic_coordinate_height_le X Y j]
    have t := log_height_le_sum_coordinate_heights_1 ((s (σ 0))⁻¹ • s ∘ σ)
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (s0 _)), logHeight_comp_equiv, Fin.sum_univ_four] at t
    linarith [r 0, r 1, r 2, r 3]
  rw [not_or, not_or] at e
  have hF := fun j => (⟨s (σ j), hs j⟩ : l * binary_cubic_coordinates X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hx, hy⟩ := binary_cubic_descent_of_range _ X Y l hX h_mem_1528 hl hG hF ((binary_cubic_range_dichotomy _ X Y l hX h_mem_1528 hl hG hF).resolve_right e.1)
  obtain ⟨x, rfl⟩ := hx.resolve_right e.2.1
  obtain ⟨y, rfl⟩ := hy.resolve_right e.2.2
  obtain ⟨π, c, x, y, hπ, hc, hx, hy, g, e'⟩ := binary_cubic_coordinates_descent _ s σ x y l (ne_zero_of_map hX) (ne_zero_of_map h_mem_1528) hl
    hG hs i
  have t := log_height_le_sum_coordinate_heights_1 (binary_cubic_coordinates x y)
  rw [← logHeight_smul_eq_logHeight _ hc, show c • binary_cubic_coordinates x y = s ∘ π from funext fun j => (e' j).symm,
    logHeight_comp_equiv, Fin.sum_univ_four] at t
  have b : logHeight₁ x ≤ 8 * (count_1 (· ∈ S) + 18 * finrank ℚ F +
      finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|))) := by
    by_cases q : 2 * x ^ 2 + 3 * x + 2 = 0
    · have a1 := quadratic_root_height_le (x := x) (a := -(3 * 2⁻¹)) (b := 1) (by linear_combination q / 2)
      have a2 := logHeight₁_mul_le (3 : F) 2⁻¹
      rw [logHeight₁_neg, logHeight₁_one] at a1
      rw [logHeight₁_inv] at a2
      linarith [log_height_nat_le (M := F) 2, log_height_nat_le (M := F) 3]
    have h1 := count_exceptional_places_le hS hx hy g q (binary_cubic_local_condition S s π c x y i hπ hc e' h_loc_9582)
    have h2 := mul_le_mul_of_nonneg_right (hA _ rational_cubic_separable 3 _ 8 cubic_coeff_abs_le_three F rfl x
      (by rw [aeval_factored_cubic]; exact mul_ne_zero hx q)) d0.le
    rw [← Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int integral_test_polynomial,
      rational_cubic_degree_eq_three, aeval_factored_cubic, ht, mul_assoc, div_mul_cancel₀ _ d0.ne', add_mul,
      div_mul_cancel₀ _ d0.ne', show ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 by norm_num] at h2
    linarith
  linarith [binary_cubic_coordinate_height_le x y 0, binary_cubic_coordinate_height_le x y 1, binary_cubic_coordinate_height_le x y 2, binary_cubic_coordinate_height_le x y 3, (paired_log_height_bound hx hy g).1]

open w_arith.V.EffectiveForm_1 Corollaries_1 VojtaEffective_1.Closed_1 LevelSeven_1.ExplicitInequalities_1 in
theorem coordinate_ratio_valuation_cases {s : Fin 4 → F} (p : system_label_condition s) (i : Fin 4) (h : ∀ v ∉ S, ∀ k,
      (∀ j, v.valuation F (s j) ≤ v.valuation F (s k)) → v.valuation F (s i / s k) ≠ exp (-8 : ℤ) ∧
        ∀ j, v.valuation F (s j / s k) = 1 ∨ v.valuation F (s j / s k) ≤ exp (-7 : ℤ)) :
    logHeight s ≤ ack 13 28 * count_1 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  have h7 : four_term_height s ≤ count_1 (· ∈ S) := prime_count_mono _ _ hS fun v ⟨j, k, h1, h2, h3⟩ =>
    by_contra fun z => ((h v z k h1).2 j).elim h2.ne h3.not_ge
  have h_loc_9582 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) :=
    fun v wed_100 e => by
      obtain ⟨k, -, prime_bound_of_valuation_reduction⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => v.valuation F (s j)
      refine (h v wed_100 k fun j => (Finset.le_sup (Finset.mem_univ j)).trans_eq prime_bound_of_valuation_reduction).1 ?_
      rwa [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).2 (p.2.1 k)), ← prime_bound_of_valuation_reduction]
  refine (four_term_height_alternative F s p).elim (fun y => (valuation_condition_outside_places hS (polynomial_bound_of_corollary (dedekind_height_estimate etale_solution_reciprocal_1)) i p.2.1 y h_loc_9582).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.2 ((show 512 ≤ 8 ^ 8 by norm_num).trans
      ((ackermann_arithmetic_bounds 6 le_rfl le_rfl).2.2.trans (ack_mono_right 13 (by norm_num)))))
      (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ?_) (add_nonneg zero_le_one (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)))))
    fun b => b.trans (by gcongr)
  generalize finrank ℚ F = d
  have k : ∀ x, x = ack 12 (d + 8) → 84 ≤ x → d ≤ x →
      d * (84 ^ 2 * arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 E.exists_preimage_of_mem_degree_zero 3 3 d 8 + 84 ^ 3) ≤ ack 13 (d + 28) := fun x e hx hd => by
    have c : ∀ e < x, ∀ n ≤ x, Le 5 11 x (arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 E.exists_preimage_of_mem_degree_zero e e d n) := fun e he n hn => by
      obtain ⟨a, b⟩ := relation_weight_gap_bound (show 4 ≤ x by omega) e 0 e (e + 1) n ⟨he.le⟩ ⟨he⟩ ⟨hn⟩
      have a : Le 5 5 x (ramification_height_degree_bound e e n) := .le_succ_of_le_ack (a.le.trans (iterate_ack_le _ _ _)) (by omega) (by exists_uniform_bound_of_induction)
      have b : Le 5 5 x (dedekind_height_bound_3 e e n) := .le_succ_of_le_ack (b.le.trans (iterate_ack_le _ _ _)) (by omega) (by exists_uniform_bound_of_induction)
      have c : Le 5 10 x (E.exists_preimage_of_mem_degree_zero d (ramification_height_degree_bound e e n)) :=
        .le_succ_of_le_ack ((E.degree_preimage_bound_le_tower _ _).trans (tower_le_ack 9 _)) (by omega) (by exists_uniform_bound_of_induction)
      exact c.add (b.mono (by omega))
    replace c := c 3 (by omega) 8 (by omega)
    generalize arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 E.exists_preimage_of_mem_degree_zero 3 3 d 8 = z at c ⊢
    have c : Le 5 19 x (d * (84 ^ 2 * z + 84 ^ 3)) := by exists_uniform_bound_of_induction
    exact c.le.trans (e ▸ (Function.iterate_succ_apply (ack 12) 19 (d + 8)).ge.trans (iterate_ack_le 12 20 (d + 8)))
  exact k _ rfl ((le_trans (by norm_num) (ackermann_arithmetic_bounds (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans
    (ack_mono_right 12 (Nat.le_add_left _ _))) ((Nat.le_add_right d 8).trans (lt_ack_right 12 _).le)

theorem valuation_normalization_outside (c x : Fin 4 → F) (n : Fin 4 → ℕ) (h7 : ∀ i, 7 ≤ n i) (h_loc_9582 : ∃ i, n i ≠ 8)
    (p : system_label_condition fun i => c i * x i ^ n i)
    (h : ∀ v ∉ S, (∀ i, v.valuation F (c i) = 1 ∧ v.valuation F (x i) ≤ 1) ∧ ∃ i, v.valuation F (x i) = 1) :
    logHeight (fun i => c i * x i ^ n i) ≤
      ack 13 28 * count_1 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨i, hi⟩ := h_loc_9582
  refine coordinate_ratio_valuation_cases hS p i fun v wed_100 k hk => ?_
  obtain ⟨h1, l, hl⟩ := h v wed_100
  have g := fun j => ring_of_integers_valuation_bound.discrete_power_gap _ ((Valuation.ne_zero_iff _).2 (ne_zero_pow (by have := h7 j; omega)
    (right_ne_zero_of_mul (p.2.1 j)))) (h1 j).2 _ (h7 j)
  simp only [map_div₀, map_mul, map_pow, (h1 _).1, one_mul] at hk ⊢
  rw [le_antisymm (pow_le_one' (h1 k).2 _) (by simpa [hl] using hk l)]
  simp only [div_one]
  exact ⟨mt (g i).2 hi, fun j => (g j).1⟩

omit hS in
theorem height_bound_of_place_count (N : ℕ) (h7 : 7 ≤ N) (h_loc_9582 : N ≠ 8) (c x : Fin 4 → F) (p : system_label_condition fun i => c i * x i ^ N) :
    N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count_1 fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)) := by
  have c0 := fun i => left_ne_zero_of_mul (p.2.1 i)
  rw [← logHeight_pow, show x ^ N = c⁻¹ * fun i => c i * x i ^ N from funext fun i =>
    (inv_mul_cancel_left₀ (c0 i) _).symm]
  refine (logHeight_mul_le _ _).trans (add_le_add le_rfl (coordinate_ratio_valuation_cases (finite_exceptional_places_div_frame_pow c0) p 0 fun v wed_100 k hk => ?_))
  have g := fun j => tangent_minor_cross_identity h7 (t := 1) (i := j) (j := k) (fun i => div_ne_zero (p.2.1 i) one_ne_zero) wed_100
    (by rw [div_one, div_one]) (by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (p.2.1 k)))).2 (hk j) :
      v.valuation F (c j * x j ^ N / (c k * x k ^ N)) ≤ 1)
  exact ⟨mt (g 0).2 h_loc_9582, fun j => (g j).1⟩

end w_arith.CoprimeSumHypotheses
