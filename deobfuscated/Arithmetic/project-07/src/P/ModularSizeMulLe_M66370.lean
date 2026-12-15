module
public import P.FinitePlaceEvalBound_M27428

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family
open NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

section Laws
variable {F : Type} [Field F] [NumberField F]

private lemma modular_size_mul_le (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := ((exists_bihomogeneous_coordinates F).2 x y).1

private lemma modular_norm_bound (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x y : 𝓞 F) : lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 :=
  ((exists_bihomogeneous_coordinates F).2 x y).2.1

private lemma norm_factor_sum_over_places (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x : 𝓞 F) (hx : x ≠ 0) :
    derivation_finset_prod (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.2.2.2.2.1 hx

private lemma log_bound_iff (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    lie_hom_of_commutator x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.2.2.2.2.2.1 L hL

private lemma log_height_int_cast (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (n : ℤ) : lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 n

private lemma lie_hom_map_zero (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h := log_height_int_cast exists_bihomogeneous_coordinates (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [derivation_finset_prod]

private lemma commutator_height_le (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    lie_hom_of_commutator (k : 𝓞 F) ≤ (⌈derivation_finset_prod k⌉₊ : ℝ) * L := by
  rw [log_height_int_cast exists_bihomogeneous_coordinates]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma norm_add_le_card_mul (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : lie_hom_of_commutator A ≤ N₁ * L)
    (h₂ : lie_hom_of_commutator B ≤ N₂ * L) (hL : 1 ≤ L) : lie_hom_of_commutator (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (modular_norm_bound exists_bihomogeneous_coordinates A B).trans ?_
  have h_le_5456 : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_2741 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (lie_hom_of_commutator A) (lie_hom_of_commutator B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith

private lemma matrix_product_norm_le (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : lie_hom_of_commutator A ≤ N * L) (h₂ : lie_hom_of_commutator B ≤ L) :
    lie_hom_of_commutator (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (modular_size_mul_le exists_bihomogeneous_coordinates A B).trans ?_
  push_cast
  linarith

end Laws

section Substitution
variable {γ α R : Type} [CommRing R]

private lemma specialize_int_constant (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold w_arith.V.is_adapted_family.specialize
  simp

private lemma specialize_add (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold w_arith.V.is_adapted_family.specialize
  simp

private lemma specialize_mul_var_left (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold w_arith.V.is_adapted_family.specialize
  simp

private lemma specialize_mul_var_right (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold w_arith.V.is_adapted_family.specialize
  simp

private lemma total_degree_x_le_one (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp

private lemma eval_rat_func_const (c : γ → R) (x : α → R) (k : ℤ) :
    eval_nested_mv_polynomial c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [w_arith.V.eval_nested_mv_polynomial]

private lemma eval_nested_var_left (c : γ → R) (x : α → R) (g : γ) :
    eval_nested_mv_polynomial c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [w_arith.V.eval_nested_mv_polynomial]

private lemma eval_nested_var_right (c : γ → R) (x : α → R) (l : α) :
    eval_nested_mv_polynomial c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [w_arith.V.eval_nested_mv_polynomial]

end Substitution

theorem polynomial_bound_of_bihomogeneous (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) : nested_polynomial_evaluation_bounds := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈derivation_finset_prod k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [specialize_int_constant, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [specialize_int_constant, MvPolynomial.coeff_C]
        split_ifs
        · exact commutator_height_le exists_bihomogeneous_coordinates k hL
        · rw [lie_hom_map_zero exists_bihomogeneous_coordinates]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [eval_rat_func_const]
        exact commutator_height_le exists_bihomogeneous_coordinates k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [specialize_add]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [specialize_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact norm_add_le_card_mul exists_bihomogeneous_coordinates ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact norm_add_le_card_mul exists_bihomogeneous_coordinates ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [specialize_mul_var_left]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [specialize_mul_var_left, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact matrix_product_norm_le exists_bihomogeneous_coordinates ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, eval_nested_var_left]
          exact matrix_product_norm_le exists_bihomogeneous_coordinates ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [specialize_mul_var_right]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (total_degree_x_le_one l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [specialize_mul_var_right, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [lie_hom_map_zero exists_bihomogeneous_coordinates]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, eval_nested_var_right]
          exact matrix_product_norm_le exists_bihomogeneous_coordinates ((hs F c L hL hc).2 x hx) (hx l)

theorem witt_variable_renaming_of_polynomial_bounds (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (h_arg_3321 : exists_small_nonzero_ideal_element_3) : witt_variable_renaming_condition := by
  intro F _ _ I hI t ht
  classical
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have h_le_8600 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have h_loc_2456 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have lie_103 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have h_le_1119 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero lie_103
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have h_loc_20489 : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 has_matrix_derivative_at_ratio.le)
  have h_loc_866 : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have h_lt_565 : (0 : ℝ) < X := by linarith
  have h_le_8419 : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have h_le_3338 : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) h_loc_866
    rwa [Real.log_exp] at this
  have h_le_5954 : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log h_lt_565 h_le_8419
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have height_bound_prod : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have spe_100 : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => spe_100 w), Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456, h_loc_20489, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log h_le_1119]
  obtain ⟨u, h_mem_1432, hu0, valuation_polynomial_data⟩ :=
    h_arg_3321 F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) height_bound_prod.ge
  have h_loc_12531 : (u : F) ≠ 0 := by exact_mod_cast hu0
  have h_lt_89 : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr h_loc_12531
  have height_linear_forms_le : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ number_field_log_bound F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (h_lt_89 w) (valuation_polynomial_data w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← norm_factor_sum_over_places exists_bihomogeneous_coordinates u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 h_mem_1432)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have eva_108 : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero eva_108) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold derivation_finset_prod
    exact Real.log_le_log h_le_1119 (hle.trans (le_max_right _ _))
  have h_mem_2113 : X ≠ 0 := by exact_mod_cast h_lt_565.ne'
  have h_loc_24386 : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact h_mem_2113 (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have h_le_5323 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul h_lt_565.ne' (h_lt_89 w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have h_ne_zero_861 : 0 ≤ number_field_log_bound F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have h_mem_1801 : ∀ w, e w ≤ number_field_log_bound F + Real.log 2 := by
    intro w
    rw [he, h_le_5323]
    linarith [height_linear_forms_le w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, h_le_5323]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      h_loc_2456]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left h_le_3338 has_matrix_derivative_at_ratio.le
      rwa [h_loc_20489] at this
    rw [hD] at h1
    linarith
  have hei_109 : ∀ w, -((finrank ℚ F : ℝ) * (number_field_log_bound F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (number_field_log_bound F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_mem_1801 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) h_ne_zero_861)
    rw [← Finset.sum_mul, h_loc_2456] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (number_field_log_bound F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases h_loc_21868 : 0 ≤ e w
    · linarith [mul_nonneg has_matrix_derivative_at_ratio.le h_ne_zero_861]
    · have h_loc_1078 := not_le.mp h_loc_21868
      nlinarith
  have h_loc_5194 : Real.log 2 ≤ number_field_log_bound F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ h_mem_1432, mul_ne_zero h_loc_24386 hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := hei_109 w
    nlinarith
  · have := h_mem_1801 w
    nlinarith

theorem auxiliary_mv_polynomial (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) : bounded_common_denominator := by
  intro F ι _ _ _ x
  classical
  choose n hn hy exh_100 hw using fun i => denominator_and_place_height_bounds (x i)
  choose y₀ hy₀ using hy
  have h_loc_19600 : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => h_loc_19600 j) (Finset.mem_univ i)
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_le_1119 : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have h_le_5243 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => exh_100 i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, h_le_1119, h_le_5243,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two has_matrix_derivative_at_ratio) (Finset.sum_nonneg fun j _ => h_loc_19600 j)
  rw [log_bound_iff exists_bihomogeneous_coordinates _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have h_loc_10798 : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast h_le_1119
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr h_le_5243
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) has_matrix_derivative_at_ratio)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul h_loc_10798 hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf

theorem number_field_polynomial_bounds_hold : number_field_polynomial_bounds := fun exists_bihomogeneous_coordinates => ⟨witt_variable_renaming_of_polynomial_bounds exists_bihomogeneous_coordinates, polynomial_bound_of_bihomogeneous exists_bihomogeneous_coordinates, auxiliary_mv_polynomial exists_bihomogeneous_coordinates⟩

end w_arith.V.is_adapted_family
