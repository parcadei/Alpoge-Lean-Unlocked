import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace PolynomialValuation_8

theorem scaled_height_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x y : F) :
    exists_fixed_tripotent_of_idempotent w u (x + y) ≤ max (exists_fixed_tripotent_of_idempotent w u x) (exists_fixed_tripotent_of_idempotent w u y) := by
  have key : ∀ a b : F, w a ≤ w b → exists_fixed_tripotent_of_idempotent w u a ≤ exists_fixed_tripotent_of_idempotent w u b := by
    intro a b h
    simp only [exists_fixed_tripotent_of_idempotent, map_pow, map_div₀, map_mul]
    gcongr
    all_goals exact zero_le
  rcases le_total (w x) (w y) with h | h
  · exact (key _ _ ((w.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)

def lex_add_hom : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply ofLex.injective
    ext <;> simp

theorem lex_projection_eq (x : ℝ ×ₗ ℤ) : lex_add_hom x = toLex ((ofLex x).1, 0) := rfl

def value_endomorphism : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative lex_add_hom)

theorem monotone_coarsening : Monotone value_endomorphism := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      rw [value_endomorphism, WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_le_coe]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := h
      show lex_add_hom (Multiplicative.toAdd a) ≤ lex_add_hom (Multiplicative.toAdd b)
      rw [Prod.Lex.le_iff] at h' ⊢
      simp only [lex_projection_eq, ofLex_toLex]
      rcases h' with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', le_rfl⟩

theorem coarsening_eq_of_zero_order (x y : Γ) (h0 : x = 0 ↔ y = 0) (hl : eta_100 x = eta_100 y) (ho : sum_109 y = 0) :
    value_endomorphism x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [map_zero]; exact (h0.mp rfl).symm
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (by simp)
    | coe b =>
      rw [value_endomorphism, WithZero.map'_coe, WithZero.coe_inj]
      simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
        neg_eq_zero] at hl ho
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      show ofLex (lex_add_hom (Multiplicative.toAdd a)) = ofLex (Multiplicative.toAdd b)
      rw [lex_projection_eq, ofLex_toLex]
      ext
      · exact hl
      · exact ho.symm

theorem coarsening_directional_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) : value_endomorphism (S.w d g) = S.wei_121 g :=
  coarsening_eq_of_zero_order _ _ (by simp) (S.size d g) (S.sum_compl_eq_zero_1 g)

theorem directional_square_corner_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) : SquareCornerBounds D S.wei_121 v → SquareCornerBounds D (S.w d) v := by
  have wed_100 : ∀ g, value_endomorphism (S.w d g) = S.wei_121 g := coarsening_directional_valuation S d
  have hm : Monotone value_endomorphism := monotone_coarsening
  have hA : value_endomorphism (n746359 (S.w d) v) = n746359 S.wei_121 v := by
    unfold n746359
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, wed_100]
  have hp : ∀ i j, value_endomorphism (w_arith.LevelSeven_1.pp D (S.w d) v i j) =
      w_arith.LevelSeven_1.pp D S.wei_121 v i j := by
    intro i j
    simp only [w_arith.LevelSeven_1.pp, map_div₀, map_pow, wed_100, hA]
  have he : value_endomorphism (w_arith.LevelSeven_1.f670928 D (S.w d) v) = w_arith.LevelSeven_1.f670928 D S.wei_121 v := by
    unfold w_arith.LevelSeven_1.f670928
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hp]
  have hn : value_endomorphism (w_arith.LevelSeven_1.o153732 D (S.w d) v) = w_arith.LevelSeven_1.o153732 D S.wei_121 v := by
    simp only [w_arith.LevelSeven_1.o153732, hm.map_max, hp]
  have lt : ∀ a b : Γ, value_endomorphism a < value_endomorphism b → a < b :=
    fun a b h => lt_of_not_ge fun h' => h.not_ge (hm h')
  rintro ⟨h1, h2, h3⟩
  refine ⟨lt _ _ ?_, lt _ _ ?_, lt _ _ ?_⟩
  · rw [hn, he]; exact h1
  · rw [wed_100, wed_100]; exact h2
  · rw [wed_100, wed_100]; exact h3

theorem lex_coordinates_spec (γ : Γ) (hγ : γ ≠ 0) :
    ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = (x : Γ) ∧ eta_100 γ = (ofLex (Multiplicative.toAdd x)).1 ∧
      sum_109 γ = -(ofLex (Multiplicative.toAdd x)).2 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  refine ⟨x, rfl, ?_, ?_⟩
  · simp [eta_100, WithZero.coe_ne_zero]
  · simp [sum_109, WithZero.coe_ne_zero]

theorem first_coordinate_mono_1 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : γ ≤ δ) : eta_100 γ ≤ eta_100 δ := by
  obtain ⟨x, rfl, hx, -⟩ := lex_coordinates_spec γ hγ
  obtain ⟨y, rfl, hy, -⟩ := lex_coordinates_spec δ hδ
  rw [hx, hy]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp h
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Multiplicative.toAdd_le.mpr h1
  rcases Prod.Lex.le_iff.mp h2 with h3 | ⟨h3, -⟩
  · exact h3.le
  · exact h3.le

theorem le_of_first_le_of_zero_orders {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : eta_100 γ ≤ eta_100 δ)
    (h_loc_21570 : sum_109 γ = 0) (h_loc_5982 : sum_109 δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl, hx, hxo⟩ := lex_coordinates_spec γ hγ
  obtain ⟨y, rfl, hy, hyo⟩ := lex_coordinates_spec δ hδ
  rw [hx, hy] at h
  rw [hxo] at h_loc_21570
  rw [hyo] at h_loc_5982
  apply WithZero.coe_le_coe.mpr
  apply Multiplicative.toAdd_le.mp
  apply Prod.Lex.le_iff.mpr
  rcases h.lt_or_eq with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3, by omega⟩

theorem base_max_of_directional_max_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (i : Fin 4) : S.w d (v i) = n746359 (S.w d) v → S.wei_121 (v i) = n746359 S.wei_121 v := by
  intro h
  apply le_antisymm
  · exact Finset.le_sup (f := fun j => S.wei_121 (v j)) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro j _
    have hj : S.w d (v j) ≤ n746359 (S.w d) v :=
      Finset.le_sup (f := fun j => S.w d (v j)) (Finset.mem_univ j)
    rw [← h] at hj
    by_cases h_loc_9170 : v j = 0
    · simp [h_loc_9170]
    have h_loc_18471 : v i ≠ 0 := by
      intro h0
      apply h_loc_9170
      rw [h0, map_zero] at hj
      exact (S.w d).zero_iff.mp (le_antisymm hj zero_le)
    have hdj : S.w d (v j) ≠ 0 := (S.w d).ne_zero_iff.mpr h_loc_9170
    have hdi : S.w d (v i) ≠ 0 := (S.w d).ne_zero_iff.mpr h_loc_18471
    have hl := first_coordinate_mono_1 hdj hdi hj
    rw [S.size, S.size] at hl
    exact le_of_first_le_of_zero_orders ((S.wei_121).ne_zero_iff.mpr h_loc_9170) ((S.wei_121).ne_zero_iff.mpr h_loc_18471) hl
      (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _)

theorem tuple_norm_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem pair_weight_perm_apply {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, tuple_norm_perm, Function.comp]

theorem pair_height_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ τ) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_weight_perm_apply]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [pair_weight_perm_apply] using this

theorem log_deriv_inv_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
  by_cases hx : x = 0
  · simp [exists_integral_adjoint_separator, hx]
  · simp only [exists_integral_adjoint_separator, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pp_comm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], log_deriv_inv_13,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem remaining_indices_eq_swap (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem finite_condition_of_perm_fixing_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    exists_transformed_value_lt_threshold D w (u ∘ τ) → exists_transformed_value_lt_threshold D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with h_loc_19799
  have hρ : mul_eq_map_inv_of_inv_eq i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [mul_eq_map_inv_of_inv_eq, ρ]
  have h_lt_505 : ρ 0 = 0 := by
    simp only [h_loc_19799, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have eva_108 : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := h_lt_505 ▸ eva_108 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, pair_height_comp_perm] at hi
  have e1 : w_arith.LevelSeven_1.o153732 D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [w_arith.LevelSeven_1.o153732, pair_weight_perm_apply, h_lt_505]
  have e2 : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : mul_eq_map_inv_of_inv_eq j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [w_arith.LevelSeven_1.o153732, pair_weight_perm_apply, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have spe_100 : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq j u) = w_arith.LevelSeven_1.o153732 D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases remaining_indices_eq_swap (ρ 1) (ρ 2) (ρ 3) h1 (h_lt_505 ▸ eva_108 2 0 (by decide))
      (h_lt_505 ▸ eva_108 3 0 (by decide)) (eva_108 1 2 (by decide)) (eva_108 1 3 (by decide))
      (eva_108 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, pp_comm D w u (swap 1 (ρ 1) 3)]
  rw [spe_100]
  exact hi

theorem neg_pair_factor_le_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ (-x) (-y)) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have prime_bound_le : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, prime_bound_le, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with intertwine_transformed_operator
  have key : sec_103 D δ (-x) (-y) = sec_103 D δ x y + ((e2 / y) * exists_integral_adjoint_separator D x - (e1 / x) * exists_integral_adjoint_separator D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [intertwine_transformed_operator]; ring
    simp only [sec_103, symbol, exists_integral_adjoint_separator, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (exists_integral_adjoint_separator D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (exists_integral_adjoint_separator D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem directional_fiber_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = n746359 (S.w d) (u ∘ σ))
    (h_loc_21736 : (∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h2' : S.wei_121 ((u ∘ σ) 0) = n746359 S.wei_121 (u ∘ σ))
    (hz : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u ((transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (transfer_derivation_bounds D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have h_loc_1176 := hS K F D u hu S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101
  have h_loc_15339 : n746359 S.wei_121 (u ∘ σ) = n746359 S.wei_121 u := tuple_norm_perm _ _ _
  have bounded_specialize_integer_variables : ¬ exists_transformed_value_lt_threshold D S.wei_121 (u ∘ σ) := fun h => hz (finite_condition_of_perm_fixing_zero D S.wei_121 u σ hσ h)
  have h_loc_4634 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = (max (w_arith.LevelSeven_1.f670928 D S.wei_121 (u ∘ σ))
      (Finset.univ.sup fun k => jacobian_matrix_identity D S.wei_121 S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← h_loc_1176.2.1 σ]
    simp only [w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons, bounded_specialize_integer_variables, ↓reduceDIte]
  set v := u ∘ σ with wed_100
  set M := max (w_arith.LevelSeven_1.f670928 D S.wei_121 v) (Finset.univ.sup fun k => jacobian_matrix_identity D S.wei_121 S.δ0 (v ∘ swap 0 k))
    with hM
  set w := S.wei_121 with hw
  set N := n746359 w u with hN
  have h_ne_zero_1148 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have height_cons_one_le_sum : v 0 = u 0 := by simp [wed_100, hσ]
  have hw0 : w (v 0) = N := h2'.trans h_loc_15339
  have lie_103 : N ≠ 0 := by rw [← hw0]; simpa using h_ne_zero_1148 0
  have h_le_1119 : 0 < N := zero_lt_iff.mpr lie_103
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    h_loc_15339 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have height_bound_prod : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have h_le_3288 : P = N * w (v 1) * w (v 2) * w (v 3) := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0]
  set x := v 1 / v 3 with hx
  set y := v 2 / v 3 with hy
  have hx0 : x ≠ 0 := div_ne_zero (h_ne_zero_1148 1) (h_ne_zero_1148 3)
  have hy0 : y ≠ 0 := div_ne_zero (h_ne_zero_1148 2) (h_ne_zero_1148 3)
  set s := max (w (sec_103 D S.δ0 x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) with hs
  have affine_row_derivative : P * w (sec_103 D S.δ0 x y) ^ 7 / N ^ 4 ≤ M := by
    have e : jacobian_matrix_identity D w S.δ0 v = P * w (sec_103 D S.δ0 x y) ^ 7 / N ^ 4 := by
      simp only [jacobian_matrix_identity, map_mul, map_pow, h_loc_15339, hP, hx, hy]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => jacobian_matrix_identity D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have tom : ∀ a b : Fin 4, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      P * w (exists_integral_adjoint_separator D (v a / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro a b hab
    have hep : pp D w v a 3 ≤ M := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, 3))
    refine le_trans ?_ hep
    have h_loc_3975 : pp D w v a 3 = w (v a) * w (v 3) * w (exists_integral_adjoint_separator D (v a / v 3)) ^ 7 / N ^ 2 := by
      simp only [pp, map_mul, map_pow, h_loc_15339]
    rw [h_loc_3975, h_le_3288]
    have e : N * w (v 1) * w (v 2) * w (v 3) = N * w (v a) * w (v b) * w (v 3) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_assoc N, mul_comm (w (v 1)), ← mul_assoc N]
    rw [e]
    have e2 : N * w (v a) * w (v b) * w (v 3) * w (exists_integral_adjoint_separator D (v a / v 3)) ^ 7 / N ^ 4 =
        w (v a) * w (v 3) * w (exists_integral_adjoint_separator D (v a / v 3)) ^ 7 / N ^ 2 * (w (v b) / N) := by
      field_simp
    rw [e2]
    calc _ ≤ w (v a) * w (v 3) * w (exists_integral_adjoint_separator D (v a / v 3)) ^ 7 / N ^ 2 * 1 := by
          gcongr
          exact (div_le_iff₀ h_le_1119).2 (by simpa using hle b)
      _ = _ := mul_one _
  have exists_nonarchimedean_product_approximation : P * w (exists_integral_adjoint_separator D x) ^ 7 / N ^ 4 ≤ M := tom 1 2 (Or.inl ⟨rfl, rfl⟩)
  have ty : P * w (exists_integral_adjoint_separator D y) ^ 7 / N ^ 4 ≤ M := tom 2 1 (Or.inr ⟨rfl, rfl⟩)
  have residue_approximation_of_discrete_norm : P * s ^ 7 / N ^ 4 ≤ M := by
    have hc : s = w (sec_103 D S.δ0 x y) ∨ s = w (exists_integral_adjoint_separator D x) ∨ s = w (exists_integral_adjoint_separator D y) := by
      rcases max_choice (w (sec_103 D S.δ0 x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) with h | h
      · exact Or.inl (hs.trans h)
      · rcases max_choice (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)) with h' | h'
        · exact Or.inr (Or.inl ((hs.trans h).trans h'))
        · exact Or.inr (Or.inr ((hs.trans h).trans h'))
    rcases hc with e | e | e <;> rw [e] <;> assumption
  have log_height_le_of_size_bound : size D w S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ s := by
    have h_loc_23005 : ∀ z : F, exists_integral_adjoint_separator D (-z) = exists_integral_adjoint_separator D z := fun z => by simp [exists_integral_adjoint_separator, neg_div_neg_eq]
    rw [neg_div, neg_div]
    unfold size
    rw [h_loc_23005, h_loc_23005]
    exact max_le (neg_pair_factor_le_max D w S.δ0 (by simpa using S.mul_vec_projection) two x y hx0 hy0)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hU := hA.2.2.2 K F D u hu S q0 q hB tan_101 hq d (-v 1 / v 3) (-v 2 / v 3)
    (div_ne_zero (neg_ne_zero.mpr (h_ne_zero_1148 1)) (h_ne_zero_1148 3))
    (div_ne_zero (neg_ne_zero.mpr (h_ne_zero_1148 2)) (h_ne_zero_1148 3))
  have hXY : w (transfer_derivation_bounds D S.δ0 q0 v - transfer_derivation_bounds D (S.δ d) (q d) v) ≤ w 2 * s ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le log_height_le_of_size_bound 2))
  rw [h_loc_4634]
  unfold exists_fixed_tripotent_of_idempotent
  rw [← sub_div, height_cons_one_le_sum, height_bound_prod]
  have spe_100 : w ((∏ i, v i) ^ 2 * ((transfer_derivation_bounds D S.δ0 q0 v - transfer_derivation_bounds D (S.δ d) (q d) v) / u 0) ^ 7 / u 0) =
      P ^ 2 * w (transfer_derivation_bounds D S.δ0 q0 v - transfer_derivation_bounds D (S.δ d) (q d) v) ^ 7 / N ^ 8 := by
    rw [← height_cons_one_le_sum]
    simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    field_simp
  rw [spe_100]
  have finite_prime_condition_of_max_valuation_diff : P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8 = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
    field_simp
  calc (P ^ 2 * w (transfer_derivation_bounds D S.δ0 q0 v - transfer_derivation_bounds D (S.δ d) (q d) v) ^ 7 / N ^ 8) ^ 7
      ≤ (P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8) ^ 7 :=
        pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
          (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hXY 7)) zero_le) 7
    _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [finite_prime_condition_of_max_valuation_diff, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le residue_approximation_of_discrete_norm 14)

theorem log_deriv_mul_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  simp only [exists_integral_adjoint_separator, Derivation.map_neg, neg_div_neg_eq]

theorem valuation_log_deriv_ratio_symm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (exists_integral_adjoint_separator D (b / a)) = w (exists_integral_adjoint_separator D (a / b)) := by
  have e := log_deriv_mul_13 D (div_ne_zero ha hb) (div_ne_zero hb ha)
  rw [show a / b * (b / a) = 1 by field_simp] at e
  have e1 : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  rw [e1] at e
  have : exists_integral_adjoint_separator D (b / a) = - exists_integral_adjoint_separator D (a / b) := by linear_combination -e
  rw [this, Valuation.map_neg]

theorem log_derivative_div_sub {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D (x / z) - exists_integral_adjoint_separator D (y / z) := by
  have e := log_deriv_mul_13 D (div_ne_zero hx hy) (div_ne_zero hy hz)
  rw [show x / y * (y / z) = x / z by field_simp] at e
  rw [e]; ring

theorem valuation_half_linear_combination_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a b c d : F) (ha : w a ≤ w 2) (hb : w b ≤ w 2) :
    w ((a * c + b * d) / 2) ≤ max (w c) (w d) := by
  have exists_norm_reduction : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [map_div₀, div_le_iff₀ exists_norm_reduction]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) ha
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) hb

theorem operator_zero_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at h
  linear_combination -h

theorem valuation_neg_defect_div_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) {A : F} (hA : A ≠ 0) : w ((δ (-A) + δ A) / A) ≤ w 2 := by
  have h := hap.add A (-A)
  rw [add_neg_cancel, operator_zero_1 w δ hap, Valuation.map_neg, max_self,
    Nat.cast_ofNat] at h
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  rw [map_div₀, div_le_iff₀ hA']
  rw [show (0 : F) - δ A - δ (-A) = -(δ (-A) + δ A) by ring, Valuation.map_neg] at h
  exact h

theorem neg_factor_bound_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (sec_103 D δ (-A) (-B)) ≤ max (w (sec_103 D δ A B)) (max (w (exists_integral_adjoint_separator D A)) (w (exists_integral_adjoint_separator D B))) := by
  have key : sec_103 D δ (-A) (-B) = sec_103 D δ A B +
      ((-((δ (-A) + δ A) / A)) * exists_integral_adjoint_separator D B + ((δ (-B) + δ B) / B) * exists_integral_adjoint_separator D A) / 2 := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  refine (valuation_half_linear_combination_le w h2 _ _ _ _ ?_ (valuation_neg_defect_div_le w δ hap hB)).trans ?_
  · rw [Valuation.map_neg]; exact valuation_neg_defect_div_le w δ hap hA
  · rw [max_comm]

theorem automorphy_factor_antisymm_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B : F) : sec_103 D δ B A = - sec_103 D δ A B := by
  simp only [sec_103, symbol]
  ring

theorem factor_quotient_inverse_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0)
    {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) :
    w (sec_103 D δ (A / B) B⁻¹ + sec_103 D δ A B) ≤ max (w (exists_integral_adjoint_separator D B)) (w (exists_integral_adjoint_separator D (A / B))) := by
  have key : sec_103 D δ (A / B) B⁻¹ + sec_103 D δ A B =
      (((δ A - A / B * δ B - B * δ (A / B)) / A) * exists_integral_adjoint_separator D B +
        (-(B * δ B⁻¹ + B⁻¹ * δ B)) * exists_integral_adjoint_separator D (A / B)) / 2 := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.leibniz_div, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [key]
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  refine valuation_half_linear_combination_le w h2 _ _ _ _ ?_ ?_
  · have h := hap.mul (A / B) B
    rw [div_mul_cancel₀ A hB, Nat.cast_ofNat, ← Valuation.map_mul, div_mul_cancel₀ A hB] at h
    rw [map_div₀, div_le_iff₀ hA']
    exact h
  · have h := hap.mul B B⁻¹
    rw [mul_inv_cancel₀ hB, Nat.cast_ofNat, ← Valuation.map_mul, mul_inv_cancel₀ hB,
      Valuation.map_one, mul_one] at h
    have h1 := hap.mul 1 1
    rw [mul_one, Nat.cast_ofNat, Valuation.map_one, mul_one, mul_one, one_mul] at h1
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
    rw [Valuation.map_neg, show B * δ B⁻¹ + B⁻¹ * δ B = δ 1 - (δ 1 - B * δ B⁻¹ - B⁻¹ * δ B) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le h1 h)

theorem weighted_derivation_triple_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (sec_103 D δ (x / y) (z / y)) ≤
      max (w (sec_103 D δ (x / z) (y / z))) (max (w (exists_integral_adjoint_separator D (y / z))) (w (exists_integral_adjoint_separator D (x / y)))) := by
  have h := factor_quotient_inverse_bound D w δ hap h2 (div_ne_zero hx hz) (div_ne_zero hy hz)
  rw [show x / z / (y / z) = x / y by field_simp, inv_div] at h
  rw [show sec_103 D δ (x / y) (z / y) = (sec_103 D δ (x / y) (z / y) + sec_103 D δ (x / z) (y / z)) -
    sec_103 D δ (x / z) (y / z) by ring]
  refine (Valuation.map_sub w _ _).trans ?_
  rw [max_comm]
  exact max_le_max le_rfl h

theorem distinct_nonzero_indices_cases : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem pair_bound_of_index_cases {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0)
    (t : Fin 4 → F) (eva_108 : ∀ i, t i ≠ 0) (a b c : Fin 4)
    (habc : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
      (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    size D w δ (-t a / t c) (-t b / t c) ≤ max (w (sec_103 D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (exists_integral_adjoint_separator D (t 1 / t 2))) (w (exists_integral_adjoint_separator D (t 1 / t 3)))) (w (exists_integral_adjoint_separator D (t 2 / t 3)))) := by
  have hn := neg_factor_bound_of_nonzero D w δ hap h2 (div_ne_zero (eva_108 a) (eva_108 c))
    (div_ne_zero (eva_108 b) (eva_108 c))
  have hs : size D w δ (-t a / t c) (-t b / t c) ≤ max (w (sec_103 D δ (t a / t c) (t b / t c)))
      (max (w (exists_integral_adjoint_separator D (t a / t c))) (w (exists_integral_adjoint_separator D (t b / t c)))) := by
    unfold size
    rw [neg_div, neg_div, log_deriv_neg_invariant, log_deriv_neg_invariant]
    exact max_le hn (le_max_right _ _)
  refine hs.trans ?_
  have h_loc_22368 := valuation_log_deriv_ratio_symm D w (eva_108 1) (eva_108 2)
  have h_lt_1004 := valuation_log_deriv_ratio_symm D w (eva_108 1) (eva_108 3)
  have h_loc_22253 := valuation_log_deriv_ratio_symm D w (eva_108 2) (eva_108 3)
  have s := fun i j => congrArg w (automorphy_factor_antisymm_1 D δ (t i / t 3) (t j / t 3))
  have s2 := fun i j => congrArg w (automorphy_factor_antisymm_1 D δ (t i / t 2) (t j / t 2))
  have s1 := fun i j => congrArg w (automorphy_factor_antisymm_1 D δ (t i / t 1) (t j / t 1))
  have h_loc_14546 := weighted_derivation_triple_bound D w δ hap h2 (eva_108 1) (eva_108 2) (eva_108 3)
  have h_loc_3904 := weighted_derivation_triple_bound D w δ hap h2 (eva_108 2) (eva_108 1) (eva_108 3)
  simp only [Valuation.map_neg] at s s2 s1
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2]
    (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [h_loc_22253]
    refine max_le (h_loc_14546.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s2 1 3, h_loc_22253]
    refine max_le (h_loc_14546.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at h_loc_3904
    rw [h_loc_22368] at h_loc_3904
    rw [h_loc_22368, h_lt_1004]
    refine max_le (h_loc_3904.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at h_loc_3904
    rw [h_loc_22368] at h_loc_3904
    rw [s1 2 3, h_loc_22368, h_lt_1004]
    refine max_le (h_loc_3904.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem quad_norm_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : n746359 w (t ∘ π) = n746359 w t := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((t ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem pair_value_reindex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (t ∘ π) i j = pp D w t (π i) (π j) := by
  unfold pp
  rw [quad_norm_comp_perm]
  rfl

theorem pair_height_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (t ∘ π) = w_arith.LevelSeven_1.f670928 D w t := by
  unfold w_arith.LevelSeven_1.f670928
  simp only [pair_value_reindex]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using this

theorem pp_comm_of_ne {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) {i j : Fin 4} (hi : t i ≠ 0) (hj : t j ≠ 0) :
    pp D w t i j = pp D w t j i := by
  unfold pp
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    Valuation.map_mul, Valuation.map_pow, valuation_log_deriv_ratio_symm D w hj hi, mul_comm (w (t i))]

theorem pair_bound_of_tail_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (eva_108 : ∀ i, t i ≠ 0)
    (π : Equiv.Perm (Fin 4)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h23 : (π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) : SquareCornerBounds D w t → SquareCornerBounds D w (t ∘ π) := by
  rintro ⟨hn, hb1, h_mem_2364⟩
  have hnn : o153732 D w (t ∘ π) = o153732 D w t := by
    unfold o153732
    rw [pair_value_reindex, pair_value_reindex, h0, h1]
    rcases h23 with ⟨e2, spe_100⟩ | ⟨e2, spe_100⟩
    · rw [e2, spe_100]
    · rw [e2, spe_100, pp_comm_of_ne D w t (eva_108 3) (eva_108 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnn, pair_height_perm]; exact hn
  · simp only [Function.comp_apply, h0, h1]; exact hb1
  · simp only [Function.comp_apply, h0, h1]
    rcases h23 with ⟨_, spe_100⟩ | ⟨_, spe_100⟩
    · rw [spe_100]; exact h_mem_2364
    · rw [spe_100]
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_right w h_mem_2364]
      exact h_mem_2364

theorem gap_of_not_square_corner_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (eva_108 : ∀ i, t i ≠ 0)
    (h0 : w (t 0) = n746359 w t) (h_loc_19040 : ¬ SquareCornerBounds D w t) (hme_111 : o153732 D w t < w_arith.LevelSeven_1.f670928 D w t) :
    scaled_from_cols_weight_le w t ≤ w (t 0 + t 1) / n746359 w t ∧ scaled_from_cols_weight_le w t ≠ 0 := by
  have pos : ∀ i, 0 < w (t i) := fun i => (Valuation.pos_iff w).2 (eva_108 i)
  have hn : 0 < n746359 w t := h0 ▸ pos 0
  have le : ∀ i, w (t i) ≤ n746359 w t := fun i =>
    Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)
  unfold scaled_from_cols_weight_le
  refine ⟨?_, div_ne_zero ?_ hn.ne'⟩
  · apply div_le_div_of_nonneg_right _ zero_le
    have hc : w (t 1) ≤ w (t 0 + t 1) ∨ w (t 3) ≤ w (t 0 + t 1) := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact h_loc_19040 ⟨hme_111, hc.1, hc.2⟩
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans ((max_le (le 0) (le 1)).trans ?_)
      rw [← h0]
      have e : t 0 = (t 0 + t 1) - t 1 := by ring
      rw [e]
      exact (Valuation.map_sub w _ _).trans (max_le le_rfl hc) |>.trans_eq (by rw [← e])
    · refine (min_le_right _ _).trans (max_le ?_ hc)
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add w _ _).trans (max_le le_rfl hc)
  · exact (lt_min (lt_max_of_lt_left (pos 0)) (lt_max_of_lt_left (pos 2))).ne'

theorem pair_estimate_of_corner_failure {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (X : F) (hs : ∑ i, t i = 0)
    (eva_108 : ∀ i, t i ≠ 0) (h0 : w (t 0) = n746359 w t) (h_loc_19040 : ¬ SquareCornerBounds D w t)
    (hme_111 : o153732 D w t < w_arith.LevelSeven_1.f670928 D w t)
    (hX : w X ≤ w 2 * max (w (sec_103 D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (exists_integral_adjoint_separator D (t 1 / t 2))) (w (exists_integral_adjoint_separator D (t 1 / t 3)))) (w (exists_integral_adjoint_separator D (t 2 / t 3)))) ^ 2) :
    w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ t := by
  have hT : t 0 ≠ 0 := eva_108 0
  have hn : 0 < w (t 0) := (Valuation.pos_iff w).2 hT
  have le : ∀ i, w (t i) ≤ w (t 0) := fun i =>
    (Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)).trans_eq h0.symm
  have gen : ∀ f : F, w X ≤ w 2 * w f ^ 2 →
      w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ t →
      w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ t := by
    intro f hf hz
    have e : w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ≤
        w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) := by
      rw [show (2 : F) ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) =
        (∏ i, t i) ^ 2 * (2 * f ^ 2 / t 0) ^ 7 / t 0 by ring]
      simp only [map_mul, map_div₀, map_pow]
      gcongr
    calc _ ≤ w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) ^ 7 :=
          pow_le_pow_left₀ zero_le e 7
      _ = w 2 ^ 49 * w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 := by
          rw [map_mul, map_pow, mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul' le_rfl hz
  obtain ⟨aev_102, hne_108⟩ := gap_of_not_square_corner_bounds D w t hs eva_108 h0 h_loc_19040 hme_111
  have h_lt_1100 : 0 < scaled_from_cols_weight_le w t ^ 5 := pow_pos (zero_lt_iff.2 hne_108) 5
  have rational_matrix_subspace_power_bounds : (w_arith.LevelSeven_1.f670928 D w t * o153732 D w t) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ t := by
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds; exact le_max_of_le_left (le_max_left _ _)
  have polynomial_identity_property_1 : ((w (t 0 + t 1) / n746359 w t) ^ 7 * w_arith.LevelSeven_1.f670928 D w t ^ 2 / scaled_from_cols_weight_le w t ^ 5) ^ 7 ≤
      w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ t := by
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds; exact le_max_of_le_left (le_max_right _ _)
  have matrix_index_family_2 : w_arith.LevelSeven_1.valuation_threshold_1 D w δ t ^ 14 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ t := by
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds; exact le_max_of_le_right (le_max_right _ _)
  have A2 : w_arith.LevelSeven_1.f670928 D w t ^ 2 * scaled_from_cols_weight_le w t ^ 2 ≤
      (w (t 0 + t 1) / n746359 w t) ^ 7 * w_arith.LevelSeven_1.f670928 D w t ^ 2 / scaled_from_cols_weight_le w t ^ 5 := by
    rw [le_div_iff₀ h_lt_1100]
    calc w_arith.LevelSeven_1.f670928 D w t ^ 2 * scaled_from_cols_weight_le w t ^ 2 * scaled_from_cols_weight_le w t ^ 5
        = w_arith.LevelSeven_1.f670928 D w t ^ 2 * scaled_from_cols_weight_le w t ^ 7 := by rw [mul_assoc, ← pow_add]
      _ ≤ w_arith.LevelSeven_1.f670928 D w t ^ 2 * (w (t 0 + t 1) / n746359 w t) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le aev_102 7)
      _ = _ := mul_comm _ _
  have h_loc_14306 : ∀ i j, pp D w t i j = w (t i * t j * exists_integral_adjoint_separator D (t i / t j) ^ 7 / t 0 ^ 2) := by
    intro i j
    unfold pp
    rw [← h0, map_div₀, map_pow]
  have hpp : ∀ i j, w (t i * t j * exists_integral_adjoint_separator D (t i / t j) ^ 7 / t 0 ^ 2) ≤ w_arith.LevelSeven_1.f670928 D w t := by
    intro i j
    rw [← h_loc_14306]
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2) (Finset.mem_univ (i, j))
  have h_loc_22145 : ∀ i, i = 2 ∨ i = 3 → w (t i) / w (t 0) ≤ scaled_from_cols_weight_le w t := by
    intro i hi
    unfold scaled_from_cols_weight_le
    rw [← h0]
    refine div_le_div_of_nonneg_right (le_min ((le i).trans (le_max_left _ _)) ?_) zero_le
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cross : ∀ i j k, i ≠ 0 → (k = 2 ∨ k = 3) →
      (∏ i, t i) ^ 2 * (exists_integral_adjoint_separator D (t i / t j) ^ 2 / t 0) ^ 7 / t 0 =
        (t i * t j * exists_integral_adjoint_separator D (t i / t j) ^ 7 / t 0 ^ 2) ^ 2 * (t k / t 0) ^ 2 →
      w ((∏ i, t i) ^ 2 * (exists_integral_adjoint_separator D (t i / t j) ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤
        w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ t := by
    intro i j k _ hk e
    refine le_trans ?_ polynomial_identity_property_1
    apply pow_le_pow_left₀ zero_le _ 7
    rw [e, map_mul, map_pow, map_pow, map_div₀ w (t k)]
    exact (mul_le_mul' (pow_le_pow_left₀ zero_le (hpp i j) 2)
      (pow_le_pow_left₀ zero_le (h_loc_22145 k hk) 2)).trans A2
  rcases max_choice (w (sec_103 D δ (t 1 / t 3) (t 2 / t 3)))
    (max (max (w (exists_integral_adjoint_separator D (t 1 / t 2))) (w (exists_integral_adjoint_separator D (t 1 / t 3)))) (w (exists_integral_adjoint_separator D (t 2 / t 3))))
    with hm | hm <;> rw [hm] at hX
  · refine gen _ hX (le_trans (le_of_eq ?_) matrix_index_family_2)
    unfold w_arith.LevelSeven_1.valuation_threshold_1 at ⊢
    simp only [h_loc_19040, h0, ↓reduceIte]
    unfold jacobian_matrix_identity
    rw [← h0, show (∏ i, t i) ^ 2 * (sec_103 D δ (t 1 / t 3) (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      ((∏ i, t i) * sec_103 D δ (t 1 / t 3) (t 2 / t 3) ^ 7 / t 0 ^ 4) ^ 2 by field_simp]
    simp only [map_pow, map_div₀, map_mul, ← pow_mul, Nat.reduceMul]
  rcases max_choice (max (w (exists_integral_adjoint_separator D (t 1 / t 2))) (w (exists_integral_adjoint_separator D (t 1 / t 3)))) (w (exists_integral_adjoint_separator D (t 2 / t 3)))
    with par_101 | par_101 <;> rw [par_101] at hX
  · rcases max_choice (w (exists_integral_adjoint_separator D (t 1 / t 2))) (w (exists_integral_adjoint_separator D (t 1 / t 3))) with thr_100 | thr_100 <;>
      rw [thr_100] at hX
    · refine gen _ hX (cross 1 2 3 (by decide) (Or.inr rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
    · refine gen _ hX (cross 1 3 2 (by decide) (Or.inl rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
  · refine gen _ hX (le_trans ?_ rational_matrix_subspace_power_bounds)
    apply pow_le_pow_left₀ zero_le _ 7
    rw [show (∏ i, t i) ^ 2 * (exists_integral_adjoint_separator D (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      (t 2 * t 3 * exists_integral_adjoint_separator D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * (t 1 / t 0) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp]
    rw [map_mul, map_pow, map_pow, map_div₀ w (t 1)]
    have h1 : (w (t 1) / w (t 0)) ^ 2 ≤ 1 := pow_le_one₀ zero_le ((div_le_one₀ hn).2 (le 1))
    have hnn : w (t 2 * t 3 * exists_integral_adjoint_separator D (t 2 / t 3) ^ 7 / t 0 ^ 2) ≤ o153732 D w t := by
      rw [← h_loc_14306]
      unfold o153732
      exact le_max_right _ _
    calc _ ≤ w (t 2 * t 3 * exists_integral_adjoint_separator D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * 1 := mul_le_mul' le_rfl h1
      _ = w (t 2 * t 3 * exists_integral_adjoint_separator D (t 2 / t 3) ^ 7 / t 0 ^ 2) *
          w (t 2 * t 3 * exists_integral_adjoint_separator D (t 2 / t 3) ^ 7 / t 0 ^ 2) := by rw [mul_one, sq]
      _ ≤ _ := mul_le_mul' (hpp 2 3) hnn

theorem directional_pair_estimate_1 (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = n746359 (S.w d) (u ∘ σ))
    (h_loc_21736 : (∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h2' : S.wei_121 ((u ∘ σ) 0) = n746359 S.wei_121 (u ∘ σ))
    (hz : exists_transformed_value_lt_threshold D S.wei_121 u) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u ((transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (transfer_derivation_bounds D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hap := S.mul_vec_projection
  unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
  rw [dite_cond_eq_true (eq_true hz)]
  obtain ⟨t, ht⟩ : ∃ t, t = mul_eq_map_inv_of_inv_eq hz.choose u := ⟨_, rfl⟩
  have hspec : o153732 D S.wei_121 t < w_arith.LevelSeven_1.f670928 D S.wei_121 u := ht ▸ hz.choose_spec
  rw [← ht]
  set τ := Equiv.swap (1 : Fin 4) hz.choose.succ with hτ
  have htu : t = u ∘ τ := ht
  have h_le_4907 : τ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero hz.choose).symm
  have exc_101 : t 0 = u 0 := by rw [htu, Function.comp_apply, h_le_4907]
  have height_bound_prod : ∏ i, t i = ∏ i, u i := by rw [htu]; exact Equiv.prod_comp τ u
  have hsum : ∑ i, t i = 0 := by
    rw [htu]
    exact (Equiv.sum_comp τ u).trans hu.eq
  have htne : ∀ j, t j ≠ 0 := fun j => by rw [htu]; exact hu.ne _
  have h0t : S.wei_121 (t 0) = n746359 S.wei_121 t := by
    rw [htu, quad_norm_comp_perm, Function.comp_apply, h_le_4907]
    simpa [hσ, quad_norm_comp_perm] using h2'
  have hme_111 : o153732 D S.wei_121 t < w_arith.LevelSeven_1.f670928 D S.wei_121 t := by
    rw [htu, pair_height_perm]
    rw [htu] at hspec
    exact hspec
  set ρ := σ.trans τ with hρ
  have wed_100 : u ∘ σ = t ∘ ρ := by
    funext k
    simp [htu, hρ, hτ, Equiv.swap_apply_self]
  have h_lt_505 : ρ 0 = 0 := by simp [hρ, hσ, h_le_4907]
  have hinj : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have hcases := distinct_nonzero_indices_cases (ρ 1) (ρ 2) (ρ 3)
    (fun e => absurd (h_lt_505.trans e.symm) (hinj 0 1 (by decide)))
    (fun e => absurd (h_lt_505.trans e.symm) (hinj 0 2 (by decide)))
    (fun e => absurd (h_lt_505.trans e.symm) (hinj 0 3 (by decide)))
    (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have h_loc_19040 : ¬ SquareCornerBounds D S.wei_121 t := by
    intro hN
    have key : ∀ j : Fin 3, (ρ (Equiv.swap 1 j.succ 1) = 1) →
        ((ρ (Equiv.swap 1 j.succ 2) = 2 ∧ ρ (Equiv.swap 1 j.succ 3) = 3) ∨
          (ρ (Equiv.swap 1 j.succ 2) = 3 ∧ ρ (Equiv.swap 1 j.succ 3) = 2)) → False := by
      intro j e1 h_mem_1088
      apply h_loc_21736 j
      have e : mul_eq_map_inv_of_inv_eq j (u ∘ σ) = t ∘ ((Equiv.swap 1 j.succ).trans ρ) := by
        rw [wed_100]; rfl
      rw [e]
      refine pair_bound_of_tail_swap D S.wei_121 t hsum htne _ ?_ e1 h_mem_1088 hN
      show ρ (Equiv.swap 1 j.succ 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm, h_lt_505]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact key 0 (by simpa using a) (Or.inl ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inl ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 0 (by simpa using a) (Or.inr ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inr ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inl ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
  have hsize := pair_bound_of_index_cases D S.wei_121 S.δ0 hap h_loc_7101 t htne (ρ 1) (ρ 2) (ρ 3) hcases
  have hg : -(u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hh' : -(u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hU := hA.2.2.2 K F D u hu S q0 q hB tan_101 hq d _ _ hg hh'
  have hX : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) - transfer_derivation_bounds D (S.δ d) (q d) (u ∘ σ)) ≤ S.wei_121 2 *
      max (S.wei_121 (sec_103 D S.δ0 (t 1 / t 3) (t 2 / t 3))) (max (max (S.wei_121 (exists_integral_adjoint_separator D (t 1 / t 2)))
        (S.wei_121 (exists_integral_adjoint_separator D (t 1 / t 3)))) (S.wei_121 (exists_integral_adjoint_separator D (t 2 / t 3)))) ^ 2 := by
    unfold transfer_derivation_bounds
    rw [Valuation.map_sub_swap]
    refine hU.trans ?_
    rw [wed_100]
    gcongr
    exact hsize
  have hs := pair_estimate_of_corner_failure D S.wei_121 S.δ0 t _ hsum htne h0t h_loc_19040 hme_111 hX
  rw [height_bound_prod, exc_101] at hs
  have e : (u ∘ σ) 0 = u 0 := by simp [hσ]
  unfold exists_fixed_tripotent_of_idempotent
  rw [e, ← sub_div]
  exact hs

theorem quad_norm_perm {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (a ∘ τ) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((a ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem log_deriv_div_rev {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (b / a) = -exists_integral_adjoint_separator D (a / b) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  have hy : b / a ≠ 0 := div_ne_zero hb ha
  have hxy : a / b * (b / a) = 1 := by field_simp
  have h := D.leibniz (a / b) (b / a)
  rw [hxy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold exists_integral_adjoint_separator
  generalize a / b = x at *
  generalize b / a = y at *
  calc D y / y = x * D y := by rw [div_eq_iff hy]; linear_combination (-D y) * hxy
    _ = -(y * D x) := by linear_combination -h
    _ = -(D x / x) := by rw [neg_inj, eq_div_iff hx]; linear_combination (D x) * hxy

theorem pp_comm_of_all_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i j : Fin 4) : pp D w a i j = pp D w a j i := by
  unfold pp
  rw [log_deriv_div_rev D (a i) (a j) (ha i) (ha j), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem pair_value_reindex_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4))
    (i j : Fin 4) : pp D w (a ∘ τ) i j = pp D w a (τ i) (τ j) := by
  simp only [pp, Function.comp_apply, quad_norm_perm]

theorem pair_height_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (a ∘ τ) = w_arith.LevelSeven_1.f670928 D w a := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_value_reindex_1]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [pair_value_reindex_1] using this

theorem swap_indices_cases :
    ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin 3,
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (0 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (0 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (1 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (1 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (2 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (2 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 2))) := by
  decide

theorem not_finite_condition_comp_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu0 : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (hσ : σ 0 = 0) (hz : ¬ exists_transformed_value_lt_threshold D w u) : ¬ exists_transformed_value_lt_threshold D w (u ∘ σ) := by
  rintro ⟨i, hi⟩
  apply hz
  have h_loc_13929 : ∀ k, σ k = ![0, σ 1, σ 2, σ 3] k := by
    intro k; fin_cases k <;> simp [hσ]
  have eva_108 : ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk h => hk (σ.injective (h.trans hσ.symm))
  have hdi : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l exists_compatible_local_transform h => exists_compatible_local_transform (σ.injective h)
  rw [pair_height_reindex] at hi
  have key := swap_indices_cases (σ 1) (σ 2) (σ 3) (eva_108 1 (by decide)) (eva_108 2 (by decide))
    (eva_108 3 (by decide)) (hdi 1 2 (by decide)) (hdi 1 3 (by decide)) (hdi 2 3 (by decide)) i
  simp only [← h_loc_13929] at key
  rcases key with ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ <;>
  [refine ⟨0, lt_of_eq_of_lt ?_ hi⟩; refine ⟨1, lt_of_eq_of_lt ?_ hi⟩;
    refine ⟨2, lt_of_eq_of_lt ?_ hi⟩] <;>
  · simp only [w_arith.LevelSeven_1.o153732, mul_eq_map_inv_of_inv_eq]
    rw [pair_value_reindex_1 D w (u ∘ σ), pair_value_reindex_1 D w (u ∘ σ),
      pair_value_reindex_1 D w u σ, pair_value_reindex_1 D w u σ, pair_value_reindex_1 D w u,
      pair_value_reindex_1 D w u]
    rw [e0, e1]
    rcases he with ⟨e2, spe_100⟩ | ⟨e2, spe_100⟩
    · rw [e2, spe_100]
    · rw [e2, spe_100]
      congr 1
      exact pp_comm_of_all_ne D w u hu0 _ _

theorem size_neg_neg_le_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    size D w δ (-a) (-b) ≤ max (w (sec_103 D δ a b)) (max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b))) := by
  have hom : ∀ x : F, exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := fun x => by simp [exists_integral_adjoint_separator, neg_div_neg_eq]
  have h0 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have he : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / x) ≤ w 2 := fun x hx => by
    have := hδ.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx))]
    have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
    rwa [e, Valuation.map_neg]
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  by_cases h2 : (2 : F) = 0
  · simp [sec_103, h2]
  have key : sec_103 D δ (-a) (-b) = sec_103 D δ a b +
      ((δ (-b) + δ b) / b * exists_integral_adjoint_separator D a - (δ (-a) + δ a) / a * exists_integral_adjoint_separator D b) / 2 := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w 2 * w (exists_integral_adjoint_separator D a) := by gcongr; exact he b hb
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w 2 * w (exists_integral_adjoint_separator D b) := by gcongr; exact he a ha
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_right _ _

theorem directional_size_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < n746359 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ))
    (h_loc_21736 : (∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h_loc_23187 : S.wei_121 ((u ∘ σ) 0) < n746359 S.wei_121 (u ∘ σ)) (h2' : S.wei_121 ((u ∘ σ) 2) = n746359 S.wei_121 (u ∘ σ)) (h_loc_24669 : S.wei_121 ((u ∘ σ) 3) = n746359 S.wei_121 (u ∘ σ))
    (hz : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u (((u ∘ σ) 0 * transfer_derivation_bounds D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * transfer_derivation_bounds D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  have height_cons_one_le_sum : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_ne_zero_29 : S.wei_121 ((u ∘ σ) 0) = S.wei_121 (u 0) := by rw [height_cons_one_le_sum]
  have hN : n746359 S.wei_121 (u ∘ σ) = n746359 S.wei_121 u := quad_norm_perm _ _ _
  rw [hN] at h_loc_23187 h2' h_loc_24669
  have h_ne_zero_861 : S.wei_121 (u 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (eva_108 0)
  have lie_103 : n746359 S.wei_121 u ≠ 0 := by rw [← h_loc_24669]; exact (Valuation.ne_zero_iff _).2 (eva_108 _)
  have hAN : S.wei_121 (u 0) ≤ n746359 S.wei_121 u := by rw [← h_ne_zero_29]; exact h_loc_23187.le
  have hV1 : S.wei_121 ((u ∘ σ) 1) ≤ n746359 S.wei_121 u := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.wei_121 ((u ∘ σ) i)) (Finset.mem_univ 1)
  have hx1 : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (eva_108 _) (eva_108 _)
  have hx0 : (u ∘ σ) 0 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (eva_108 _) (eva_108 _)
  have c1 : ((u ∘ σ) ∘ Equiv.swap 0 2) 1 = (u ∘ σ) 1 := by
    simp [swap_apply_of_ne_of_ne]
  have c2 : ((u ∘ σ) ∘ Equiv.swap 0 2) 2 = (u ∘ σ) 0 := by simp
  have curve_point_vanishing_of_fiber_hypotheses : ((u ∘ σ) ∘ Equiv.swap 0 2) 3 = (u ∘ σ) 3 := by
    simp [swap_apply_of_ne_of_ne]
  have h_loc_12741 : ∀ δ qq : F → F, transfer_derivation_bounds D δ qq ((u ∘ σ) ∘ Equiv.swap 0 2) =
      gram_form_eq_quadratic_of_sum D δ qq (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3)) := by
    intro δ qq
    simp only [transfer_derivation_bounds]
    rw [c1, c2, curve_point_vanishing_of_fiber_hypotheses, neg_div, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB tan_101 hq d (-((u ∘ σ) 1 / (u ∘ σ) 3))
    (-((u ∘ σ) 0 / (u ∘ σ) 3)) (neg_ne_zero.2 hx1) (neg_ne_zero.2 hx0)
  have log_height_le_of_size_bound := size_neg_neg_le_max D S.wei_121 S.δ0 S.mul_vec_projection _ _ hx1 hx0
  rw [h_loc_12741, h_loc_12741]
  have e : ∀ X Y C : F,
      ((u ∘ σ) 0 * X / (u ∘ σ) 2 ^ 2 + C) - ((u ∘ σ) 0 * Y / (u ∘ σ) 2 ^ 2 + C)
      = (u ∘ σ) 0 * (-(Y - X)) / (u ∘ σ) 2 ^ 2 := by intros; ring
  rw [e]
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101).2.1 σ).symm
  have bounded_specialize_integer_variables := not_finite_condition_comp_perm_1 D S.wei_121 u eva_108 σ hσ hz
  rw [h_loc_4634]
  unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
  simp only [bounded_specialize_integer_variables, ↓reduceDIte]
  have height_bound_prod : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hP : S.wei_121 (∏ i, u i) = S.wei_121 (u 0) * S.wei_121 ((u ∘ σ) 1) * n746359 S.wei_121 u * n746359 S.wei_121 u := by
    rw [height_bound_prod, map_prod]
    simp only [Fin.prod_univ_four]
    rw [h_ne_zero_29, h2', h_loc_24669]
  have hjk : jacobian_matrix_identity D S.wei_121 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) = S.wei_121 (∏ i, u i) *
      S.wei_121 (sec_103 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 /
      n746359 S.wei_121 u ^ 4 := by
    unfold jacobian_matrix_identity
    have hp2 : ∏ i, ((u ∘ σ) ∘ Equiv.swap 0 2) i = ∏ i, u i :=
      (Equiv.prod_comp _ _).trans (Equiv.prod_comp _ _)
    rw [hp2, quad_norm_perm, hN, map_mul, map_pow, c1, c2, curve_point_vanishing_of_fiber_hypotheses]
  have h_loc_4609 : pp D S.wei_121 (u ∘ σ) 1 3 = S.wei_121 ((u ∘ σ) 1) * n746359 S.wei_121 u *
      S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / n746359 S.wei_121 u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h_loc_24669, hN]
  have h_loc_7329 : pp D S.wei_121 (u ∘ σ) 0 3 = S.wei_121 (u 0) * n746359 S.wei_121 u *
      S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / n746359 S.wei_121 u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h_loc_24669, hN, h_ne_zero_29]
  unfold exists_fixed_tripotent_of_idempotent
  simp only [map_pow, map_mul, map_div₀, Valuation.map_neg]
  rw [h_ne_zero_29, h2']
  set M := max (w_arith.LevelSeven_1.f670928 D S.wei_121 (u ∘ σ))
    (Finset.univ.sup fun k => jacobian_matrix_identity D S.wei_121 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) with hM
  set A := S.wei_121 (u 0) with hA'
  set N := n746359 S.wei_121 u with hN'
  set P := S.wei_121 (∏ i, u i) with hP'
  set s := size D S.wei_121 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3))
    with hs'
  set half_support_integral := S.wei_121 ((u ∘ σ) 1) with hV1'
  have h_le_1119 : (0 : Γ) < N := zero_lt_iff.2 lie_103
  have h_le_4721 : A / N ≤ 1 := (div_le_one₀ h_le_1119).2 hAN
  have h_le_8321 : half_support_integral / N ≤ 1 := (div_le_one₀ h_le_1119).2 hV1
  have hK : P * A ^ 3 * s ^ 7 / N ^ 7 ≤ M := by
    rcases le_max_iff.1 log_height_le_of_size_bound with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.wei_121 (sec_103 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7
            / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (P * S.wei_121 (sec_103 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4)
            * (A / N) ^ 3 := by field_simp
        _ ≤ P * S.wei_121 (sec_103 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h_le_4721)
        _ = jacobian_matrix_identity D S.wei_121 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) := hjk.symm
        _ ≤ M := le_max_of_le_right (Finset.le_sup
            (f := fun k => jacobian_matrix_identity D S.wei_121 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
    rcases le_max_iff.1 hs with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (half_support_integral * N * S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2) * (A / N) ^ 4 := by
            rw [hP]; field_simp
        _ ≤ half_support_integral * N * S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h_le_4721)
        _ = pp D S.wei_121 (u ∘ σ) 1 3 := h_loc_4609.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 (u ∘ σ) c.1 c.2) (Finset.mem_univ (1, 3)))
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (A * N * S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2) *
            ((A / N) ^ 3 * (half_support_integral / N)) := by
            rw [hP]; field_simp
        _ ≤ A * N * S.wei_121 (exists_integral_adjoint_separator D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le h_le_4721) h_le_8321)
        _ = pp D S.wei_121 (u ∘ σ) 0 3 := h_loc_7329.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 (u ∘ σ) c.1 c.2) (Finset.mem_univ (0, 3)))
  calc (P ^ 2 * (A * S.wei_121 (gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3)) - gram_form_eq_quadratic_of_sum D S.δ0 q0 (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3))) / N ^ 2) ^ 7 / A) ^ 7
      ≤ (P ^ 2 * (A * (S.wei_121 2 * s ^ 2) / N ^ 2) ^ 7 / A) ^ 7 := by
            gcongr; all_goals exact zero_le
    _ = (S.wei_121 2 ^ 7 * (P * A ^ 3 * s ^ 7 / N ^ 7) ^ 2) ^ 7 := by
        congr 1; field_simp
    _ ≤ (S.wei_121 2 ^ 7 * M ^ 2) ^ 7 := by gcongr
    _ = S.wei_121 2 ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem quadruple_max_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (π : Perm (Fin 4)) : n746359 w (a ∘ π) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem pair_value_permute {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) (i j : Fin 4) :
    w_arith.LevelSeven_1.pp D w (a ∘ π) i j = w_arith.LevelSeven_1.pp D w a (π i) (π j) := by
  unfold w_arith.LevelSeven_1.pp
  rw [quadruple_max_comp_perm]
  rfl

theorem derivation_height_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (a ∘ π) = w_arith.LevelSeven_1.f670928 D w a := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_value_permute]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have e : w_arith.LevelSeven_1.pp D w a c.1 c.2 =
        w_arith.LevelSeven_1.pp D w (a ∘ π) (π.symm c.1) (π.symm c.2) := by
      rw [pair_value_permute, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))

theorem log_deriv_inv_of_ne {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem log_deriv_neg_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem pp_symmetric_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w_arith.LevelSeven_1.pp D w a i j = w_arith.LevelSeven_1.pp D w a j i := by
  unfold w_arith.LevelSeven_1.pp
  have e : a j / a i = (a i / a j)⁻¹ := (inv_div _ _).symm
  rw [e, log_deriv_inv_of_ne D _ (div_ne_zero (ha i) (ha j)), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem fiber_relations_comp_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {a : Fin 4 → F} (h : w_arith.LevelSeven_1.Com_101 D a) (π : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (a ∘ π) :=
  ⟨by rw [← h.eq]; exact Equiv.sum_comp π a, fun i => h.ne _,
    fun i j hij => h.off _ _ (π.injective.ne hij),
    by obtain ⟨i, j, hij⟩ := h.mat_109; exact ⟨π.symm i, π.symm j, by simpa using hij⟩⟩

theorem exists_pairing_below_threshold (P : Fin 4 → Fin 4 → Γ) (hP : ∀ i j, P i j = P j i)
    (ρ : Perm (Fin 4)) (h0 : ρ 0 = 0) (E : Γ) (h : max (P (ρ 0) (ρ 1)) (P (ρ 2) (ρ 3)) < E) :
    max (P 0 1) (P 2 3) < E ∨ max (P 2 0) (P 1 3) < E ∨ max (P 0 3) (P 2 1) < E := by
  have d1 : ρ 1 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d2 : ρ 2 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d3 : ρ 3 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have hypersurface_presentation_fst_snd : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have h_loc_2434 : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
  have h_loc_10939 : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
  rw [h0, max_lt_iff] at h
  obtain ⟨ha, hb⟩ := h
  simp only [max_lt_iff]
  generalize ρ 1 = x at *
  generalize ρ 2 = y at *
  generalize ρ 3 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [hP 1 0, hP 2 0, hP 3 2, hP 3 1, hP 2 1]

theorem operator_zero_and_unit_bounds_1 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub,
      Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h0, h1, ?_⟩
  have h := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one, zero_sub,
    Nat.cast_ofNat] at h
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact h

theorem valuation_operator_neg_add_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) (a : F) : w (δ (-a) + δ a) ≤ w 2 * w a := by
  have hm := (operator_zero_and_unit_bounds_1 hδ).2.2
  have h : w (δ (-a) + δ a - a * δ (-1)) ≤ w 2 * w a := by
    have h' := hδ.mul (-1) a
    simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul, sub_neg_eq_add,
      Nat.cast_ofNat] at h'
    exact h'
  have e : δ (-a) + δ a = (δ (-a) + δ a - a * δ (-1)) + a * δ (-1) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_le_mul_left hm _

theorem inverse_product_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) (a : F) (ha : a ≠ 0) : w (a⁻¹ * δ a + a * δ a⁻¹) ≤ w 2 := by
  have h1 := (operator_zero_and_unit_bounds_1 hδ).2.1
  have hw : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have h : w (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) ≤ w 2 := by
    have h' := hδ.mul a⁻¹ a
    simp only [inv_mul_cancel₀ ha, map_inv₀, inv_mul_cancel₀ hw, mul_one, Nat.cast_ofNat] at h'
    exact h'
  have e : a⁻¹ * δ a + a * δ a⁻¹ = δ 1 - (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 h)

theorem quotient_rule_error_le_1 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) (a b : F) (ha : a ≠ 0) :
    w (δ b - b / a * δ a - a * δ (b / a)) ≤ w 2 * w b := by
  have h' := hδ.mul (b / a) a
  rw [← Valuation.map_mul, div_mul_cancel₀ b ha] at h'
  simp only [Nat.cast_ofNat] at h'
  exact h'

theorem factor_skew_symmetric {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  unfold sec_103 symbol
  ring

theorem factor_neg_neg_sub_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (sec_103 D δ (-a) (-b) - sec_103 D δ a b) ≤ max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b)) := by
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 : w ((δ (-a) + δ a) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwa)]; exact valuation_operator_neg_add_le hδ a
  have e2 : w ((δ (-b) + δ b) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact valuation_operator_neg_add_le hδ b
  have key : sec_103 D δ (-a) (-b) - sec_103 D δ a b =
      ((δ (-b) + δ b) / b * exists_integral_adjoint_separator D a - (δ (-a) + δ a) / a * exists_integral_adjoint_separator D b) / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    simp only [map_neg]
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e1 (le_max_right _ _)

theorem factor_inv_div_add_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (sec_103 D δ a⁻¹ (b / a) + sec_103 D δ a b) ≤ max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b)) := by
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 := inverse_product_error_le hδ a ha
  have e2 : w ((δ b - b / a * δ a - a * δ (b / a)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact quotient_rule_error_le_1 hδ a b ha
  have key : sec_103 D δ a⁻¹ (b / a) + sec_103 D δ a b =
      ((a⁻¹ * δ a + a * δ a⁻¹) * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D a) -
        (δ b - b / a * δ a - a * δ (b / a)) / b * exists_integral_adjoint_separator D a) / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [Derivation.leibniz_inv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    generalize δ (b / a) = t1
    generalize δ a⁻¹ = t2
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' e1 ((Valuation.map_sub _ _ _).trans (max_comm _ _).le)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)

theorem div_right_mono_1 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem valuation_mul_div_sq_eq {F : Type} [Field F] (w : Valuation F Γ) (a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) : w (a1 * a3 * Z) / w a2 ^ 2 = w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a1 * a3 * Z / a2 ^ 2 = a1 / a2 * (a3 / a2) * Z by
    ring, map_mul, map_mul, map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem normalized_product_eq_ratio_product {F : Type} [Field F] (w : Valuation F Γ) (a0 a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    w (a0 * a1 * a2 * a3 * Z) / w a2 ^ 4 = w (a0 / a2) * w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a0 * a1 * a2 * a3 * Z / a2 ^ 4 =
    a0 / a2 * (a1 / a2) * (a3 / a2) * Z by field_simp, map_mul, map_mul, map_mul,
    map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem quad_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (a0 a1 a2 a3 : F)
    (hb : ∏ i, b i = a0 * a1 * a2 * a3) (hn : n746359 w b = w a2) (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    jacobian_matrix_identity D w δ b = w (a0 / a2) * w (a1 / a2) * w (sec_103 D δ (b 1 / b 3) (b 2 / b 3)) ^ 7 := by
  unfold jacobian_matrix_identity
  rw [hb, hn, normalized_product_eq_ratio_product w _ _ _ _ _ h2 h32, map_pow]

theorem swap_blocks_eq_comp_perm {F : Type} (b : Fin 4 → F) :
    exi_116 b = b ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) := by
  funext k
  fin_cases k <;> rfl

theorem scaled_pair_power_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) :
    ((w (a 0 + a 1) / n746359 w a) ^ 7 * w_arith.LevelSeven_1.f670928 D w a ^ 2 / scaled_from_cols_weight_le w a ^ 5) ^ 7 ≤
      w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ a ∧ w_arith.LevelSeven_1.valuation_threshold_1 D w δ a ^ 14 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ a := by
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  exact ⟨le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem max_bound_of_power_estimates (tendsto_inv_pow_at_top_zero r1 μ β E A B local_section_transform J R : Γ) (hμ : μ ≠ 0)
    (h0 : tendsto_inv_pow_at_top_zero ≤ 1) (h1 : r1 ≤ 1) (h_loc_8449 : tendsto_inv_pow_at_top_zero ≤ μ) (h_le_4626 : r1 ≤ μ) (hβ : μ ≤ β)
    (hA : r1 * A ^ 7 ≤ E) (hB : tendsto_inv_pow_at_top_zero * B ^ 7 ≤ E) (blo_104 : J ≤ max local_section_transform (max A B))
    (hR1 : (β ^ 7 * E ^ 2 / μ ^ 5) ^ 7 ≤ R) (h_le_389 : (tendsto_inv_pow_at_top_zero * r1 * local_section_transform ^ 7) ^ 14 ≤ R) :
    (tendsto_inv_pow_at_top_zero ^ 8 * r1 ^ 2 * max J (max A B) ^ 14) ^ 7 ≤ R := by
  have hp : ∀ x : Γ, (x ^ 7) ^ 2 = x ^ 14 := fun x => by rw [← pow_mul]
  have h_loc_9582 : tendsto_inv_pow_at_top_zero ^ 8 ≤ tendsto_inv_pow_at_top_zero ^ 2 := by
    rw [show tendsto_inv_pow_at_top_zero ^ 8 = tendsto_inv_pow_at_top_zero ^ 2 * tendsto_inv_pow_at_top_zero ^ 6 by rw [← pow_add]]
    exact mul_le_of_le_one_right' (pow_le_one' h0 6)
  have int_109 : max J (max A B) ≤ max local_section_transform (max A B) := max_le blo_104 (le_max_right _ _)
  have h_loc_24055 : μ ^ 2 * E ^ 2 ≤ β ^ 7 * E ^ 2 / μ ^ 5 := by
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hμ)), mul_right_comm, ← pow_add]
    exact mul_le_mul_left (pow_le_pow_left' hβ 7) _
  have key : tendsto_inv_pow_at_top_zero ^ 8 * r1 ^ 2 * max J (max A B) ^ 14 ≤
      max (β ^ 7 * E ^ 2 / μ ^ 5) ((tendsto_inv_pow_at_top_zero * r1 * local_section_transform ^ 7) ^ 2) := by
    refine (mul_le_mul_right (pow_le_pow_left' int_109 14) _).trans ?_
    rcases max_choice local_section_transform (max A B) with h | h <;> rw [h]
    · refine le_max_of_le_right ?_
      rw [mul_pow, mul_pow, hp]
      exact mul_le_mul_left (mul_le_mul_left h_loc_9582 _) _
    · refine le_max_of_le_left (le_trans ?_ h_loc_24055)
      rcases max_choice A B with h' | h' <;> rw [h']
      · calc tendsto_inv_pow_at_top_zero ^ 8 * r1 ^ 2 * A ^ 14 = tendsto_inv_pow_at_top_zero ^ 8 * (r1 * A ^ 7) ^ 2 := by
              rw [mul_assoc, mul_pow, hp]
          _ ≤ μ ^ 2 * E ^ 2 :=
              mul_le_mul' (h_loc_9582.trans (pow_le_pow_left' h_loc_8449 2)) (pow_le_pow_left' hA 2)
      · calc tendsto_inv_pow_at_top_zero ^ 8 * r1 ^ 2 * B ^ 14 = (tendsto_inv_pow_at_top_zero ^ 6 * r1 ^ 2) * (tendsto_inv_pow_at_top_zero * B ^ 7) ^ 2 := by
              rw [mul_pow, hp, show tendsto_inv_pow_at_top_zero ^ 8 = tendsto_inv_pow_at_top_zero ^ 6 * tendsto_inv_pow_at_top_zero ^ 2 by rw [← pow_add]]; ac_rfl
          _ ≤ μ ^ 2 * E ^ 2 := by
              refine mul_le_mul' ?_ (pow_le_pow_left' hB 2)
              exact (mul_le_of_le_one_left' (pow_le_one' h0 6)).trans (pow_le_pow_left' h_le_4626 2)
  rcases max_choice (β ^ 7 * E ^ 2 / μ ^ 5) ((tendsto_inv_pow_at_top_zero * r1 * local_section_transform ^ 7) ^ 2) with h | h <;> rw [h] at key
  · exact (pow_le_pow_left' key 7).trans hR1
  · calc _ ≤ ((tendsto_inv_pow_at_top_zero * r1 * local_section_transform ^ 7) ^ 2) ^ 7 := pow_le_pow_left' key 7
      _ = (tendsto_inv_pow_at_top_zero * r1 * local_section_transform ^ 7) ^ 14 := by rw [← pow_mul]
      _ ≤ R := h_le_389

theorem dominant_third_entry_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v a : Fin 4 → F) (R local_section_transform J : Γ)
    (wed_100 : ∀ i, v i ≠ 0) (h_loc_18405 : w (v 0) ≤ w (v 2)) (h_loc_17953 : w (v 1) ≤ w (v 2))
    (h_loc_12458 : w (v 3) = w (v 2)) (hna : n746359 w a = w (v 2))
    (hep : w_arith.LevelSeven_1.f670928 D w a = w_arith.LevelSeven_1.f670928 D w v) (h_loc_21909 : n746359 w v = w (v 2))
    (hm0 : w (v 0) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hm1 : w (v 1) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hbe : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≤ w (a 0 + a 1))
    (hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ a = w (v 0 / v 2) * w (v 1 / v 2) * local_section_transform ^ 7)
    (blo_104 : J ≤ max local_section_transform (max (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 0 / v 3)))))
    (hR : R = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ a) :
    (w (v 0 / v 2) ^ 8 * w (v 1 / v 2) ^ 2 *
      max J (max (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 0 / v 3)))) ^ 14) ^ 7 ≤ R := by
  have hnz : w (v 2) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100 2)
  have h_le_8158 : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≠ 0 := by
    intro h; rw [h] at hm0
    exact (Valuation.ne_zero_iff w).2 (wed_100 0) (le_antisymm hm0 zero_le)
  have aev_102 : scaled_from_cols_weight_le w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / w (v 2) := by
    rw [scaled_from_cols_weight_le, hna]
  have hr0 : w (v 0 / v 2) = w (v 0) / w (v 2) := map_div₀ _ _ _
  have hr1 : w (v 1 / v 2) = w (v 1) / w (v 2) := map_div₀ _ _ _
  have h_loc_23281 : w_arith.LevelSeven_1.pp D w v 1 3 = w (v 1 / v 2) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 := by
    unfold w_arith.LevelSeven_1.pp; rw [h_loc_21909, valuation_mul_div_sq_eq w _ _ _ _ (wed_100 2) h_loc_12458, map_pow]
  have h_loc_20962 : w_arith.LevelSeven_1.pp D w v 0 3 = w (v 0 / v 2) * w (exists_integral_adjoint_separator D (v 0 / v 3)) ^ 7 := by
    unfold w_arith.LevelSeven_1.pp; rw [h_loc_21909, valuation_mul_div_sq_eq w _ _ _ _ (wed_100 2) h_loc_12458, map_pow]
  have hE : ∀ i j, w_arith.LevelSeven_1.pp D w v i j ≤ w_arith.LevelSeven_1.f670928 D w a := fun i j => by
    rw [hep]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hz := scaled_pair_power_le D w δ a
  refine max_bound_of_power_estimates _ _ (scaled_from_cols_weight_le w a) (w (a 0 + a 1) / n746359 w a) (w_arith.LevelSeven_1.f670928 D w a) _ _ local_section_transform J R
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ blo_104 ?_ ?_
  · rw [aev_102]; exact div_ne_zero h_le_8158 hnz
  · rw [hr0, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact h_loc_18405
  · rw [hr1, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact h_loc_17953
  · rw [hr0, aev_102]; exact div_right_mono_1 hm0
  · rw [hr1, aev_102]; exact div_right_mono_1 hm1
  · rw [aev_102, hna]; exact div_right_mono_1 hbe
  · rw [← h_loc_23281]; exact hE 1 3
  · rw [← h_loc_20962]; exact hE 0 3
  · rw [hR]; exact hz.1
  · rw [hR, ← hjs]; exact hz.2

theorem directional_power_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < n746359 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ))
    (h_loc_21736 : (∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h_loc_23187 : S.wei_121 ((u ∘ σ) 0) < n746359 S.wei_121 (u ∘ σ)) (h2' : S.wei_121 ((u ∘ σ) 2) = n746359 S.wei_121 (u ∘ σ)) (h_loc_24669 : S.wei_121 ((u ∘ σ) 3) = n746359 S.wei_121 (u ∘ σ))
    (hz : exists_transformed_value_lt_threshold D S.wei_121 u) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u (((u ∘ σ) 0 * transfer_derivation_bounds D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * transfer_derivation_bounds D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have eval2_smul_of_is_homogeneous : S.wei_121 2 < 1 := by simpa using S.small
  have wed_100 : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) := fiber_relations_comp_perm_1 hu σ
  have h_loc_4445 := (hS K F D u hu S.wei_121 S.δ0 q0 eval2_smul_of_is_homogeneous S.mul_vec_projection tan_101).2.1
  have h_loc_15017 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := h_loc_4445 σ
  have h_loc_4634 : ∀ τ : Perm (Fin 4), arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 ((u ∘ σ) ∘ τ) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u :=
    fun τ => h_loc_4445 (τ.trans σ)
  have h_loc_22837 : w_arith.LevelSeven_1.f670928 D S.wei_121 u = w_arith.LevelSeven_1.f670928 D S.wei_121 (u ∘ σ) :=
    (derivation_height_comp_perm D S.wei_121 u σ).symm
  have height_bound_prod : ∏ i, u i = (u ∘ σ) 0 * (u ∘ σ) 1 * (u ∘ σ) 2 * (u ∘ σ) 3 := by
    rw [← Equiv.prod_comp σ u]; exact Fin.prod_univ_four _
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  obtain ⟨i, hi⟩ := hz
  have h_loc_12630 : mul_eq_map_inv_of_inv_eq i u = (u ∘ σ) ∘ ⇑((Equiv.swap 1 i.succ).trans σ.symm) := by
    funext x; simp [mul_eq_map_inv_of_inv_eq]
  rw [h_loc_12630, h_loc_22837] at hi
  unfold w_arith.LevelSeven_1.o153732 at hi
  simp only [pair_value_permute D S.wei_121 (u ∘ σ) ((Equiv.swap 1 i.succ).trans σ.symm)] at hi
  have h_lt_505 : ((Equiv.swap 1 i.succ).trans σ.symm) 0 = 0 := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm,
      Equiv.symm_apply_eq, hσ]
  have hcases := exists_pairing_below_threshold (w_arith.LevelSeven_1.pp D S.wei_121 (u ∘ σ))
    (pp_symmetric_1 D S.wei_121 (u ∘ σ) wed_100.ne) _ h_lt_505 _ hi
  clear hi h_loc_12630 h_lt_505
  generalize u ∘ σ = v at *
  have eva_108 := wed_100.ne
  have h_loc_7101 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 two_ne_zero
  have h_loc_21909 : n746359 S.wei_121 v = S.wei_121 (v 2) := h2'.symm
  have h_loc_12458 : S.wei_121 (v 3) = S.wei_121 (v 2) := h_loc_24669.trans h2'.symm
  have hnz : S.wei_121 (v 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (eva_108 2)
  have hle : ∀ k, S.wei_121 (v k) ≤ S.wei_121 (v 2) := fun k => by
    rw [← h_loc_21909]; exact Finset.le_sup (f := fun i => S.wei_121 (v i)) (Finset.mem_univ k)
  have hx0 : S.wei_121 (v 0) < S.wei_121 (v 2) := by rw [← h_loc_21909]; exact h_loc_23187
  have s1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hhf : ∀ δ qq, transfer_derivation_bounds D δ qq (v ∘ Equiv.swap 0 2) =
      gram_form_eq_quadratic_of_sum D δ qq (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ qq; simp only [transfer_derivation_bounds, Function.comp_apply, s1, s2, mul_vec_eq_zero_of_det_ne_zero, neg_div]
  have h_ne_zero_149 : v 1 / v 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_ne_zero_796 : v 0 / v 3 ≠ 0 := div_ne_zero (eva_108 0) (eva_108 3)
  have h_loc_1570 := hA.2.2.2 K F D u hu S q0 q hB tan_101 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.2 h_ne_zero_149) (neg_ne_zero.2 h_ne_zero_796)
  rw [hhf, hhf]
  generalize gram_form_eq_quadratic_of_sum D S.δ0 q0 (-(v 1 / v 3)) (-(v 0 / v 3)) = H0 at h_loc_1570 ⊢
  generalize gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-(v 1 / v 3)) (-(v 0 / v 3)) = centralizes_rational_vector at h_loc_1570 ⊢
  generalize exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2 = c
  have log_height_le_of_size_bound : size D S.wei_121 S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      max (S.wei_121 (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 3)))) := by
    simp only [size, log_deriv_neg_7]
  have hY : S.wei_121 (H0 - centralizes_rational_vector) ≤ S.wei_121 2 * (max (S.wei_121 (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 3))))) ^ 2 := by
    rw [Valuation.map_sub_swap, ← log_height_le_of_size_bound]; exact h_loc_1570
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = max (S.wei_121 (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 3)))) := ⟨_, rfl⟩
  rw [← int_109] at hY
  have hX : (∏ i, u i) ^ 2 * ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * centralizes_rational_vector / v 2 ^ 2 + c)) ^ 7 / u 0 =
      (v 0 / v 2) ^ 8 * (v 1 / v 2) ^ 2 * (v 3 / v 2) ^ 2 * (H0 - centralizes_rational_vector) ^ 7 := by
    have := eva_108 0; have := eva_108 1; have := eva_108 2; have := eva_108 3
    rw [height_bound_prod, hu0, show (v 0 * H0 / v 2 ^ 2 + c) - (v 0 * centralizes_rational_vector / v 2 ^ 2 + c) =
      v 0 * (H0 - centralizes_rational_vector) / v 2 ^ 2 by ring]
    field_simp
  have h_loc_5704 : S.wei_121 (v 3 / v 2) = 1 := by rw [map_div₀, h_loc_12458, div_self hnz]
  have h_loc_6260 : exists_fixed_tripotent_of_idempotent S.wei_121 u ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * centralizes_rational_vector / v 2 ^ 2 + c)) ≤
      S.wei_121 2 ^ 49 * (S.wei_121 (v 0 / v 2) ^ 8 * S.wei_121 (v 1 / v 2) ^ 2 * Z ^ 14) ^ 7 := by
    unfold exists_fixed_tripotent_of_idempotent
    rw [hX, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h_loc_5704, one_pow,
      mul_one]
    calc _ ≤ (S.wei_121 (v 0 / v 2) ^ 8 * S.wei_121 (v 1 / v 2) ^ 2 * (S.wei_121 2 * Z ^ 2) ^ 7) ^ 7 := by
          gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]; ac_rfl
  refine h_loc_6260.trans (mul_le_mul_right ?_ _)
  rw [int_109]
  have h_lt_161 : S.wei_121 (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
      max (S.wei_121 (sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3)))
        (max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 3)))) := by
    have e := factor_neg_neg_sub_le D S.mul_vec_projection (v 1 / v 3) (v 0 / v 3) h_ne_zero_149 h_ne_zero_796 h_loc_7101
    rw [show sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) - sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3)) +
        sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
  rcases hcases with hc | hc | hc
  ·
    have h_loc_25078 : ¬ w_arith.LevelSeven_1.SquareCornerBounds D S.wei_121 v := by
      have h := h_loc_21736 0
      rwa [show mul_eq_map_inv_of_inv_eq 0 v = v by funext x; simp [mul_eq_map_inv_of_inv_eq]] at h
    have hnn : w_arith.LevelSeven_1.o153732 D S.wei_121 v < w_arith.LevelSeven_1.f670928 D S.wei_121 v := hc
    have hR := (hS K F D v wed_100 S.wei_121 S.δ0 q0 eval2_smul_of_is_homogeneous S.mul_vec_projection tan_101).2.2 hnn
    have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D S.wei_121 S.δ0 v = S.wei_121 (v 0 / v 2) * S.wei_121 (v 1 / v 2) *
        S.wei_121 (sec_103 D S.δ0 (v 3 / v 1) (v 0 / v 1)) ^ 7 := by
      rw [w_arith.LevelSeven_1.valuation_threshold_1, if_neg h_loc_25078, if_neg (ne_of_lt h_loc_23187),
        quad_product_estimate D S.wei_121 S.δ0 (exi_116 v) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (eva_108 2) h_loc_12458]
      · rfl
      · rw [Fin.prod_univ_four]; show v 2 * v 3 * v 0 * v 1 = _; ring
      · rw [swap_blocks_eq_comp_perm, quadruple_max_comp_perm, h_loc_21909]
    have blo_104 : S.wei_121 (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.wei_121 (sec_103 D S.δ0 (v 3 / v 1) (v 0 / v 1)))
          (max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 3)))) := by
      have e := factor_inv_div_add_le D S.mul_vec_projection (v 1 / v 3) (v 0 / v 3) h_ne_zero_149 h_ne_zero_796 h_loc_7101
      have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
      have e2 : v 0 / v 3 / (v 1 / v 3) = v 0 / v 1 := by
        rw [div_div_div_cancel_right₀ (eva_108 3)]
      rw [e1, e2] at e
      refine h_lt_161.trans (max_le ?_ (le_max_right _ _))
      rw [show sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3) =
        (sec_103 D S.δ0 (v 3 / v 1) (v 0 / v 1) + sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3)) -
          sec_103 D S.δ0 (v 3 / v 1) (v 0 / v 1) by ring]
      refine (Valuation.map_sub _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
    have hbe : min (max (S.wei_121 (v 0)) (S.wei_121 (v 1))) (max (S.wei_121 (v 2)) (S.wei_121 (v 3))) ≤
        S.wei_121 (v 0 + v 1) := by
      refine (min_le_left _ _).trans ?_
      have hN : ¬ (S.wei_121 (v 0 + v 1) < S.wei_121 (v 1) ∧ S.wei_121 (v 0 + v 1) < S.wei_121 (v 3)) :=
        fun h => h_loc_25078 (by unfold w_arith.LevelSeven_1.SquareCornerBounds; exact ⟨hnn, h⟩)
      rcases not_and_or.1 hN with h | h
      · rw [not_lt] at h
        refine max_le ?_ h
        have e : v 0 = (v 0 + v 1) - v 1 := by ring
        exact (congrArg S.wei_121 e).trans_le ((Valuation.map_sub _ _ _).trans (max_le le_rfl h))
      · rw [not_lt, h_loc_12458] at h
        exact max_le ((hle 0).trans h) ((hle 1).trans h)
    rw [← h_loc_15017, hR]
    exact dominant_third_entry_estimate D S.wei_121 S.δ0 v v _ _ _ eva_108 hx0.le (hle 1) h_loc_12458 h_loc_21909 rfl h_loc_21909
      (le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _)))
      (le_min (le_max_right _ _) ((hle 1).trans (le_max_left _ _))) hbe hjs blo_104 rfl
  ·
    obtain ⟨τ, t0, t1, t2, matrix_submodule_bound_combined⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 3 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 2 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 0 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 1 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 3 := by simp [matrix_submodule_bound_combined]
    have hnn : w_arith.LevelSeven_1.o153732 D S.wei_121 (v ∘ τ) < w_arith.LevelSeven_1.f670928 D S.wei_121 (v ∘ τ) := by
      unfold w_arith.LevelSeven_1.o153732
      rw [pair_value_permute, pair_value_permute, derivation_height_comp_perm, t0, t1, t2, matrix_submodule_bound_combined]; exact hc
    have hR := (hS K F D (v ∘ τ) (fiber_relations_comp_perm_1 wed_100 τ) S.wei_121 S.δ0 q0 eval2_smul_of_is_homogeneous S.mul_vec_projection tan_101).2.2 hnn
    have hsum : S.wei_121 ((v ∘ τ) 0 + (v ∘ τ) 1) = S.wei_121 (v 2) := by
      rw [a0, a1]; exact Valuation.map_add_eq_of_lt_left S.wei_121 hx0
    have h_loc_25078 : ¬ w_arith.LevelSeven_1.SquareCornerBounds D S.wei_121 (v ∘ τ) := by
      intro hN
      unfold w_arith.LevelSeven_1.SquareCornerBounds at hN
      have h := hN.2.1
      rw [hsum, a1] at h
      exact absurd h (not_lt.2 hx0.le)
    have hna : n746359 S.wei_121 (v ∘ τ) = S.wei_121 (v 2) := by rw [quadruple_max_comp_perm, h_loc_21909]
    have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D S.wei_121 S.δ0 (v ∘ τ) = S.wei_121 (v 0 / v 2) * S.wei_121 (v 1 / v 2) *
        S.wei_121 (sec_103 D S.δ0 (v 0 / v 3) (v 1 / v 3)) ^ 7 := by
      rw [w_arith.LevelSeven_1.valuation_threshold_1, if_neg h_loc_25078, if_pos (by rw [a0, hna]),
        quad_product_estimate D S.wei_121 S.δ0 (v ∘ τ) (v 0) (v 1) (v 2) (v 3) ?_ hna (eva_108 2) h_loc_12458, a1, a2, a3]
      rw [show ∏ i, (v ∘ τ) i = ∏ i, v (τ i) from rfl, Equiv.prod_comp τ v, Fin.prod_univ_four]
    have blo_104 : S.wei_121 (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.wei_121 (sec_103 D S.δ0 (v 0 / v 3) (v 1 / v 3)))
          (max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 3)))) := by
      rwa [factor_skew_symmetric D S.δ0 (v 0 / v 3), Valuation.map_neg]
    rw [← h_loc_4634 τ, hR]
    refine dominant_third_entry_estimate D S.wei_121 S.δ0 v (v ∘ τ) _ _ _ eva_108 hx0.le (hle 1) h_loc_12458 hna
      (derivation_height_comp_perm D S.wei_121 v τ) h_loc_21909 ?_ ?_ ?_ hjs blo_104 rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_right _ _) ((hle 0).trans (h_loc_12458 ▸ le_max_right _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (le_max_left _ _)) (le_max_left _ _)
    · rw [hsum, a0, a1]
      exact (min_le_left _ _).trans (max_le le_rfl (hle 0))
  ·
    obtain ⟨τ, t0, t1, t2, matrix_submodule_bound_combined⟩ : ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 :=
      ⟨Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 0 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 3 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 2 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 1 := by simp [matrix_submodule_bound_combined]
    have hnn : w_arith.LevelSeven_1.o153732 D S.wei_121 (v ∘ τ) < w_arith.LevelSeven_1.f670928 D S.wei_121 (v ∘ τ) := by
      unfold w_arith.LevelSeven_1.o153732
      rw [pair_value_permute, pair_value_permute, derivation_height_comp_perm, t0, t1, t2, matrix_submodule_bound_combined]; exact hc
    have hR := (hS K F D (v ∘ τ) (fiber_relations_comp_perm_1 wed_100 τ) S.wei_121 S.δ0 q0 eval2_smul_of_is_homogeneous S.mul_vec_projection tan_101).2.2 hnn
    have hsum : S.wei_121 ((v ∘ τ) 0 + (v ∘ τ) 1) = S.wei_121 (v 2) := by
      rw [a0, a1, Valuation.map_add_eq_of_lt_right S.wei_121
        (show S.wei_121 (v 0) < S.wei_121 (v 3) by rw [h_loc_12458]; exact hx0), h_loc_12458]
    have h_loc_25078 : ¬ w_arith.LevelSeven_1.SquareCornerBounds D S.wei_121 (v ∘ τ) := by
      intro hN
      unfold w_arith.LevelSeven_1.SquareCornerBounds at hN
      have h := hN.2.1
      rw [hsum, a1, h_loc_12458] at h
      exact lt_irrefl _ h
    have hna : n746359 S.wei_121 (v ∘ τ) = S.wei_121 (v 2) := by rw [quadruple_max_comp_perm, h_loc_21909]
    have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D S.wei_121 S.δ0 (v ∘ τ) = S.wei_121 (v 0 / v 2) * S.wei_121 (v 1 / v 2) *
        S.wei_121 (sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
      rw [w_arith.LevelSeven_1.valuation_threshold_1, if_neg h_loc_25078, if_neg (by rw [a0, hna]; exact ne_of_lt hx0),
        quad_product_estimate D S.wei_121 S.δ0 (exi_116 (v ∘ τ)) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (eva_108 2) h_loc_12458]
      · show _ * _ * S.wei_121 (sec_103 D S.δ0 ((v ∘ τ) 3 / (v ∘ τ) 1) ((v ∘ τ) 0 / (v ∘ τ) 1)) ^ 7 = _
        rw [a0, a1, a3]
      · rw [Fin.prod_univ_four]
        show (v ∘ τ) 2 * (v ∘ τ) 3 * (v ∘ τ) 0 * (v ∘ τ) 1 = _
        rw [a0, a1, a2, a3]; ring
      · rw [swap_blocks_eq_comp_perm, quadruple_max_comp_perm, hna]
    rw [← h_loc_4634 τ, hR]
    refine dominant_third_entry_estimate D S.wei_121 S.δ0 v (v ∘ τ) _ _ _ eva_108 hx0.le (hle 1) h_loc_12458 hna
      (derivation_height_comp_perm D S.wei_121 v τ) h_loc_21909 ?_ ?_ ?_ hjs (h_lt_161) rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (h_loc_12458 ▸ le_max_right _ _)) (le_max_right _ _)
    · rw [hsum, a0, a1, h_loc_12458]
      exact (min_le_left _ _).trans (max_le (hle 0) le_rfl)

theorem quad_sup_reindex {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem pair_weight_permute {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, quad_sup_reindex, Function.comp]

theorem pair_height_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ τ) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_weight_permute]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [pair_weight_permute] using this

theorem log_deriv_inverse_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
  by_cases hx : x = 0
  · simp [exists_integral_adjoint_separator, hx]
  · simp only [exists_integral_adjoint_separator, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pair_value_comm_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], log_deriv_inverse_2,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem complementary_indices_cases (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem finite_condition_of_reindex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    exists_transformed_value_lt_threshold D w (u ∘ τ) → exists_transformed_value_lt_threshold D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with h_loc_19799
  have hρ : mul_eq_map_inv_of_inv_eq i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [mul_eq_map_inv_of_inv_eq, ρ]
  have h_lt_505 : ρ 0 = 0 := by
    simp only [h_loc_19799, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have eva_108 : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := h_lt_505 ▸ eva_108 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, pair_height_perm_invariant] at hi
  have e1 : w_arith.LevelSeven_1.o153732 D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [w_arith.LevelSeven_1.o153732, pair_weight_permute, h_lt_505]
  have e2 : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : mul_eq_map_inv_of_inv_eq j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [w_arith.LevelSeven_1.o153732, pair_weight_permute, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have spe_100 : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq j u) = w_arith.LevelSeven_1.o153732 D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases complementary_indices_cases (ρ 1) (ρ 2) (ρ 3) h1 (h_lt_505 ▸ eva_108 2 0 (by decide))
      (h_lt_505 ▸ eva_108 3 0 (by decide)) (eva_108 1 2 (by decide)) (eva_108 1 3 (by decide))
      (eva_108 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, pair_value_comm_5 D w u (swap 1 (ρ 1) 3)]
  rw [spe_100]
  exact hi

theorem factor_neg_neg_le_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ (-x) (-y)) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have prime_bound_le : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, prime_bound_le, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with intertwine_transformed_operator
  have key : sec_103 D δ (-x) (-y) = sec_103 D δ x y + ((e2 / y) * exists_integral_adjoint_separator D x - (e1 / x) * exists_integral_adjoint_separator D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [intertwine_transformed_operator]; ring
    simp only [sec_103, symbol, exists_integral_adjoint_separator, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (exists_integral_adjoint_separator D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (exists_integral_adjoint_separator D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem fiber_relations_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (π : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ π) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp π u
  ne i := hu.ne (π i)
  off i j hij := hu.off (π i) (π j) (π.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem gram_form_comm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum sec_103 symbol
  ring

theorem section_factor_antisymm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  unfold sec_103 symbol
  ring

theorem integral_adjoint_separator_div_eq_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  simp only [exists_integral_adjoint_separator, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring

theorem gram_value_le_size_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    (g h : F) : w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hr : ∀ z : F, w (q z / z ^ 2) ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz' : 0 < w z ^ 2 := by
        have : w z ≠ 0 := by simpa using hz
        exact pow_pos (zero_lt_iff.mpr this) 2
      rw [Valuation.map_div, map_pow, div_le_iff₀ hz', one_mul]
      exact hq z
  have sj : w (sec_103 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sg : w (exists_integral_adjoint_separator D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have sh : w (exists_integral_adjoint_separator D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  have t1 : w (sec_103 D δ g h ^ 2) ≤ size D w δ g h ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le sj 2
  have t2 : ∀ a b : F, w (exists_integral_adjoint_separator D b) ≤ size D w δ g h →
      w (q a / a ^ 2 * exists_integral_adjoint_separator D b ^ 2) ≤ size D w δ g h ^ 2 := by
    intro a b hb
    rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hr a) (pow_le_pow_left₀ zero_le hb 2)
      _ = _ := one_mul _
  have integral_base_of_positive_level : w (exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D h) ≤ size D w δ g h ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' sg sh
  unfold gram_form_eq_quadratic_of_sum
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le t1 (t2 g h sh))) (t2 h g sg))) integral_base_of_positive_level)


theorem directional_gram_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < n746359 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ))
    (h_loc_21736 : (∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h_loc_23187 : S.wei_121 ((u ∘ σ) 0) = n746359 S.wei_121 (u ∘ σ)) (h2' : S.wei_121 ((u ∘ σ) 2) = n746359 S.wei_121 (u ∘ σ)) (h_loc_24669 : S.wei_121 ((u ∘ σ) 3) = n746359 S.wei_121 (u ∘ σ))
    (hz : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u ((transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * transfer_derivation_bounds D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have h_loc_1176 := hS K F D u hu S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101
  have h_loc_15339 : n746359 S.wei_121 (u ∘ σ) = n746359 S.wei_121 u := quad_sup_reindex _ _ _
  have bounded_specialize_integer_variables : ¬ exists_transformed_value_lt_threshold D S.wei_121 (u ∘ σ) := fun h => hz (finite_condition_of_reindex D S.wei_121 u σ hσ h)
  have h_loc_4634 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = (max (w_arith.LevelSeven_1.f670928 D S.wei_121 (u ∘ σ))
      (Finset.univ.sup fun k => jacobian_matrix_identity D S.wei_121 S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← h_loc_1176.2.1 σ]
    simp only [w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons, bounded_specialize_integer_variables, ↓reduceDIte]
  set τ : Perm (Fin 4) := (swap 0 2).trans ((swap 0 1).trans σ) with hτ
  have h_lt_1106 : n746359 S.wei_121 (u ∘ τ) = n746359 S.wei_121 u := quad_sup_reindex _ _ _
  set v := u ∘ σ with wed_100
  have c0 : (u ∘ τ) 0 = v 2 := by simp [hτ, wed_100, swap_apply_def]
  have c1 : (u ∘ τ) 1 = v 0 := by simp [hτ, wed_100, swap_apply_def]
  have c2 : (u ∘ τ) 2 = v 1 := by simp [hτ, wed_100, swap_apply_def]
  have curve_point_vanishing_of_fiber_hypotheses : (u ∘ τ) 3 = v 3 := by simp [hτ, wed_100, swap_apply_def]
  set w := S.wei_121 with hw
  set N := n746359 w u with hN
  have h_ne_zero_1148 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have height_cons_one_le_sum : v 0 = u 0 := by simp [wed_100, hσ]
  have hw0 : w (v 0) = N := h_loc_23187.trans h_loc_15339
  have exists_norm_reduction : w (v 2) = N := h2'.trans h_loc_15339
  have h_le_4175 : w (v 3) = N := h_loc_24669.trans h_loc_15339
  have lie_103 : N ≠ 0 := by rw [← hw0]; simpa using h_ne_zero_1148 0
  have h_le_1119 : 0 < N := zero_lt_iff.mpr lie_103
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    h_loc_15339 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have height_bound_prod : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have component_mul_projection_apply : P = N * w (v 1) * N * N := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0, exists_norm_reduction, h_le_4175]
  have ha0 : v 1 / v 3 ≠ 0 := div_ne_zero (h_ne_zero_1148 1) (h_ne_zero_1148 3)
  have analytic_polynomial_condition_of_special_linear : v 0 / v 3 ≠ 0 := div_ne_zero (h_ne_zero_1148 0) (h_ne_zero_1148 3)
  set s := max (max (w (sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3))) (w (sec_103 D S.δ0 (v 1 / v 3) (v 2 / v 3))))
    (max (w (exists_integral_adjoint_separator D (v 1 / v 3))) (max (w (exists_integral_adjoint_separator D (v 0 / v 3))) (w (exists_integral_adjoint_separator D (v 2 / v 3))))) with hs
  set M := max (w_arith.LevelSeven_1.f670928 D w v) (Finset.univ.sup fun k => jacobian_matrix_identity D w S.δ0 (v ∘ swap 0 k))
    with hM
  have h_le_8818 : w (sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ≤ s := le_max_of_le_left (le_max_left _ _)
  have h_le_1813 : w (sec_103 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ≤ s := le_max_of_le_left (le_max_right _ _)
  have uniform_bound_self_adjoint_integral_matrix : w (exists_integral_adjoint_separator D (v 1 / v 3)) ≤ s := le_max_of_le_right (le_max_left _ _)
  have exists_subst_hom_preserving_constant : w (exists_integral_adjoint_separator D (v 0 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have sc : w (exists_integral_adjoint_separator D (v 2 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_le_8432 : w (v 1) / N ≤ 1 := (div_le_iff₀ h_le_1119).2 (by simpa using hle 1)
  have exists_generator_mem_of_adjoin_top : ∀ i j, pp D w v i j ≤ M := fun i j => le_trans
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j)))
    (le_max_left _ _)
  have ta : P * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : pp D w v 1 3 = P * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / N ^ 4 := by
      simp only [pp, map_mul, map_pow, h_loc_15339, h_le_4175, component_mul_projection_apply]
      field_simp
    exact e ▸ exists_generator_mem_of_adjoin_top 1 3
  have is_term_binary_nat : ∀ i : Fin 4, w (v i) = N → P * w (exists_integral_adjoint_separator D (v i / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro i hi
    have e : P * w (exists_integral_adjoint_separator D (v i / v 3)) ^ 7 / N ^ 4 = pp D w v i 3 * (w (v 1) / N) := by
      simp only [pp, map_mul, map_pow, h_loc_15339, h_le_4175, hi, component_mul_projection_apply]
      field_simp
    rw [e]
    calc _ ≤ pp D w v i 3 * 1 := mul_le_mul' le_rfl h_le_8432
      _ ≤ M := by rw [mul_one]; exact exists_generator_mem_of_adjoin_top i 3
  have tb := is_term_binary_nat 0 hw0
  have scaled_matrix_product_expansion := is_term_binary_nat 2 exists_norm_reduction
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have h_le_3202 : P * w (sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : jacobian_matrix_identity D w S.δ0 (v ∘ swap 0 2) =
        P * w (sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 := by
      simp only [jacobian_matrix_identity, map_mul, map_pow, quad_sup_reindex, h_loc_15339, Function.comp_apply, s1, s2, mul_vec_eq_zero_of_det_ne_zero,
        Equiv.prod_comp, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun k => jacobian_matrix_identity D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 2)
  have h_le_2984 : P * w (sec_103 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : jacobian_matrix_identity D w S.δ0 v = P * w (sec_103 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      simp only [jacobian_matrix_identity, map_mul, map_pow, h_loc_15339, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => jacobian_matrix_identity D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have hmax : ∀ x y : Γ, P * x ^ 7 / N ^ 4 ≤ M → P * y ^ 7 / N ^ 4 ≤ M →
      P * (max x y) ^ 7 / N ^ 4 ≤ M := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have residue_approximation_of_discrete_norm : P * s ^ 7 / N ^ 4 ≤ M :=
    hmax _ _ (hmax _ _ h_le_3202 h_le_2984) (hmax _ _ ta (hmax _ _ tb scaled_matrix_product_expansion))
  have h_loc_23005 : ∀ z : F, exists_integral_adjoint_separator D (-z) = exists_integral_adjoint_separator D z := fun z => by simp [exists_integral_adjoint_separator, neg_div_neg_eq]
  have h_le_7392 : size D w S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) ≤ s := by
    unfold size
    rw [h_loc_23005, h_loc_23005]
    exact max_le ((factor_neg_neg_le_max D w S.δ0 (by simpa using S.mul_vec_projection) two _ _ ha0 analytic_polynomial_condition_of_special_linear).trans
      (max_le h_le_8818 (max_le uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant))) (max_le uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant)
  have h_loc_20700 : ∀ δ q, transfer_derivation_bounds D δ q v = gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 2 / v 3)) := by
    intro δ q
    simp only [transfer_derivation_bounds, neg_div]
  have h_loc_13043 : ∀ δ q, transfer_derivation_bounds D δ q (v ∘ swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ q
    simp only [transfer_derivation_bounds, Function.comp_apply, s1, s2, mul_vec_eq_zero_of_det_ne_zero, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB tan_101 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr analytic_polynomial_condition_of_special_linear)
  have h_le_2249 : w (transfer_derivation_bounds D (S.δ d) (q d) (v ∘ swap 0 2) - transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2)) ≤ w 2 * s ^ 2 := by
    rw [h_loc_13043, h_loc_13043]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h_le_7392 2))
  have hB0 : w (transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2)) ≤ s ^ 2 := by
    rw [h_loc_13043]
    exact (gram_value_le_size_sq D w S.δ0 q0 tan_101.bound _ _).trans (pow_le_pow_left₀ zero_le h_le_7392 2)
  have t1 : ((swap 0 1 : Perm (Fin 4))) 1 = 0 := by decide
  have t2 : ((swap 0 1 : Perm (Fin 4))) 2 = 2 := by decide
  have matrix_submodule_bound_combined : ((swap 0 1 : Perm (Fin 4))) 3 = 3 := by decide
  have pow_mul_unit_identity : transfer_derivation_bounds D S.δ0 q0 (u ∘ τ) = transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2) := by
    rw [h_loc_13043]
    unfold transfer_derivation_bounds
    rw [c1, c2, curve_point_vanishing_of_fiber_hypotheses, neg_div, neg_div]
    exact gram_form_comm D _ _ _ _
  have finite_intersection_property : transfer_derivation_bounds D S.δ0 q0 ((u ∘ τ) ∘ swap 0 1) = transfer_derivation_bounds D S.δ0 q0 v := by
    rw [h_loc_20700]
    unfold transfer_derivation_bounds
    simp only [Function.comp_apply, t1, t2, matrix_submodule_bound_combined]
    rw [← Function.comp_apply (f := u) (g := τ), ← Function.comp_apply (f := u) (g := τ),
      ← Function.comp_apply (f := u) (g := τ), c0, c2, curve_point_vanishing_of_fiber_hypotheses, neg_div, neg_div]
    exact gram_form_comm D _ _ _ _
  have hK := hA.2.2.1 K F D (u ∘ τ) (fiber_relations_comp_perm D u hu τ) w S.δ0 q0 h2 S.mul_vec_projection tan_101
  have h_loc_6121 : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by rw [curve_point_vanishing_of_fiber_hypotheses, h_lt_1106, h_le_4175]
  have hK' := (hK h_loc_6121).2
  rw [pow_mul_unit_identity, finite_intersection_property, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses] at hK'
  have h_le_5992 : size D w S.δ0 (v 0 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [section_factor_antisymm, Valuation.map_neg]
    exact max_le h_le_8818 (max_le exists_subst_hom_preserving_constant uniform_bound_self_adjoint_integral_matrix)
  have h_le_3734 : size D w S.δ0 (v 2 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [section_factor_antisymm, Valuation.map_neg]
    exact max_le h_le_1813 (max_le sc uniform_bound_self_adjoint_integral_matrix)
  have hKs : max (max (w (v 0) * size D w S.δ0 (v 0 / v 3) (v 1 / v 3))
      (w (v 2) * size D w S.δ0 (v 2 / v 3) (v 1 / v 3))) (w (v 3 * exists_integral_adjoint_separator D (v 1 / v 3))) ≤ N * s := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [hw0]; exact mul_le_mul' le_rfl h_le_5992
    · rw [exists_norm_reduction]; exact mul_le_mul' le_rfl h_le_3734
    · rw [map_mul, h_le_4175]; exact mul_le_mul' le_rfl uniform_bound_self_adjoint_integral_matrix
  have h_le_5319 := hK'.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hKs 2))
  have hG : recursive_weight_bound D (u ∘ τ) - recursive_weight_bound D v = 2 * (exists_integral_adjoint_separator D (v 1) - exists_integral_adjoint_separator D (v 0)) := by
    unfold recursive_weight_bound
    rw [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integral_adjoint_separator_div_eq_sub D _ _ (h_ne_zero_1148 2) (h_ne_zero_1148 0),
      integral_adjoint_separator_div_eq_sub D _ _ (h_ne_zero_1148 1) (h_ne_zero_1148 3), integral_adjoint_separator_div_eq_sub D _ _ (h_ne_zero_1148 0) (h_ne_zero_1148 1),
      integral_adjoint_separator_div_eq_sub D _ _ (h_ne_zero_1148 2) (h_ne_zero_1148 3)]
    ring
  have hL : w (exists_integral_adjoint_separator D (v 1) - exists_integral_adjoint_separator D (v 0)) ≤ s := by
    have e : exists_integral_adjoint_separator D (v 1) - exists_integral_adjoint_separator D (v 0) = exists_integral_adjoint_separator D (v 1 / v 3) - exists_integral_adjoint_separator D (v 0 / v 3) := by
      rw [integral_adjoint_separator_div_eq_sub D _ _ (h_ne_zero_1148 1) (h_ne_zero_1148 3), integral_adjoint_separator_div_eq_sub D _ _ (h_ne_zero_1148 0) (h_ne_zero_1148 3)]
      ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant)
  have final : ∀ Y : F, w Y ≤ w 2 * s ^ 2 / N → exists_fixed_tripotent_of_idempotent w u Y ≤ w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w S.δ0 u := by
    intro Y hY
    rw [h_loc_4634]
    unfold exists_fixed_tripotent_of_idempotent
    rw [height_bound_prod, ← height_cons_one_le_sum]
    have spe_100 : w ((∏ i, v i) ^ 2 * Y ^ 7 / v 0) = P ^ 2 * w Y ^ 7 / N := by
      simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    rw [spe_100]
    have finite_prime_condition_of_max_valuation_diff : P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
      field_simp
    calc (P ^ 2 * w Y ^ 7 / N) ^ 7 ≤ (P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N) ^ 7 :=
          pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
            (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 7)) zero_le) 7
      _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [finite_prime_condition_of_max_valuation_diff, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le residue_approximation_of_discrete_norm 14)
  refine final _ ?_
  have local_valuation_transfer_of_variable_family : transfer_derivation_bounds D S.δ0 q0 v / v 0 - (v 0 * transfer_derivation_bounds D (S.δ d) (q d) (v ∘ swap 0 2) / v 2 ^ 2 +
      exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2) =
      (v 0 ^ 2 * transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * transfer_derivation_bounds D S.δ0 q0 v -
        v 2 * v 0 * exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D (u ∘ τ)) / (v 0 * v 2 ^ 2) -
      (transfer_derivation_bounds D (S.δ d) (q d) (v ∘ swap 0 2) - transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2 -
      2 * v 0 * transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2 +
      exists_integral_adjoint_separator D (v 1 / v 3) * (recursive_weight_bound D (u ∘ τ) - recursive_weight_bound D v) / v 2 := by
    have := h_ne_zero_1148 0
    have := h_ne_zero_1148 2
    field_simp
    ring
  rw [local_valuation_transfer_of_variable_family]
  have shifted_commutator_sandwich_eq_zero : w ((v 0 ^ 2 * transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * transfer_derivation_bounds D S.δ0 q0 v -
      v 2 * v 0 * exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D (u ∘ τ)) / (v 0 * v 2 ^ 2)) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, exists_norm_reduction]
    calc _ ≤ w 2 * (N * s) ^ 2 / (N * N ^ 2) := div_le_div_of_nonneg_right h_le_5319 zero_le
      _ = _ := by field_simp
  have mul_106 : w ((transfer_derivation_bounds D (S.δ d) (q d) (v ∘ swap 0 2) - transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2)
      ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, exists_norm_reduction]
    calc _ ≤ w 2 * s ^ 2 * N / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' h_le_2249 le_rfl) zero_le
      _ = _ := by field_simp
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : w (2 * v 0 * transfer_derivation_bounds D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hw0, exists_norm_reduction]
    calc _ ≤ w 2 * N * s ^ 2 / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' le_rfl hB0) zero_le
      _ = _ := by field_simp
  have scaled_product_le_scaled_sq : w (exists_integral_adjoint_separator D (v 1 / v 3) * (recursive_weight_bound D (u ∘ τ) - recursive_weight_bound D v) / v 2) ≤ w 2 * s ^ 2 / N := by
    rw [hG, Valuation.map_div, map_mul, map_mul, exists_norm_reduction]
    calc _ ≤ s * (w 2 * s) / N :=
          div_le_div_of_nonneg_right (mul_le_mul' uniform_bound_self_adjoint_integral_matrix (mul_le_mul' le_rfl hL)) zero_le
      _ = _ := by field_simp
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le shifted_commutator_sandwich_eq_zero mul_106)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection)) scaled_product_le_scaled_sq)

theorem logarithmic_derivative_quotient {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x / y, by field_simp⟩
  have hz : z ≠ 0 := by rintro rfl; simp at hx
  rw [mul_div_cancel_right₀ z hy]
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem neg_log_deriv_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem gram_form_symm_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum sec_103 symbol
  ring

theorem automorphy_factor_swap_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ h g = -sec_103 D δ g h := by
  unfold sec_103 symbol
  ring

theorem factor_neg_neg_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ)
    (h2 : w 2 ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ (-x) (-y)) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y))) := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).mp (le_antisymm h zero_le)
    linear_combination -h'
  have hex : ∀ g : F, g ≠ 0 → w ((δ (-g) + δ g) / (2 * g)) ≤ 1 := by
    intro g hg
    have h := hδ.add g (-g)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
    have hw : 0 < w 2 * w g :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h2 ((Valuation.ne_zero_iff w).mpr hg)))
    rw [map_div₀, map_mul, div_le_one₀ hw]
    calc w (δ (-g) + δ g) = w (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := by simpa using h
  have local_valuation_transfer_of_variable_family : sec_103 D δ (-x) (-y) = sec_103 D δ x y - (δ (-x) + δ x) / (2 * x) * exists_integral_adjoint_separator D y +
      (δ (-y) + δ y) / (2 * y) * exists_integral_adjoint_separator D x := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [map_neg D x, map_neg D y]
    field_simp
    ring
  rw [local_valuation_transfer_of_variable_family]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le (le_max_left _ _) ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex x hx)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex y hy)).trans (le_max_of_le_right (le_max_left _ _))

theorem gram_value_le_size_sq_of_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ size D w δ g h ^ 2 := by
  have tangent_size_one_of_height_axioms : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (lt_of_le_of_ne zero_le
      (Ne.symm (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hx))))]
    exact hq x
  have a1 : w (sec_103 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have a2 : w (exists_integral_adjoint_separator D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have a3 : w (exists_integral_adjoint_separator D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold gram_form_eq_quadratic_of_sum
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le a1 2
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (tangent_size_one_of_height_axioms g hg)).trans (pow_le_pow_left₀ zero_le a3 2)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (tangent_size_one_of_height_axioms h hh)).trans (pow_le_pow_left₀ zero_le a2 2)
  · rw [map_mul, sq]; exact mul_le_mul' a2 a3

theorem tuple_max_perm_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Perm (Fin 4)) : n746359 w (u ∘ π) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem pair_invariant_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ π) i j = pp D w u (π i) (π j) := by
  unfold pp
  rw [tuple_max_perm_2]
  rfl

theorem derivation_bound_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    f670928 D w (u ∘ π) = f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_invariant_comp_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [pair_invariant_comp_perm] using this

theorem pair_weight_comm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [logarithmic_derivative_quotient D (hu i) (hu j), logarithmic_derivative_quotient D (hu j) (hu i),
    show u j * u i * (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u i)) ^ 7 =
      -(u i * u j * (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem fiber_relations_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {u : Fin 4 → F} (hu : Com_101 D u) (π : Perm (Fin 4)) :
    Com_101 D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans hu.eq
  ne i := hu.ne _
  off i j h := hu.off _ _ (π.injective.ne h)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem pair_bounds_of_permuted_gap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    (ρ : Perm (Fin 4)) (hρ : ρ 0 = 0) (X : Γ) (h : o153732 D w (v ∘ ρ) < X) :
    (pp D w v 0 1 < X ∧ pp D w v 2 3 < X) ∨ (pp D w v 0 2 < X ∧ pp D w v 1 3 < X) ∨
      (pp D w v 0 3 < X ∧ pp D w v 1 2 < X) := by
  unfold w_arith.LevelSeven_1.o153732 at h
  rw [max_lt_iff, pair_invariant_comp_perm, pair_invariant_comp_perm, hρ] at h
  have key : ∀ x y z : Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (x = 1 ∧ (y = 2 ∧ z = 3 ∨ y = 3 ∧ z = 2)) ∨ (x = 2 ∧ (y = 1 ∧ z = 3 ∨ y = 3 ∧ z = 1)) ∨
      (x = 3 ∧ (y = 1 ∧ z = 2 ∨ y = 2 ∧ z = 1)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hi : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b hab => ρ.injective.ne hab
  have n0 : ∀ a : Fin 4, a ≠ 0 → ρ a ≠ 0 := fun a ha => by rw [← hρ]; exact hi a 0 ha
  have s := pair_weight_comm_1 D w v wed_100
  rcases key (ρ 1) (ρ 2) (ρ 3) (n0 1 (by simp)) (n0 2 (by simp)) (n0 3 (by simp))
    (hi 1 2 (by simp)) (hi 1 3 (by simp)) (hi 2 3 (by simp)) with
    ⟨e1, ⟨e2, spe_100⟩ | ⟨e2, spe_100⟩⟩ | ⟨e1, ⟨e2, spe_100⟩ | ⟨e2, spe_100⟩⟩ | ⟨e1, ⟨e2, spe_100⟩ | ⟨e2, spe_100⟩⟩ <;>
    rw [e1, e2, spe_100] at h
  · exact Or.inl h
  · exact Or.inl ⟨h.1, by rw [s]; exact h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨h.1, by rw [s]; exact h.2⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr ⟨h.1, by rw [s]; exact h.2⟩)

theorem dyadic_estimate_of_valuation_extension (hS : valuation_extension_hypothesis) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (b : Fin 4 → F) (hb : Com_101 D b)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (hz : o153732 D w b < f670928 D w b) (h0 : w (b 0) = n746359 w b) (hei_103 : w (b 0 + b 1) = n746359 w b)
    (h23 : max (w (b 2)) (w (b 3)) = n746359 w b) :
    f670928 D w b ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D w δ b ∧ jacobian_matrix_identity D w δ b ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D w δ b := by
  have eva_108 : n746359 w b ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hb.ne 0)
  have h1 : w (b 1) ≤ n746359 w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  have aev_102 : scaled_from_cols_weight_le w b = 1 := by
    unfold scaled_from_cols_weight_le; rw [h0, max_eq_left h1, h23, min_self, div_self eva_108]
  have h_loc_19040 : ¬ SquareCornerBounds D w b := fun h => absurd h.2.1 (by rw [hei_103]; exact not_lt.mpr h1)
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ b = jacobian_matrix_identity D w δ b := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1; rw [if_neg h_loc_19040, if_pos h0]
  rw [(hS K F D b hb w δ q h2 hδ hq).2.2 hz]
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  rw [hjs, aev_102, hei_103, div_self eva_108]
  simp only [one_pow, one_mul, div_one]
  constructor
  · refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
    rw [← pow_mul]
  · exact le_max_of_le_right (le_max_right _ _)

theorem product_bound_of_square_factorization {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (height_cons_one_le_sum : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (i j : Fin 4) (e c : F) (R : Γ)
    (height_bound_prod : (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c) (hc : w c ≤ 1)
    (hR : (w (v i * v j * e ^ 7) / T ^ 2) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w (v i * v j * e ^ 7) / w (v 0) ^ 2) ^ 2 * w c := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = (v i * v j * e ^ 7 / v 0 ^ 2) ^ 2 * c := by
      rw [height_bound_prod]; field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1]
  refine le_trans ?_ hR
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' hc) 7

theorem normalized_product_pow_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (height_cons_one_le_sum : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (e : F) (R : Γ)
    (hR : (w ((∏ k, v k) * e ^ 7) / T ^ 4) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w ((∏ k, v k) * e ^ 7) / w (v 0) ^ 4) ^ 2 := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = ((∏ k, v k) * e ^ 7 / v 0 ^ 4) ^ 2 := by
      field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1, ← pow_mul]
  exact hR

theorem scaled_power_le_of_le (W T R a b : Γ) (hab : a ≤ b)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  refine le_trans ?_ hb
  refine pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le hab 2)
    zero_le) 7) _) zero_le) 7

theorem scaled_power_max_le (W T R a b : Γ) (ha : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) :
    (W ^ 2 * (max a b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem directional_product_estimate_1 (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < n746359 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ))
    (h_loc_21736 : (∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)))) (h_loc_23187 : S.wei_121 ((u ∘ σ) 0) = n746359 S.wei_121 (u ∘ σ)) (h2' : S.wei_121 ((u ∘ σ) 2) = n746359 S.wei_121 (u ∘ σ)) (h_loc_24669 : S.wei_121 ((u ∘ σ) 3) = n746359 S.wei_121 (u ∘ σ))
    (hz : exists_transformed_value_lt_threshold D S.wei_121 u) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u ((transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * transfer_derivation_bounds D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have exists_norm_reduction : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_9568 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have wed_100 : Com_101 D (u ∘ σ) := fiber_relations_reindex D hu σ
  have h_ne_zero_275 := hS K F D u hu S.wei_121 S.δ0 q0 exists_norm_reduction S.mul_vec_projection tan_101
  have h_loc_15017 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := h_ne_zero_275.2.1 σ
  have h_loc_20734 : f670928 D S.wei_121 (u ∘ σ) = f670928 D S.wei_121 u := derivation_bound_permutation D S.wei_121 u σ
  have h_loc_6260 : ∀ E, exists_fixed_tripotent_of_idempotent S.wei_121 u E =
      (S.wei_121 (∏ i, (u ∘ σ) i) ^ 2 * S.wei_121 E ^ 7 / S.wei_121 ((u ∘ σ) 0)) ^ 7 := by
    intro E
    have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    have h0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
    unfold exists_fixed_tripotent_of_idempotent
    rw [hp, h0, map_div₀, map_mul, map_pow, map_pow]
  have h_le_6248 : ∃ ρ : Perm (Fin 4), ρ 0 = 0 ∧ o153732 D S.wei_121 ((u ∘ σ) ∘ ρ) < f670928 D S.wei_121 (u ∘ σ) := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨σ.symm * Equiv.swap 1 i.succ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero i).symm, Equiv.symm_apply_eq, hσ]
    · have e : (u ∘ σ) ∘ ⇑(σ.symm * Equiv.swap 1 i.succ) = mul_eq_map_inv_of_inv_eq i u := by
        funext j; simp [mul_eq_map_inv_of_inv_eq]
      rw [e, h_loc_20734]; exact hi
  rw [h_loc_6260, ← h_loc_15017]
  clear h_loc_6260 h_loc_15017 h_loc_20734 hz
  set v := u ∘ σ with h_loc_15804
  clear_value v
  have h_ne_zero_1148 := wed_100.ne
  have h_loc_24510 := hS K F D v wed_100 S.wei_121 S.δ0 q0 exists_norm_reduction S.mul_vec_projection tan_101
  have h_loc_8815 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have siegel_geometry_criterion : Equiv.swap (0 : Fin 4) 2 2 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_loc_6241 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_le_1042 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  simp only [transfer_derivation_bounds, recursive_weight_bound, Function.comp_apply, h_loc_8815, siegel_geometry_criterion, h_loc_6241]
  set T := n746359 S.wei_121 v with hT
  have h_ne_zero_192 : T ≠ 0 := by rw [← h_loc_23187]; exact (Valuation.ne_zero_iff _).mpr (h_ne_zero_1148 0)
  have h_loc_18580 : 0 < T := lt_of_le_of_ne zero_le (Ne.symm h_ne_zero_192)
  have hv1 : S.wei_121 (v 1) ≤ T := Finset.le_sup (f := fun i => S.wei_121 (v i)) (Finset.mem_univ 1)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by have := wed_100.eq; rwa [Fin.sum_univ_four] at this
  set π : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 with hπ
  have p0 : π 0 = 2 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p1 : π 1 = 0 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p2 : π 2 = 1 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have projection_eq_of_bracket_eq_zero : π 3 = 3 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have ha : Com_101 D (v ∘ π) := fiber_relations_reindex D wed_100 π
  have analytic_germ_condition_holds : S.wei_121 ((v ∘ π) 3) = n746359 S.wei_121 (v ∘ π) := by
    rw [tuple_max_perm_2, Function.comp_apply, projection_eq_of_bracket_eq_zero]; exact h_loc_24669
  have h_loc_17743 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_loc_20624 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_loc_16299 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_loc_25036 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  obtain ⟨hK0, hK1⟩ := hA.2.2.1 K F D (v ∘ π) ha S.wei_121 S.δ0 q0 exists_norm_reduction S.mul_vec_projection tan_101 analytic_germ_condition_holds
  simp only [transfer_derivation_bounds, recursive_weight_bound, Function.comp_apply, p0, p1, p2, projection_eq_of_bracket_eq_zero, h_loc_17743, h_loc_20624, h_loc_16299, h_loc_25036] at hK0 hK1
  rw [gram_form_symm_2 D S.δ0 q0 (-v 0 / v 3),
    gram_form_symm_2 D S.δ0 q0 (-v 2 / v 3)] at hK1
  have h_ne_zero_1115 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_ne_zero_1148 1)) (h_ne_zero_1148 3)
  have h_ne_zero_673 : -v 0 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_ne_zero_1148 0)) (h_ne_zero_1148 3)
  have hU := hA.2.2.2 K F D u hu S q0 q hB tan_101 hq d (-v 1 / v 3) (-v 0 / v 3) h_ne_zero_1115 h_ne_zero_673
  have hBs := gram_value_le_size_sq_of_ne D S.wei_121 S.δ0 q0 tan_101.bound h_ne_zero_1115 h_ne_zero_673
  have local_valuation_transfer_of_variable_family : gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) / v 0 -
      (v 0 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2 +
        exists_integral_adjoint_separator D (v 1 / v 3) * (exists_integral_adjoint_separator D (v 0 / v 1) + exists_integral_adjoint_separator D (v 2 / v 3)) / v 2) =
      (v 0 ^ 2 * gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * exists_integral_adjoint_separator D (v 1 / v 3) * (exists_integral_adjoint_separator D (v 2 / v 0) + exists_integral_adjoint_separator D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (exists_integral_adjoint_separator D (v 1 / v 3) * exists_integral_adjoint_separator D (v 1 / v 0) / v 2) := by
    have height_cons_one_le_sum := h_ne_zero_1148 0
    have h_loc_20117 := h_ne_zero_1148 1
    have polynomial_span_condition_holds := h_ne_zero_1148 2
    have h_le_6051 := h_ne_zero_1148 3
    rw [logarithmic_derivative_quotient D (h_ne_zero_1148 1) (h_ne_zero_1148 3), logarithmic_derivative_quotient D (h_ne_zero_1148 0) (h_ne_zero_1148 1),
      logarithmic_derivative_quotient D (h_ne_zero_1148 2) (h_ne_zero_1148 3), logarithmic_derivative_quotient D (h_ne_zero_1148 2) (h_ne_zero_1148 0),
      logarithmic_derivative_quotient D (h_ne_zero_1148 1) (h_ne_zero_1148 0)]
    field_simp
    ring
  rw [local_valuation_transfer_of_variable_family, h_loc_23187]
  set s1 := size D S.wei_121 S.δ0 (v 0 / v 3) (v 1 / v 3) with hs1
  set s2 := size D S.wei_121 S.δ0 (v 2 / v 3) (v 1 / v 3) with det_eq_weight_two_minor
  set AnalyticDerivatives_5 := size D S.wei_121 S.δ0 (-v 1 / v 3) (-v 0 / v 3) with h_le_5584
  set Y := max (max s1 s2) (max AnalyticDerivatives_5 (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 0)))) with hY
  have h_le_4704 : S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3)) ≤ s1 := le_max_of_le_right (le_max_right _ _)
  have h_le_5797 : S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3)) ≤ Y := h_le_4704.trans (le_max_of_le_left (le_max_left _ _))
  have h_le_2557 : AnalyticDerivatives_5 ≤ Y := le_max_of_le_right (le_max_left _ _)
  have h_le_8764 : S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 0)) ≤ Y := le_max_of_le_right (le_max_right _ _)
  have hG : S.wei_121 ((v 0 ^ 2 * gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * exists_integral_adjoint_separator D (v 1 / v 3) * (exists_integral_adjoint_separator D (v 2 / v 0) + exists_integral_adjoint_separator D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (exists_integral_adjoint_separator D (v 1 / v 3) * exists_integral_adjoint_separator D (v 1 / v 0) / v 2)) ≤ S.wei_121 2 * (Y ^ 2 / T) := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · have hM : max (max (S.wei_121 (v 0) * s1) (S.wei_121 (v 2) * s2))
          (S.wei_121 (v 3 * exists_integral_adjoint_separator D (v 1 / v 3))) ≤ T * Y := by
        rw [map_mul, h_loc_23187, h2', h_loc_24669]
        refine max_le (max_le ?_ ?_) ?_
        · exact mul_le_mul_right (le_max_of_le_left (le_max_left _ _)) T
        · exact mul_le_mul_right (le_max_of_le_left (le_max_right _ _)) T
        · exact mul_le_mul_right h_le_5797 T
      rw [map_div₀, map_mul, map_pow, h_loc_23187, h2']
      calc _ ≤ S.wei_121 2 * (T * Y) ^ 2 / (T * T ^ 2) :=
            div_le_div_of_nonneg_right (hK1.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hM 2) _)) zero_le
        _ = S.wei_121 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_div₀, map_mul, map_pow, h_loc_23187, h2']
      calc _ ≤ T * (S.wei_121 2 * Y ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_right (hU.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le h_le_2557 2) _)) T) zero_le
        _ = S.wei_121 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, map_pow, h_loc_23187, h2']
      calc _ ≤ S.wei_121 2 * (T * Y ^ 2 / T ^ 2) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul_right
              (hBs.trans (pow_le_pow_left₀ zero_le h_le_2557 2)) T) zero_le) _
        _ = S.wei_121 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, h2']
      calc _ ≤ S.wei_121 2 * (Y * Y / T) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul' h_le_5797 h_le_8764) zero_le) _
        _ = S.wei_121 2 * (Y ^ 2 / T) := by rw [sq]
  refine le_trans (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hG 7) _) zero_le) 7) ?_
  have h_loc_21769 : (S.wei_121 (∏ i, v i) ^ 2 * (S.wei_121 2 * (Y ^ 2 / T)) ^ 7 / T) ^ 7 =
      S.wei_121 2 ^ 49 * (S.wei_121 (∏ i, v i) ^ 2 * (Y ^ 2 / T) ^ 7 / T) ^ 7 := by field_simp; try ring
  rw [h_loc_21769]
  refine mul_le_mul_right ?_ _
  set complex_sequence_estimate := sec_103 D S.δ0 (v 0 / v 3) (v 1 / v 3) with hJ1
  set mutual_dependence_and_separation_1 := sec_103 D S.δ0 (v 2 / v 3) (v 1 / v 3) with hJ2
  have hpp := pair_weight_comm_1 D S.wei_121 v h_ne_zero_1148
  obtain ⟨ρ, hρ, h_loc_24495⟩ := h_le_6248
  have h_le_1890 := pair_bounds_of_permuted_gap D S.wei_121 v h_ne_zero_1148 ρ hρ _ h_loc_24495
  have h_loc_20537 : ∀ π' : Perm (Fin 4), arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (v ∘ π') = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v := h_loc_24510.2.1
  have h_loc_6013 : ∀ x : F, (-x) ^ 7 = -x ^ 7 := fun x => Odd.neg_pow ⟨3, by norm_num⟩ x
  have h_loc_4634 : f670928 D S.wei_121 v ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v ∧
      ((S.wei_121 ((∏ i, v i) * complex_sequence_estimate ^ 7) / T ^ 4) ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v ∨
        (S.wei_121 ((∏ i, v i) * mutual_dependence_and_separation_1 ^ 7) / T ^ 4) ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v) := by
    rcases h_le_1890 with int_109 | int_109 | int_109
    ·
      have hs : S.wei_121 (v 0 + v 1) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_loc_23187) hv1)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have h_mem_2358 : S.wei_121 (v 1) = T := by
          by_contra eva_108
          have h_lt_299 : S.wei_121 (v 1) < S.wei_121 (v 0) := by rw [h_loc_23187]; exact lt_of_le_of_ne hv1 eva_108
          rw [Valuation.map_add_eq_of_lt_left S.wei_121 h_lt_299, h_loc_23187] at hlt
          exact lt_irrefl _ hlt
        apply h_loc_21736 0
        have exists_unique_adic_variable_lift : mul_eq_map_inv_of_inv_eq 0 v = v := by funext j; simp [mul_eq_map_inv_of_inv_eq]
        rw [exists_unique_adic_variable_lift]
        refine ⟨?_, by rw [h_mem_2358]; exact hlt, by rw [h_loc_24669]; exact hlt⟩
        unfold w_arith.LevelSeven_1.o153732; exact max_lt int_109.1 int_109.2
      obtain ⟨hep, hjk⟩ := dyadic_estimate_of_valuation_extension hS D v wed_100 S.wei_121 S.δ0 q0 exists_norm_reduction S.mul_vec_projection tan_101
        (by unfold w_arith.LevelSeven_1.o153732; exact max_lt int_109.1 int_109.2) h_loc_23187 hs
        (by rw [h2', h_loc_24669, max_self])
      refine ⟨hep, Or.inr ?_⟩
      have e : jacobian_matrix_identity D S.wei_121 S.δ0 v = S.wei_121 ((∏ i, v i) * mutual_dependence_and_separation_1 ^ 7) / T ^ 4 := by
        unfold jacobian_matrix_identity
        rw [automorphy_factor_swap_1, h_loc_6013, mul_neg, Valuation.map_neg]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 2 1 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 2 2 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have mul_vec_eq_zero_of_det_ne_zero : Equiv.swap (1 : Fin 4) 2 3 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hs : S.wei_121 (v 0 + v 2) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_loc_23187)
          (le_of_eq h2'))) ?_
        by_contra hlt
        rw [not_le] at hlt
        apply h_loc_21736 1
        have exists_unique_adic_variable_lift : mul_eq_map_inv_of_inv_eq 1 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := rfl
        rw [exists_unique_adic_variable_lift]
        refine ⟨?_, ?_, ?_⟩
        · unfold w_arith.LevelSeven_1.o153732
          rw [pair_invariant_comp_perm, pair_invariant_comp_perm, derivation_bound_permutation, s0, s1', s2', mul_vec_eq_zero_of_det_ne_zero]
          exact max_lt int_109.1 int_109.2
        · simp only [Function.comp_apply, s0, s1']; rw [h2']; exact hlt
        · simp only [Function.comp_apply, s0, s1', mul_vec_eq_zero_of_det_ne_zero]; rw [h_loc_24669]; exact hlt
      obtain ⟨hep, hjk⟩ := dyadic_estimate_of_valuation_extension hS D (v ∘ π) ha S.wei_121 S.δ0 q0 exists_norm_reduction S.mul_vec_projection tan_101
        (by
          unfold w_arith.LevelSeven_1.o153732
          rw [pair_invariant_comp_perm, pair_invariant_comp_perm, derivation_bound_permutation, p0, p1, p2, projection_eq_of_bracket_eq_zero,
            hpp 2 0]
          exact max_lt int_109.1 int_109.2)
        (by rw [tuple_max_perm_2, Function.comp_apply, p0]; exact h2')
        (by simp only [Function.comp_apply, p0, p1]; rw [tuple_max_perm_2, add_comm]; exact hs)
        (by simp only [Function.comp_apply, p2, projection_eq_of_bracket_eq_zero]; rw [tuple_max_perm_2, h_loc_24669]
            exact max_eq_right hv1)
      rw [derivation_bound_permutation, h_loc_20537] at hep
      rw [h_loc_20537] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : jacobian_matrix_identity D S.wei_121 S.δ0 (v ∘ π) = S.wei_121 ((∏ i, v i) * complex_sequence_estimate ^ 7) / T ^ 4 := by
        unfold jacobian_matrix_identity
        simp only [Function.comp_apply, p1, p2, projection_eq_of_bracket_eq_zero]
        rw [tuple_max_perm_2, Equiv.prod_comp π v]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 3 1 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have mul_vec_eq_zero_of_det_ne_zero : Equiv.swap (1 : Fin 4) 3 3 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have h_loc_20796 : v 1 + v 2 = -(v 0 + v 3) := by linear_combination hsum
      have hs : S.wei_121 (v 0 + v 3) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_loc_23187)
          (le_of_eq h_loc_24669))) ?_
        by_contra hlt
        rw [not_le] at hlt
        have h_mem_2358 : S.wei_121 (v 1) = T := by
          by_contra eva_108
          have h_lt_299 : S.wei_121 (v 1) < S.wei_121 (v 2) := by rw [h2']; exact lt_of_le_of_ne hv1 eva_108
          have := Valuation.map_add_eq_of_lt_right S.wei_121 h_lt_299
          rw [h_loc_20796, Valuation.map_neg, h2'] at this
          rw [this] at hlt
          exact lt_irrefl _ hlt
        apply h_loc_21736 2
        have exists_unique_adic_variable_lift : mul_eq_map_inv_of_inv_eq 2 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := rfl
        rw [exists_unique_adic_variable_lift]
        refine ⟨?_, ?_, ?_⟩
        · unfold w_arith.LevelSeven_1.o153732
          rw [pair_invariant_comp_perm, pair_invariant_comp_perm, derivation_bound_permutation, s0, s1', s2', mul_vec_eq_zero_of_det_ne_zero,
            hpp 2 1]
          exact max_lt int_109.1 int_109.2
        · simp only [Function.comp_apply, s0, s1']; rw [h_loc_24669]; exact hlt
        · simp only [Function.comp_apply, s0, s1', mul_vec_eq_zero_of_det_ne_zero]; rw [h_mem_2358]; exact hlt
      have hs' : S.wei_121 (v 2 + v 1) = T := by
        rw [add_comm, h_loc_20796, Valuation.map_neg, hs]
      obtain ⟨hep, hjk⟩ := dyadic_estimate_of_valuation_extension hS D (v ∘ Equiv.swap 0 2)
        (fiber_relations_reindex D wed_100 _) S.wei_121 S.δ0 q0 exists_norm_reduction S.mul_vec_projection tan_101
        (by
          unfold w_arith.LevelSeven_1.o153732
          rw [pair_invariant_comp_perm, pair_invariant_comp_perm, derivation_bound_permutation, h_le_1042, h_loc_8815, siegel_geometry_criterion, h_loc_6241,
            hpp 2 1]
          exact max_lt int_109.2 int_109.1)
        (by rw [tuple_max_perm_2, Function.comp_apply, h_le_1042]; exact h2')
        (by simp only [Function.comp_apply, h_le_1042, h_loc_8815]; rw [tuple_max_perm_2]; exact hs')
        (by simp only [Function.comp_apply, siegel_geometry_criterion, h_loc_6241]; rw [tuple_max_perm_2, h_loc_23187, h_loc_24669, max_self])
      rw [derivation_bound_permutation, h_loc_20537] at hep
      rw [h_loc_20537] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : jacobian_matrix_identity D S.wei_121 S.δ0 (v ∘ Equiv.swap 0 2) = S.wei_121 ((∏ i, v i) * complex_sequence_estimate ^ 7) / T ^ 4 := by
        unfold jacobian_matrix_identity
        simp only [Function.comp_apply, h_loc_8815, siegel_geometry_criterion, h_loc_6241]
        rw [tuple_max_perm_2, Equiv.prod_comp, automorphy_factor_swap_1, h_loc_6013, mul_neg,
          Valuation.map_neg]
      rw [← e]; exact hjk
  obtain ⟨hep, hjk⟩ := h_loc_4634
  have height_cons_one_le_sum := h_ne_zero_1148 0
  have h_loc_17651 : ∀ (i j : Fin 4) (c : F), (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c →
      S.wei_121 c ≤ 1 → (S.wei_121 (∏ i, v i) ^ 2 * (S.wei_121 (exists_integral_adjoint_separator D (v i / v j)) ^ 2 / T) ^ 7 / T) ^ 7 ≤
        arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v := fun i j c hp hc =>
    product_bound_of_square_factorization S.wei_121 v height_cons_one_le_sum T h_loc_23187 i j _ c _ hp hc (le_trans (pow_le_pow_left₀ zero_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 v c.1 c.2)
        (Finset.mem_univ (i, j))) 14) hep)
  have hsq : ∀ x : F, S.wei_121 x ≤ 1 → S.wei_121 (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have exists_galois_compatible_level := h_loc_17651 1 3 ((v 2 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h2', h_loc_23187, div_self h_ne_zero_192]))
  have h_loc_15544 := h_loc_17651 0 3 ((v 1 * v 2 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by
      rw [map_div₀, map_mul, map_pow, h2', h_loc_23187, div_le_one₀ (lt_of_le_of_ne zero_le
        (Ne.symm (pow_ne_zero 2 h_ne_zero_192)))]
      exact (mul_le_mul_left hv1 T).trans (le_of_eq (sq T).symm)))
  have determinant_symmetry := h_loc_17651 2 3 ((v 1 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h_loc_23187, div_le_one₀ h_loc_18580]; exact hv1))
  have le_add_left_1 := h_loc_17651 1 0 ((v 2 * v 3 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, map_mul, map_pow, h2', h_loc_24669, h_loc_23187, ← sq,
      div_self (pow_ne_zero 2 h_ne_zero_192)]))
  have exists_congruent_lift_of_small_coordinates := scaled_power_le_of_le (S.wei_121 (∏ i, v i)) T (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v)
  have exists_uniform_factorial_threshold := scaled_power_max_le (S.wei_121 (∏ i, v i)) T (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v)
  have h_loc_18229 : S.wei_121 (v 0 * complex_sequence_estimate + v 2 * mutual_dependence_and_separation_1) ≤ S.wei_121 (v 3 * exists_integral_adjoint_separator D (v 1 / v 3)) := hK0
  have h_le_5568 : S.wei_121 complex_sequence_estimate ≤ max (S.wei_121 mutual_dependence_and_separation_1) (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) := by
    have h : S.wei_121 (v 0 * complex_sequence_estimate) ≤ max (S.wei_121 (v 3 * exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (v 2 * mutual_dependence_and_separation_1)) := by
      rw [show v 0 * complex_sequence_estimate = (v 0 * complex_sequence_estimate + v 2 * mutual_dependence_and_separation_1) - v 2 * mutual_dependence_and_separation_1 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max h_loc_18229 le_rfl)
    rw [map_mul, map_mul, map_mul, h_loc_23187, h2', h_loc_24669] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ h_loc_18580).mp h'
  have h_loc_5747 : S.wei_121 mutual_dependence_and_separation_1 ≤ max (S.wei_121 complex_sequence_estimate) (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) := by
    have h : S.wei_121 (v 2 * mutual_dependence_and_separation_1) ≤ max (S.wei_121 (v 3 * exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (v 0 * complex_sequence_estimate)) := by
      rw [show v 2 * mutual_dependence_and_separation_1 = (v 0 * complex_sequence_estimate + v 2 * mutual_dependence_and_separation_1) - v 0 * complex_sequence_estimate by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max h_loc_18229 le_rfl)
    rw [map_mul, map_mul, map_mul, h_loc_23187, h2', h_loc_24669] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ h_loc_18580).mp h'
  have ultrascale_bound_1 : (S.wei_121 (∏ i, v i) ^ 2 * (S.wei_121 complex_sequence_estimate ^ 2 / T) ^ 7 / T) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v ∧
      (S.wei_121 (∏ i, v i) ^ 2 * (S.wei_121 mutual_dependence_and_separation_1 ^ 2 / T) ^ 7 / T) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v := by
    rcases hjk with h | h
    · have g1 := normalized_product_pow_bound S.wei_121 v height_cons_one_le_sum T h_loc_23187 complex_sequence_estimate _ h
      exact ⟨g1, exists_congruent_lift_of_small_coordinates _ _ h_loc_5747 (exists_uniform_factorial_threshold _ _ g1 exists_galois_compatible_level)⟩
    · have g2 := normalized_product_pow_bound S.wei_121 v height_cons_one_le_sum T h_loc_23187 mutual_dependence_and_separation_1 _ h
      exact ⟨exists_congruent_lift_of_small_coordinates _ _ h_le_5568 (exists_uniform_factorial_threshold _ _ g2 exists_galois_compatible_level), g2⟩
  have valuation_aeval_eq_sup_coeff : (S.wei_121 (∏ i, v i) ^ 2 * (s1 ^ 2 / T) ^ 7 / T) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v :=
    exists_uniform_factorial_threshold _ _ ultrascale_bound_1.1 (exists_uniform_factorial_threshold _ _ h_loc_15544 exists_galois_compatible_level)
  have pair_distance_eq_dist : (S.wei_121 (∏ i, v i) ^ 2 * (s2 ^ 2 / T) ^ 7 / T) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v :=
    exists_uniform_factorial_threshold _ _ ultrascale_bound_1.2 (exists_uniform_factorial_threshold _ _ determinant_symmetry exists_galois_compatible_level)
  have h_le_6978 : (S.wei_121 (∏ i, v i) ^ 2 * (AnalyticDerivatives_5 ^ 2 / T) ^ 7 / T) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v := by
    have spe_100 : AnalyticDerivatives_5 = max (S.wei_121 (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 3)))) := by
      rw [h_le_5584]; unfold size
      rw [neg_div, neg_div, neg_log_deriv_eq, neg_log_deriv_eq]
    have hj := factor_neg_neg_bound D S.wei_121 S.δ0 S.mul_vec_projection h_loc_9568 (div_ne_zero (h_ne_zero_1148 1) (h_ne_zero_1148 3))
      (div_ne_zero (h_ne_zero_1148 0) (h_ne_zero_1148 3))
    rw [automorphy_factor_swap_1 D S.δ0 (v 0 / v 3) (v 1 / v 3), Valuation.map_neg] at hj
    rw [spe_100]
    exact exists_uniform_factorial_threshold _ _ (exists_congruent_lift_of_small_coordinates _ _ hj (exists_uniform_factorial_threshold _ _ ultrascale_bound_1.1 (exists_uniform_factorial_threshold _ _ exists_galois_compatible_level h_loc_15544))) (exists_uniform_factorial_threshold _ _ exists_galois_compatible_level h_loc_15544)
  exact exists_uniform_factorial_threshold _ _ (exists_uniform_factorial_threshold _ _ valuation_aeval_eq_sup_coeff pair_distance_eq_dist) (exists_uniform_factorial_threshold _ _ h_le_6978 le_add_left_1)

theorem fiber_relations_reindex_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (σ : Perm (Fin 4)) (hu : Com_101 D u) : Com_101 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j h := hu.off (σ i) (σ j) fun e => h (σ.injective e)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem factor_neg_left_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0)
    (h2 : (2 : F) ≠ 0) : w (sec_103 D δ (-g) h) ≤ max (w (sec_103 D δ g h)) (w (exists_integral_adjoint_separator D h)) := by
  have h0 : δ 0 = 0 := by simpa using hδ.add 0 0
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = -(δ (g + -g) - δ g - δ (-g)) := by rw [add_neg_cancel, h0]; ring
    rw [e, Valuation.map_neg]
    have := hδ.add g (-g)
    simpa only [Valuation.map_neg, max_self, Nat.cast_ofNat] using this
  have key : sec_103 D δ (-g) h = sec_103 D δ g h + (-(δ (-g) + δ g) / (2 * g)) * exists_integral_adjoint_separator D h := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_div₀, Valuation.map_neg, map_mul]
  apply mul_le_of_le_one_left'
  have eva_108 : w 2 * w g ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr hg)
  rw [div_le_one₀ (zero_lt_iff.mpr eva_108)]
  exact he

theorem div_le_div_of_ne_zero {a b c : Γ} (hc : c ≠ 0) (h : a ≤ b) : a / c ≤ b / c :=
  (div_le_div_iff₀ (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hc)).mpr (by gcongr)

theorem normalized_power_mono (P x t t' : Γ) (hx : x ≠ 0) (h : t ≤ t') :
    (P ^ 2 * t ^ 14 / x ^ 8) ^ 7 ≤ (P ^ 2 * t' ^ 14 / x ^ 8) ^ 7 :=
  pow_le_pow_left' (div_le_div_of_ne_zero (pow_ne_zero 8 hx) (by gcongr)) 7

theorem normalized_power_le_of_le (P a x N : Γ) (hx : x ≠ 0) (h_loc_6434 : x ≤ N) :
    P ^ 2 * (a * x) ^ 14 / x ^ 8 ≤ (P * a ^ 7 * N ^ 3) ^ 2 := by
  have e : P ^ 2 * (a * x) ^ 14 / x ^ 8 = (P * a ^ 7 * x ^ 3) ^ 2 := by field_simp
  rw [e]; gcongr

theorem ratio_power_le_of_min (x y s o N : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hsx : s ≤ x) (hsy : s ≤ y)
    (hN : (N = x ∧ y ≤ x) ∨ (N = y ∧ x ≤ y)) :
    (x * x * y * y) ^ 2 * (s / y * o) ^ 14 / x ^ 8 ≤
      (s / N) ^ 7 * (x * y * o ^ 7 / N ^ 2) ^ 2 / (min x y / N) ^ 5 := by
  rcases hN with ⟨rfl, hyx⟩ | ⟨rfl, hxy⟩
  · rw [min_eq_right hyx]
    have e : (N * N * y * y) ^ 2 * (s / y * o) ^ 14 / N ^ 8 =
        (s / N) ^ 7 * (N * y * o ^ 7 / N ^ 2) ^ 2 / (y / N) ^ 5 * (s / y) ^ 7 := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply pow_le_one'
    exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
  · rw [min_eq_left hxy]
    have e : (x * x * N * N) ^ 2 * (s / N * o) ^ 14 / x ^ 8 =
        (s / N) ^ 7 * (x * N * o ^ 7 / N ^ 2) ^ 2 / (x / N) ^ 5 * ((s / x) * (s / N) ^ 6) := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply mul_le_one'
    · exact (div_le_one₀ (zero_lt_iff.mpr hx)).mpr hsx
    · apply pow_le_one'
      exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy

theorem normalized_fourth_product_sq (x y t : Γ) (hx : x ≠ 0) :
    (x * x * y * y) ^ 2 * t ^ 14 / x ^ 8 = (y * y * t ^ 7 / x ^ 2) ^ 2 := by
  field_simp

theorem normalized_ratio_power_le (x y t : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≤ y) :
    (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 ≤ (x * x * t ^ 7 / y ^ 2) ^ 2 := by
  have e : (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 =
      (x * x * t ^ 7 / y ^ 2) ^ 2 * (x / y) ^ 6 := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right'
  apply pow_le_one'
  exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hxy

theorem directional_ratio_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : SquareCornerBounds D (S.w d) (u ∘ σ)) (h_loc_21736 : SquareCornerBounds D S.wei_121 (u ∘ σ)) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u ((valuation_test_element D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (valuation_test_element D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  have wed_100 : Com_101 D (u ∘ σ) := fiber_relations_reindex_1 D u σ hu
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = strict_valuation_product_bounds D S.wei_121 S.δ0 (u ∘ σ) := by
    rw [← (hS K F D u hu S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101).2.1 σ]
    exact (hS K F D (u ∘ σ) wed_100 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101).2.2 h_loc_21736.1
  have h_loc_1570 := hA.2.2.2 K F D u hu S q0 q hB tan_101 hq d
  have height_bound_prod : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  have hap := S.mul_vec_projection
  rw [h_loc_4634]
  unfold exists_fixed_tripotent_of_idempotent
  rw [height_bound_prod, hu0]
  clear height_bound_prod hu0 h_loc_4634 h1
  generalize u ∘ σ = v at wed_100 h_loc_21736 ⊢
  obtain ⟨hnn, hs1, h_le_7763⟩ := h_loc_21736
  have eva_108 : ∀ i, v i ≠ 0 := wed_100.ne
  have height_cons_one_le_sum := eva_108 0
  have hv1 := eva_108 1
  have h_le_6051 := eva_108 3
  have hw : ∀ i, S.wei_121 (v i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (eva_108 i)
  have hei_103 : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := wed_100.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hx : S.wei_121 (v 1) = S.wei_121 (v 0) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hy : S.wei_121 (v 3) = S.wei_121 (v 2) := by
    rw [hsum, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have analytic_polynomial_condition_of_special_linear : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hei_103 (eva_108 3)
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (eva_108 1)) (eva_108 3)
  have hwb : S.wei_121 ((v 0 + v 1) / v 3) = S.wei_121 (v 0 + v 1) / S.wei_121 (v 2) := by rw [map_div₀, hy]
  have hb1 : S.wei_121 ((v 0 + v 1) / v 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (hw 3))]; exact h_le_7763
  have h1b : S.wei_121 (1 + (v 0 + v 1) / v 3) = 1 := Valuation.map_one_add_of_lt _ hb1
  have hX : valuation_test_element D S.δ0 q0 v / v 0 - valuation_test_element D (S.δ d) (q d) v / v 0 =
      ((v 0 + v 1) / v 3) ^ 2 * (gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
        gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) /
        ((1 + (v 0 + v 1) / v 3) ^ 2 * v 0) := by
    simp only [valuation_test_element]
    rw [div_div, div_div, ← sub_div]
    congr 1
    ring
  have hΔ := h_loc_1570 _ _ hU analytic_polynomial_condition_of_special_linear
  rw [Valuation.map_sub_swap] at hΔ
  have h_le_8419 : S.wei_121 (valuation_test_element D S.δ0 q0 v / v 0 - valuation_test_element D (S.δ d) (q d) v / v 0) ≤
      S.wei_121 2 * (S.wei_121 ((v 0 + v 1) / v 3) *
        size D S.wei_121 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.wei_121 (v 0) := by
    rw [hX, map_div₀, map_mul, map_mul, map_pow, map_pow, h1b, one_pow, one_mul]
    apply div_le_div_of_ne_zero (hw 0)
    calc S.wei_121 ((v 0 + v 1) / v 3) ^ 2 * S.wei_121 (gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3))
        ≤ S.wei_121 ((v 0 + v 1) / v 3) ^ 2 *
          (S.wei_121 2 * size D S.wei_121 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  have hom : exists_integral_adjoint_separator D (-(v 1 / v 3)) = exists_integral_adjoint_separator D (v 1 / v 3) := by
    simp only [exists_integral_adjoint_separator, map_neg, neg_div_neg_eq]
  have h_loc_12235 : S.wei_121 ((v 0 + v 1) / v 3) * S.wei_121 (exists_integral_adjoint_separator D ((v 0 + v 1) / v 3)) =
      S.wei_121 (D ((v 0 + v 1) / v 3)) := by
    rw [← map_mul]; congr 1; simp only [exists_integral_adjoint_separator]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self analytic_polynomial_condition_of_special_linear, mul_one]
  have hjn := factor_neg_left_le D S.wei_121 S.δ0 S.mul_vec_projection (v 1 / v 3) ((v 0 + v 1) / v 3)
    (div_ne_zero (eva_108 1) (eva_108 3)) analytic_polynomial_condition_of_special_linear h_loc_7101
  have h_le_3913 : S.wei_121 ((v 0 + v 1) / v 3) * size D S.wei_121 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ≤
      max (S.wei_121 ((v 0 + v 1) / v 3 * sec_103 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.wei_121 ((v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (D ((v 0 + v 1) / v 3)))) := by
    have hm : Monotone (fun t : Γ => S.wei_121 ((v 0 + v 1) / v 3) * t) := fun a b h => by
      dsimp only; gcongr
    rw [size, neg_div, hom, map_mul, map_mul, ← h_loc_12235]
    refine (hm (max_le_max hjn le_rfl)).trans ?_
    dsimp only
    rw [hm.map_max, hm.map_max, hm.map_max]
    exact max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
      (le_max_of_le_right le_rfl)
  have h_le_6503 : ∀ i, S.wei_121 (v i) ≤ n746359 S.wei_121 v := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (v i)) (Finset.mem_univ i)
  have lie_103 : n746359 S.wei_121 v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (h_le_6503 0))
  have h_le_2560 : (n746359 S.wei_121 v = S.wei_121 (v 0) ∧ S.wei_121 (v 2) ≤ S.wei_121 (v 0)) ∨
      (n746359 S.wei_121 v = S.wei_121 (v 2) ∧ S.wei_121 (v 0) ≤ S.wei_121 (v 2)) := by
    have has_independent_restrictions : n746359 S.wei_121 v ≤ max (S.wei_121 (v 0)) (S.wei_121 (v 2)) := by
      unfold n746359; apply Finset.sup_le; intro i _; fin_cases i <;> simp [hx, hy]
    rcases le_total (S.wei_121 (v 0)) (S.wei_121 (v 2)) with h | h
    · exact Or.inr ⟨le_antisymm (has_independent_restrictions.trans (max_eq_right h).le) (h_le_6503 2), h⟩
    · exact Or.inl ⟨le_antisymm (has_independent_restrictions.trans (max_eq_left h).le) (h_le_6503 0), h⟩
  have aev_102 : scaled_from_cols_weight_le S.wei_121 v = min (S.wei_121 (v 0)) (S.wei_121 (v 2)) / n746359 S.wei_121 v := by
    unfold scaled_from_cols_weight_le; rw [hx, hy, max_self, max_self]
  have hne_108 : scaled_from_cols_weight_le S.wei_121 v ≠ 0 := by
    rw [aev_102]; refine div_ne_zero ?_ lie_103
    rcases min_choice (S.wei_121 (v 0)) (S.wei_121 (v 2)) with h | h <;> rw [h] <;> exact hw _
  have hjs : valuation_threshold_1 D S.wei_121 S.δ0 v = S.wei_121 ((∏ i, v i) * distinguished_field_element_5 D S.δ0 v ^ 7) * n746359 S.wei_121 v ^ 3 := by
    unfold valuation_threshold_1; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hnn, hs1, h_le_7763⟩ h)]
  have hpp : ∀ i j, pp D S.wei_121 v i j ≤ f670928 D S.wei_121 v := fun i j => by
    unfold f670928; exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 v c.1 c.2)
      (Finset.mem_univ (i, j))
  have map_zeta_ratio : (f670928 D S.wei_121 v * o153732 D S.wei_121 v) ^ 7 ≤ strict_valuation_product_bounds D S.wei_121 S.δ0 v := by
    unfold strict_valuation_product_bounds; exact le_max_of_le_left (le_max_left _ _)
  have hZ2 : ((S.wei_121 (v 0 + v 1) / n746359 S.wei_121 v) ^ 7 * f670928 D S.wei_121 v ^ 2 / scaled_from_cols_weight_le S.wei_121 v ^ 5) ^ 7 ≤
      strict_valuation_product_bounds D S.wei_121 S.δ0 v := by
    unfold strict_valuation_product_bounds; exact le_max_of_le_left (le_max_right _ _)
  have h_loc_478 : valuation_threshold_1 D S.wei_121 S.δ0 v ^ 14 ≤ strict_valuation_product_bounds D S.wei_121 S.δ0 v := by
    unfold strict_valuation_product_bounds; exact le_max_of_le_right (le_max_right _ _)
  have hsq : ∀ a, a ≤ o153732 D S.wei_121 v → (a ^ 2) ^ 7 ≤ strict_valuation_product_bounds D S.wei_121 S.δ0 v := fun a ha => by
    refine le_trans (pow_le_pow_left' ?_ 7) map_zeta_ratio
    rw [sq]; exact mul_le_mul' (ha.trans hnn.le) ha
  have hP : S.wei_121 (∏ i, v i) = S.wei_121 (v 0) * S.wei_121 (v 0) * S.wei_121 (v 2) * S.wei_121 (v 2) := by
    rw [map_prod, Fin.prod_univ_four, hx, hy]
  have dimension_eq : (S.wei_121 (∏ i, v i) ^ 2 * S.wei_121 ((v 0 + v 1) / v 3 *
      sec_103 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.wei_121 (v 0) ^ 8) ^ 7 ≤
      strict_valuation_product_bounds D S.wei_121 S.δ0 v := by
    have e1 : (v 0 + v 1) / v 3 * sec_103 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3) =
        distinguished_field_element_5 D S.δ0 v * v 1 := by
      have h1 := eva_108 1
      have h3 := eva_108 3
      unfold distinguished_field_element_5; field_simp
    rw [e1, map_mul, hx]
    refine le_trans (pow_le_pow_left' (normalized_power_le_of_le _ _ _ _ (hw 0) (h_le_6503 0)) 7) (le_trans ?_ h_loc_478)
    rw [hjs, map_mul, map_pow, ← pow_mul]
  have dimension_eq_1 : (S.wei_121 (∏ i, v i) ^ 2 * S.wei_121 ((v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (v 1 / v 3)) ^ 14 /
      S.wei_121 (v 0) ^ 8) ^ 7 ≤ strict_valuation_product_bounds D S.wei_121 S.δ0 v := by
    rw [map_mul, hwb, hP]
    refine le_trans (pow_le_pow_left' (ratio_power_le_of_min _ _ _ _ _ (hw 0) (hw 2)
      (by rw [← hx]; exact hs1.le) (by rw [← hy]; exact h_le_7763.le) h_le_2560) 7) (le_trans ?_ hZ2)
    apply pow_le_pow_left'
    rw [aev_102]
    apply div_le_div_of_ne_zero (by rw [← aev_102]; exact pow_ne_zero 5 hne_108)
    have h13 := hpp 1 3
    unfold pp at h13
    rw [map_mul, map_mul, map_pow, hx, hy] at h13
    gcongr
  have polynomial_data_16 : (S.wei_121 (∏ i, v i) ^ 2 * S.wei_121 (D ((v 0 + v 1) / v 3)) ^ 14 /
      S.wei_121 (v 0) ^ 8) ^ 7 ≤ strict_valuation_product_bounds D S.wei_121 S.δ0 v := by
    rcases h_le_2560 with ⟨h_le_3333, hyx⟩ | ⟨h_loc_11452, hxy⟩
    · have e2 : v 2 / v 3 = -1 - (v 0 + v 1) / v 3 := by
        rw [hsum, sub_div, div_self h_le_6051]; ring
      have spe_100 : D (v 2 / v 3) = -D ((v 0 + v 1) / v 3) := by
        rw [e2, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
      have ho : S.wei_121 (exists_integral_adjoint_separator D (v 2 / v 3)) = S.wei_121 (D ((v 0 + v 1) / v 3)) := by
        unfold exists_integral_adjoint_separator
        rw [map_div₀ S.wei_121, spe_100, Valuation.map_neg, map_div₀ S.wei_121 (v 2) (v 3), hy, div_self (hw 2),
          div_one]
      have h23 : pp D S.wei_121 v 2 3 ≤ o153732 D S.wei_121 v := le_max_right _ _
      unfold pp at h23
      rw [map_mul, map_mul, map_pow, hy, ho, h_le_3333] at h23
      rw [hP, normalized_fourth_product_sq _ _ _ (hw 0)]
      exact hsq _ h23
    · have finite_prime_condition_of_max_valuation_diff : D ((v 0 + v 1) / v 3) =
          v 1 / v 3 * D (v 0 / v 1) + (v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (v 1 / v 3) := by
        have e : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
          field_simp; ring
        rw [e, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add,
          smul_eq_mul, smul_eq_mul]
        unfold exists_integral_adjoint_separator; field_simp
      have hle := Valuation.map_add S.wei_121 (v 1 / v 3 * D (v 0 / v 1))
        ((v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (v 1 / v 3))
      rw [← finite_prime_condition_of_max_valuation_diff] at hle
      refine le_trans (normalized_power_mono _ _ _ _ (hw 0) hle) ?_
      rcases max_choice (S.wei_121 (v 1 / v 3 * D (v 0 / v 1)))
        (S.wei_121 ((v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (v 1 / v 3))) with hc | hc <;> rw [hc]
      · have ho : S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 1)) = S.wei_121 (D (v 0 / v 1)) := by
          unfold exists_integral_adjoint_separator
          rw [map_div₀ S.wei_121 (D (v 0 / v 1)) (v 0 / v 1), map_div₀ S.wei_121 (v 0) (v 1), hx,
            div_self (hw 0), div_one]
        have h_ne_zero_1021 : pp D S.wei_121 v 0 1 ≤ o153732 D S.wei_121 v := le_max_left _ _
        unfold pp at h_ne_zero_1021
        rw [map_mul, map_mul, map_pow, hx, ho, h_loc_11452] at h_ne_zero_1021
        rw [map_mul, map_div₀ S.wei_121 (v 1) (v 3), hx, hy, hP]
        exact le_trans (pow_le_pow_left' (normalized_ratio_power_le _ _ _ (hw 0) (hw 2) hxy) 7) (hsq _ h_ne_zero_1021)
      · exact dimension_eq_1
  calc _ = (S.wei_121 (∏ i, v i) ^ 2 * S.wei_121 (valuation_test_element D S.δ0 q0 v / v 0 - valuation_test_element D (S.δ d) (q d) v / v 0) ^ 7 /
        S.wei_121 (v 0)) ^ 7 := by rw [map_div₀, map_mul, map_pow, map_pow]
    _ ≤ (S.wei_121 (∏ i, v i) ^ 2 * (S.wei_121 2 * (S.wei_121 ((v 0 + v 1) / v 3) *
        size D S.wei_121 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.wei_121 (v 0)) ^ 7 /
        S.wei_121 (v 0)) ^ 7 := by
      apply pow_le_pow_left'
      apply div_le_div_of_ne_zero (hw 0)
      gcongr
    _ = S.wei_121 2 ^ 49 * (S.wei_121 (∏ i, v i) ^ 2 * (S.wei_121 ((v 0 + v 1) / v 3) *
        size D S.wei_121 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.wei_121 (v 0) ^ 8) ^ 7 := by
      field_simp
    _ ≤ S.wei_121 2 ^ 49 * strict_valuation_product_bounds D S.wei_121 S.δ0 v := by
      gcongr
      refine le_trans (normalized_power_mono _ _ _ _ (hw 0) h_le_3913) ?_
      rcases max_choice (S.wei_121 ((v 0 + v 1) / v 3 * sec_103 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.wei_121 ((v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (D ((v 0 + v 1) / v 3))))
        with hc | hc <;> rw [hc]
      · exact dimension_eq
      · rcases max_choice (S.wei_121 ((v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (v 1 / v 3)))
          (S.wei_121 (D ((v 0 + v 1) / v 3))) with hc' | hc' <;> rw [hc']
        · exact dimension_eq_1
        · exact polynomial_data_16

theorem le_of_log_le_of_order_zero {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : sum_109 x = 0) (hy : sum_109 y = 0)
    (h : eta_100 x ≤ eta_100 y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [eta_100, sum_109, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe] at h hx hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem log_value_mono {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [eta_100, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem base_valuation_le_of_directional_le_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x < S.w d y) :
    S.wei_121 x ≤ S.wei_121 y := by
  apply le_of_log_le_of_order_zero ((S.wei_121).ne_zero_iff.mpr hx) ((S.wei_121).ne_zero_iff.mpr hy) (S.sum_compl_eq_zero_1 x)
      (S.sum_compl_eq_zero_1 y)
  rw [← S.size d x, ← S.size d y]
  exact log_value_mono ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h.le

theorem base_value_eq_of_direction_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x = S.w d y) :
    S.wei_121 x = S.wei_121 y := by
  have hx0 := (S.wei_121).ne_zero_iff.mpr hx
  have hy0 := (S.wei_121).ne_zero_iff.mpr hy
  have hl : eta_100 (S.wei_121 x) = eta_100 (S.wei_121 y) := by rw [← S.size d x, ← S.size d y, h]
  exact le_antisymm (le_of_log_le_of_order_zero hx0 hy0 (S.sum_compl_eq_zero_1 x) (S.sum_compl_eq_zero_1 y) hl.le)
    (le_of_log_le_of_order_zero hy0 hx0 (S.sum_compl_eq_zero_1 y) (S.sum_compl_eq_zero_1 x) hl.ge)

theorem generic_fiber_relations_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) (σ : Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem base_bound_of_directional_corner {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {v : Fin 4 → F} (wed_100 : Com_101 D v) (h : SquareCornerBounds D (S.w d) v) :
    S.wei_121 (v 0 + v 1) ≤ S.wei_121 (v 3) ∧ S.wei_121 (v 2) = S.wei_121 (v 3) ∧ S.wei_121 (v 0) = S.wei_121 (v 1) := by
  obtain ⟨_, hei_103, h_loc_5483⟩ := h
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using wed_100.eq
  have h_ne_zero_1021 : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  refine ⟨base_valuation_le_of_directional_le_1 S d h_ne_zero_1021 (wed_100.ne 3) h_loc_5483, ?_, ?_⟩
  · apply base_value_eq_of_direction_eq S d (wed_100.ne 2) (wed_100.ne 3)
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  · apply base_value_eq_of_direction_eq S d (wed_100.ne 0) (wed_100.ne 1)
    have e : v 0 = (v 0 + v 1) - v 1 := by ring
    rw [e, (S.w d).map_sub_eq_of_lt_right hei_103]

theorem base_le_of_direction_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y : F} (h : S.w d x ≤ S.w d y) : S.wei_121 x ≤ S.wei_121 y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · exfalso; rw [hy, Valuation.map_zero] at h
    exact hx ((S.w d).zero_iff.mp (le_antisymm h zero_le'))
  apply le_of_log_le_of_order_zero ((S.wei_121).ne_zero_iff.mpr hx) ((S.wei_121).ne_zero_iff.mpr hy) (S.sum_compl_eq_zero_1 x)
      (S.sum_compl_eq_zero_1 y)
  rw [← S.size d x, ← S.size d y]
  exact log_value_mono ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h

theorem operator_unit_bounds_1 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ap : WeightedFiberEstimate 2
    w δ) :
    w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 := ap.mul 1 1
  have h0 := ap.add 0 0
  have hm := ap.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_one, one_mul, map_one, add_zero, map_zero, max_self, mul_zero]
      at h1 h0 hm
  have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rw [e1, Valuation.map_neg] at h1
  have e0 : δ 0 - δ 0 - δ 0 = -δ 0 := by ring
  rw [e0, Valuation.map_neg] at h0
  have has_matrix_derivative_at_ratio : δ 0 = 0 := (w.zero_iff).mp (le_antisymm h0 zero_le')
  refine ⟨h1, ?_⟩
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, has_matrix_derivative_at_ratio]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  simpa [Valuation.map_neg] using hm

theorem automorphy_factor_skew_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  unfold sec_103 symbol; ring

theorem automorphy_factor_mul_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h) := by
  have e : sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * exists_integral_adjoint_separator D h / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hm := ap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have exists_norm_reduction : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  have h_loc_7995 : (0 : Γ) < w (g * g') := zero_lt_iff.mpr ((w.ne_zero_iff).mpr (mul_ne_zero hg hg'))
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ exists_norm_reduction,
    div_mul_eq_mul_div, div_le_iff₀ h_loc_7995, Valuation.map_mul]
  calc w (δ (g * g') - g * δ g' - g' * δ g) * w (exists_integral_adjoint_separator D h) ≤ w 2 * (w g * w g') * w (exists_integral_adjoint_separator D h) := by
        gcongr
    _ = _ := by ac_rfl

theorem valuation_factor_sign_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) (h : F) :
    w (sec_103 D δ 1 h) ≤ w (exists_integral_adjoint_separator D h) ∧ w (sec_103 D δ (-1) h) ≤ w (exists_integral_adjoint_separator D h) := by
  have exists_norm_reduction : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  obtain ⟨h1, hm1⟩ := operator_unit_bounds_1 ap
  have e1 : sec_103 D δ 1 h = δ 1 * exists_integral_adjoint_separator D h / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator; rw [Derivation.map_one_eq_zero]; ring
  have em : sec_103 D δ (-1) h = -(δ (-1) * exists_integral_adjoint_separator D h / 2) := by
    unfold sec_103 symbol exists_integral_adjoint_separator; rw [map_neg, Derivation.map_one_eq_zero]; ring
  rw [e1, em, Valuation.map_neg, Valuation.map_div, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  constructor
  · rw [div_le_iff₀ exists_norm_reduction]
    calc w (δ 1) * w (exists_integral_adjoint_separator D h) ≤ w 2 * w (exists_integral_adjoint_separator D h) := by gcongr
      _ = _ := by ac_rfl
  · rw [div_le_iff₀ exists_norm_reduction]
    calc w (δ (-1)) * w (exists_integral_adjoint_separator D h) ≤ w 2 * w (exists_integral_adjoint_separator D h) := by gcongr
      _ = _ := by ac_rfl

theorem log_derivative_neg_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) :
    exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]

theorem factor_sign_change_error_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (sec_103 D δ (-x) (-y) - sec_103 D δ x y) ≤ max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have a1 := automorphy_factor_mul_bound D ap h2 (neg_ne_zero.mpr one_ne_zero) hx hny
  have a2 := (valuation_factor_sign_le D ap h2 (-y)).2
  have a3 := automorphy_factor_mul_bound D ap h2 (neg_ne_zero.mpr one_ne_zero) hy hx
  have le_one_sub_inv_mul := (valuation_factor_sign_le D ap h2 x).2
  rw [log_derivative_neg_1] at a1 a2
  have e : sec_103 D δ (-x) (-y) - sec_103 D δ x y = (sec_103 D δ (-1 * x) (-y) - sec_103 D δ (-1) (-y) - sec_103 D δ x
      (-y)) +
      sec_103 D δ (-1) (-y) - (sec_103 D δ (-1 * y) x - sec_103 D δ (-1) x - sec_103 D δ y x) - sec_103 D δ (-1) x := by
    rw [automorphy_factor_skew_1 D δ x (-y), automorphy_factor_skew_1 D δ x y]
    simp only [neg_one_mul]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (le_one_sub_inv_mul.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  exact a1.trans (le_max_right _ _)

theorem factor_inverse_change_error_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (sec_103 D δ x⁻¹ (y * x⁻¹) + sec_103 D δ x y) ≤ max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D (y * x⁻¹)))
        := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hz : y * x⁻¹ ≠ 0 := mul_ne_zero hy hxi
  have a1 := automorphy_factor_mul_bound D ap h2 hx hxi hz
  have a2 := (valuation_factor_sign_le D ap h2 (y * x⁻¹)).1
  have a3 := automorphy_factor_mul_bound D ap h2 hy hxi hx
  have le_one_sub_inv_mul := automorphy_factor_mul_bound D ap h2 hx hxi hx
  have iterate_two_pow_le_ack := (valuation_factor_sign_le D ap h2 x).1
  rw [mul_inv_cancel₀ hx] at a1 le_one_sub_inv_mul
  have hs : sec_103 D δ x x = 0 := by unfold sec_103 symbol; ring
  have e : sec_103 D δ x⁻¹ (y * x⁻¹) + sec_103 D δ x y = -(sec_103 D δ 1 (y * x⁻¹) - sec_103 D δ x (y * x⁻¹) - sec_103 D δ
      x⁻¹ (y * x⁻¹))
      + sec_103 D δ 1 (y * x⁻¹) + (sec_103 D δ (y * x⁻¹) x - sec_103 D δ y x - sec_103 D δ x⁻¹ x)
      - (sec_103 D δ 1 x - sec_103 D δ x x - sec_103 D δ x⁻¹ x) + sec_103 D δ 1 x := by
    rw [automorphy_factor_skew_1 D δ x (y * x⁻¹), automorphy_factor_skew_1 D δ x y, hs]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (iterate_two_pow_le_ack.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (le_one_sub_inv_mul.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  rw [Valuation.map_neg]; exact a1.trans (le_max_right _ _)

theorem directional_factor_difference_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.wei_121 (sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h) ≤ max (S.wei_121 (exists_integral_adjoint_separator D g)) (S.wei_121 (exists_integral_adjoint_separator D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have eg := hφ g
  have common_divisor_coordinates := hφ h
  simp only [Nat.cast_ofNat] at eg common_divisor_coordinates
  have e : sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * exists_integral_adjoint_separator D h / 2 - (S.δ d h - S.δ0 h - φ * D h) / h * exists_integral_adjoint_separator D g /
          2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator; field_simp; ring
  have exists_norm_reduction : (0 : Γ) < S.wei_121 2 := zero_lt_iff.mpr ((S.wei_121.ne_zero_iff).mpr h2)
  have h_loc_7995 : (0 : Γ) < S.wei_121 g := zero_lt_iff.mpr ((S.wei_121.ne_zero_iff).mpr hg)
  have h_loc_7383 : (0 : Γ) < S.wei_121 h := zero_lt_iff.mpr ((S.wei_121.ne_zero_iff).mpr hh)
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ exists_norm_reduction,
        div_mul_eq_mul_div,
      div_le_iff₀ h_loc_7995]
    calc S.wei_121 (S.δ d g - S.δ0 g - φ * D g) * S.wei_121 (exists_integral_adjoint_separator D h) ≤ S.wei_121 2 * S.wei_121 g * S.wei_121 (exists_integral_adjoint_separator D h) :=
        by gcongr
      _ = _ := by ac_rfl
  · refine le_trans ?_ (le_max_left _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ exists_norm_reduction,
        div_mul_eq_mul_div,
      div_le_iff₀ h_loc_7383]
    calc S.wei_121 (S.δ d h - S.δ0 h - φ * D h) * S.wei_121 (exists_integral_adjoint_separator D g) ≤ S.wei_121 2 * S.wei_121 h * S.wei_121 (exists_integral_adjoint_separator D g) :=
        by gcongr
      _ = _ := by ac_rfl

theorem directional_estimate_of_witness (hA : NaturalScalarFamilyCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 :
        F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0)
    (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir) (v : Fin 4 → F) (wed_100 : Com_101 D v)
    (hn : SquareCornerBounds D (S.w d) v) (h_loc_7101 : (2 : F) ≠ 0) :
    S.wei_121 (transfer_derivation_bounds D S.δ0 q0 v - valuation_test_element D (S.δ d) (q d) v) ≤
      S.wei_121 2 * size D S.wei_121 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ^ 2 := by
  have h_loc_19040 := base_bound_of_directional_corner S d wed_100 hn
  set b := (v 0 + v 1) / v 3 with h_arg_12842
  set U := -v 1 / v 3 with hU
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using wed_100.eq
  have h3 := wed_100.ne 3
  have e1 : -v 2 / v 3 = 1 + b := by
    rw [h_arg_12842]; field_simp; linear_combination -hs
  have h_loc_10578 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.mpr (wed_100.ne 1)) h3
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := div_ne_zero (wed_100.off 0 1 (by decide)) h3
  have h_ne_zero_801 : (1 + b) ≠ 0 := by rw [← e1]; exact div_ne_zero (neg_ne_zero.mpr (wed_100.ne 2)) h3
  obtain ⟨_, hei_103, h_loc_5483⟩ := hn
  have h_loc_4951 : (0 : Γ) < S.w d (v 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr h3)
  have noe_100 : S.w d b ≤ 1 := by
    rw [h_arg_12842, Valuation.map_div, div_le_iff₀ h_loc_4951, one_mul]; exact h_loc_5483.le
  have h_lt_1013 : S.w d (v 2) = S.w d (v 3) := by
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  have h_loc_13089 : S.w d (1 + b) = 1 := by
    rw [← e1, Valuation.map_div, Valuation.map_neg, h_lt_1013, div_self h_loc_4951.ne']
  have h1b : S.wei_121 (1 + b) = 1 := by
    have h_ne_zero_160 : S.wei_121 (v 3) ≠ 0 := (S.wei_121.ne_zero_iff).mpr h3
    rw [← e1, Valuation.map_div, Valuation.map_neg, h_loc_19040.2.1, div_self h_ne_zero_160]
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_17252 : S.w d 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := base_le_of_direction_le S d (x := 1) (y := 2) (by rwa [Valuation.map_one])
    rw [Valuation.map_one] at this
    exact absurd h2 (not_lt.mpr this)
  have hL := (hA.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hq d) U b U h_loc_10578 analytic_polynomial_condition_of_special_linear
      h_loc_10578).2.2.2 noe_100 h_loc_13089
  have h_loc_1570 := hA.2.2.2 K F D u hu S q0 q hB tan_101 hq d U (1 + b) h_loc_10578 h_ne_zero_801
  rw [e1]
  set s := size D S.wei_121 S.δ0 U (1 + b) with h_arg_579
  have h_loc_24371 : S.wei_121 (exists_integral_adjoint_separator D U) ≤ s := le_max_of_le_right (le_max_left _ _)
  set N := (1 + b) ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) U (1 + b) - b ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) U b -
    b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U) with h_loc_22791
  have hN : S.wei_121 N ≤ S.wei_121 2 * s ^ 2 := by
    by_cases hM : S.w d (sec_103 D (S.δ d) U (1 + b)) ≤ S.w d (exists_integral_adjoint_separator D U)
    · rw [max_eq_right hM] at hL
      have ht := base_le_of_direction_le S d (x := N) (y := 2 * exists_integral_adjoint_separator D U * exists_integral_adjoint_separator D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      rw [sq]; gcongr
    · rw [max_eq_left (not_le.mp hM).le] at hL
      have ht := base_le_of_direction_le S d (x := N) (y := 2 * sec_103 D (S.δ d) U (1 + b) * exists_integral_adjoint_separator D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      have hj : S.wei_121 (sec_103 D (S.δ d) U (1 + b)) ≤ s := by
        have e : sec_103 D (S.δ d) U (1 + b) = (sec_103 D (S.δ d) U (1 + b) - sec_103 D S.δ0 U (1 + b)) + sec_103 D
            S.δ0 U (1 + b) := by
          ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (le_max_left _ _))
        exact (directional_factor_difference_le S d h_loc_7101 h_loc_10578 h_ne_zero_801).trans (le_max_right _ _)
      rw [sq]; gcongr
  have key : transfer_derivation_bounds D S.δ0 q0 v - valuation_test_element D (S.δ d) (q d) v =
      -(gram_form_eq_quadratic_of_sum D (S.δ d) (q d) U (1 + b) - gram_form_eq_quadratic_of_sum D S.δ0 q0 U (1 + b)) + N / (1 + b) ^ 2 := by
    have h_loc_133 : transfer_derivation_bounds D S.δ0 q0 v = gram_form_eq_quadratic_of_sum D S.δ0 q0 U (1 + b) := by unfold transfer_derivation_bounds; rw [e1]
    have h_loc_1832 : valuation_test_element D (S.δ d) (q d) v =
        (b ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) U b + b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U)) / (1 + b) ^ 2 := rfl
    rw [h_loc_133, h_loc_1832, h_loc_22791]; field_simp; ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact h_loc_1570
  · rw [Valuation.map_div, map_pow, h1b, one_pow, div_one]; exact hN

theorem quad_norm_reindex {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm
    (Fin 4)) :
    n746359 w (v ∘ τ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem fiber_height_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm (Fin 4)) : f670928 D w (v ∘ τ) = f670928 D w v := by
  unfold f670928 pp
  rw [quad_norm_reindex]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (v c.1 * v c.2 * exists_integral_adjoint_separator D (v c.1 / v c.2) ^ 7) / n746359 w v ^ 2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((v ∘ τ) c.1 * (v ∘ τ) c.2 * exists_integral_adjoint_separator D ((v ∘ τ) c.1 / (v ∘ τ)
          c.2) ^ 7) /
        n746359 w v ^ 2) (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa using this

theorem maximal_entry_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {v : Fin 4 → F} (wed_100 : ∀ i, v i ≠ 0) (h0 : w (v 0) = n746359 w v) (i j k : Fin 4)
    (hp : (∏ i, v i) = v 0 * v i * v j * v k) :
    w ((∏ i, v i) ^ 2 * exists_integral_adjoint_separator D (v i / v j) ^ 14 / v 0 ^ 8) = pp D w v i j ^ 2 * w (v k / v 0) ^ 2
        := by
  unfold pp
  rw [← h0, hp]
  have h_loc_19828 := wed_100 0
  have e : (v 0 * v i * v j * v k) ^ 2 * exists_integral_adjoint_separator D (v i / v j) ^ 14 / v 0 ^ 8 =
      (v i * v j * exists_integral_adjoint_separator D (v i / v j) ^ 7 / v 0 ^ 2) ^ 2 * (v k / v 0) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem section_factor_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {v : Fin 4 → F} (wed_100 : ∀ i, v i ≠ 0) (h0 : w (v 0) = n746359 w v) :
    w ((∏ i, v i) ^ 2 * sec_103 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) = jacobian_matrix_identity D w δ v ^ 2 := by
  unfold jacobian_matrix_identity
  rw [← h0]
  have h_loc_19828 := wed_100 0
  have e : (∏ i, v i) ^ 2 * sec_103 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8 =
      ((∏ i, v i) * sec_103 D δ (v 1 / v 3) (v 2 / v 3) ^ 7 / v 0 ^ 4) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem quadratic_bound_of_valuation_extension (hS : valuation_extension_hypothesis) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : WeightedFiberEstimate 2 w δ) (fr : QuadraticValuationEstimates w δ q) {v : Fin 4 → F} (wed_100 : Com_101 D v) (τ : Perm (Fin 4))
    (hz : o153732 D w (v ∘ τ) < f670928 D w v) : arithmetic_compatibility_of_three_comparisons D w δ v = strict_valuation_product_bounds D w δ (v ∘ τ) := by
  rw [← (hS K F D v wed_100 w δ q h2 ap fr).2.1 τ]
  exact (hS K F D (v ∘ τ) (generic_fiber_relations_perm_1 wed_100 τ) w δ q h2 ap fr).2.2 (by rwa [fiber_height_comp_perm])

theorem threshold_eq_jacobian_of_maximal_first {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (hn : ¬ SquareCornerBounds D w t) (h0 : w (t 0) = n746359 w t) :
    valuation_threshold_1 D w δ t = jacobian_matrix_identity D w δ t := by
  unfold valuation_threshold_1; rw [if_neg hn, if_pos h0]

theorem scaled_sum_power_le {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F) (e : Γ)
    (hei_103 : w (t 0 + t 1) = n746359 w t) (aev_102 : scaled_from_cols_weight_le w t = 1) (hA : n746359 w t ≠ 0) :
    ((w (t 0 + t 1) / n746359 w t) ^ 7 * e ^ 2 / scaled_from_cols_weight_le w t ^ 5) ^ 7 = e ^ 14 := by
  rw [hei_103, div_self hA, aev_102]; simp only [one_pow, one_mul, div_one]; rw [← pow_mul]

theorem normalized_tuple_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) :
    valuation_threshold_1 D w δ t ^ 14 ≤ strict_valuation_product_bounds D w δ t ∧ (w (t 0 + t 1) = n746359 w t → scaled_from_cols_weight_le w t = 1 → n746359 w t ≠ 0 →
      f670928 D w t ^ 14 ≤ strict_valuation_product_bounds D w δ t) := by
  refine ⟨le_max_of_le_right (le_max_right _ _), fun hei_103 aev_102 hA => ?_⟩
  unfold strict_valuation_product_bounds
  rw [scaled_sum_power_le w t _ hei_103 aev_102 hA]
  exact le_max_of_le_left (le_max_right _ _)

theorem seventh_pow_le_fourteenth_pow {y e : Γ} (h : y ≤ e ^ 2) : y ^ 7 ≤ e ^ 14 :=
  (pow_le_pow_left' h 7).trans_eq (by rw [← pow_mul])

theorem scaled_fourteenth_pow_mono {F : Type} [Field F] (w : Valuation F Γ) (P a : F) {z z' : F}
    (h : w z ≤ w z') : w (P ^ 2 * z ^ 14 / a ^ 8) ≤ w (P ^ 2 * z' ^ 14 / a ^ 8) := by
  simp only [map_div₀, map_mul, map_pow]
  gcongr
  all_goals exact zero_le'

theorem fiber_quadratic_estimate (hS : valuation_extension_hypothesis) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : WeightedFiberEstimate 2 w δ) (fr : QuadraticValuationEstimates w δ q) {v : Fin 4 → F} (wed_100 : Com_101 D v) (h_loc_7101 : (2 : F) ≠ 0)
    (h0 : w (v 0) = n746359 w v) (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3))
    (hb : w (v 0 + v 1) ≤ w (v 3)) (szp_100 : ∀ i, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i v)) :
    w ((∏ i, v i) ^ 2 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ v ∧
    w ((∏ i, v i) ^ 2 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ v ∧
    w ((∏ i, v i) ^ 2 * sec_103 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ v := by
  have eva_108 := wed_100.ne
  have h_le_3848 : (∏ i, v i) = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  have h_le_7145 := maximal_entry_product_bound D w eva_108 h0 1 3 2 (by rw [h_le_3848]; ring)
  have h_lt_713 := maximal_entry_product_bound D w eva_108 h0 2 3 1 (by rw [h_le_3848]; ring)
  have h_loc_3809 := maximal_entry_product_bound D w eva_108 h0 2 1 3 (by rw [h_le_3848]; ring)
  have h_le_4151 := section_factor_product_bound D w δ eva_108 h0
  have h_ne_zero_861 : w (v 0) ≠ 0 := (w.ne_zero_iff).mpr (eva_108 0)
  have hle : ∀ i, w (v i) ≤ w (v 0) := fun i => h0 ▸ Finset.le_sup (f := fun i => w (v i))
      (Finset.mem_univ i)
  have hr : ∀ i, w (v i / v 0) ≤ 1 := fun i => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h_ne_zero_861), one_mul]; exact hle i
  have hr1 : w (v 1 / v 0) = 1 := by rw [Valuation.map_div, ← hei_103, div_self h_ne_zero_861]
  have hpp : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_le_112 : pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ f670928 D w v ^ 2 := by
    calc pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ f670928 D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 1 3
          · exact hr 2
      _ = _ := by rw [one_pow, mul_one]
  have h_le_3383 : pp D w v 2 3 ^ 2 * w (v 1 / v 0) ^ 2 ≤ f670928 D w v ^ 2 := by
    rw [hr1, one_pow, mul_one]; gcongr; exact hpp 2 3
  have h_le_7259 : pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ f670928 D w v ^ 2 := by
    calc pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ f670928 D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 2 1
          · exact hr 3
      _ = _ := by rw [one_pow, mul_one]

  have h_loc_5329 : ∀ t : Fin 4 → F, (jacobian_matrix_identity D w δ t ^ 2) ^ 7 = jacobian_matrix_identity D w δ t ^ 14 := fun t => by rw [←
      pow_mul]
  have h_loc_10587 : w (v 2 / v 0) = w (v 3 / v 0) := by rw [Valuation.map_div, Valuation.map_div, h23]
  have hρ : w (v 3 / v 0) ≠ 0 := (w.ne_zero_iff).mpr (div_ne_zero (eva_108 3) (eva_108 0))
  rw [h_le_7145, h_lt_713]
  by_cases hz : exists_transformed_value_lt_threshold D w v
  swap
  · have hR : arithmetic_compatibility_of_three_comparisons D w δ v =
        max (f670928 D w v) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 k)) ^ 14 := by
      unfold arithmetic_compatibility_of_three_comparisons; rw [dif_neg hz]
    rw [hR, h_le_4151, h_loc_5329]
    have hjk : jacobian_matrix_identity D w δ v ≤ Finset.univ.sup fun k => jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 k) := by
      have := Finset.le_sup (f := fun k => jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
      simpa [Equiv.swap_self] using this
    refine ⟨seventh_pow_le_fourteenth_pow (h_le_112.trans ?_), seventh_pow_le_fourteenth_pow (h_le_3383.trans ?_), ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact hjk.trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  ·
    have ht : mul_eq_map_inv_of_inv_eq 0 v = v := by funext j; simp [mul_eq_map_inv_of_inv_eq]
    change o153732 D w (mul_eq_map_inv_of_inv_eq 0 v) < f670928 D w v at hi
    rw [ht] at hi
    have form_nonneg_of_mem := szp_100 0
    rw [ht] at form_nonneg_of_mem
    rw [(hS K F D v wed_100 w δ q h2 ap fr).2.2 hi, h_le_4151, h_loc_5329]
    have he : w (v 0 + v 1) = w (v 3) :=
      le_antisymm hb (not_lt.mp fun hlt => form_nonneg_of_mem ⟨hi, lt_of_lt_of_le hlt ((hle 3).trans hei_103.le), hlt⟩)
    have aev_102 : scaled_from_cols_weight_le w v = w (v 3 / v 0) := by
      unfold scaled_from_cols_weight_le
      rw [← hei_103, max_self, h23, max_self, min_eq_right (hle 3), ← h0, Valuation.map_div]
    have polynomial_relation_iff : (w (v 3 / v 0) ^ 2 * f670928 D w v ^ 2) ^ 7 ≤ strict_valuation_product_bounds D w δ v := by
      calc (w (v 3 / v 0) ^ 2 * f670928 D w v ^ 2) ^ 7 =
            ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / scaled_from_cols_weight_le w v ^ 5) ^ 7 := by
            rw [he, aev_102, ← h0, ← Valuation.map_div]
            congr 1
            symm
            rw [div_eq_iff (pow_ne_zero 5 hρ), mul_right_comm, ← pow_add]
        _ ≤ strict_valuation_product_bounds D w δ v := by unfold strict_valuation_product_bounds; exact le_max_of_le_left (le_max_right _ _)
    refine ⟨(pow_le_pow_left' ?_ 7).trans polynomial_relation_iff, ?_, ?_⟩
    · rw [h_loc_10587, mul_comm]; gcongr; exact hpp 1 3
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _ : _ ≤ strict_valuation_product_bounds D w δ v))
      rw [hr1, one_pow, mul_one, sq]
      exact pow_le_pow_left' (mul_le_mul' (hpp 2 3) (le_max_right _ _)) 7
    · have h := (normalized_tuple_max_bound D w δ v).1
      rwa [threshold_eq_jacobian_of_maximal_first D w δ v form_nonneg_of_mem h0] at h
  ·
    change o153732 D w (mul_eq_map_inv_of_inv_eq 1 v) < f670928 D w v at hi
    have hR := quadratic_bound_of_valuation_extension hS D w δ q h2 ap fr wed_100 (Equiv.swap 1 (Fin.succ 1)) hi
    change arithmetic_compatibility_of_three_comparisons D w δ v = strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq 1 v) at hR
    have hnt := szp_100 1
    set t := mul_eq_map_inv_of_inv_eq 1 v with h_arg_10601
    have t0 : t 0 = v 0 := by simp [h_arg_10601, mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 2 := by simp [h_arg_10601, mul_eq_map_inv_of_inv_eq]
    have t2 : t 2 = v 1 := by simp [h_arg_10601, mul_eq_map_inv_of_inv_eq]
    have matrix_submodule_bound_combined : t 3 = v 3 := by simp [h_arg_10601, mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne]
    have hnA : n746359 w t = n746359 w v := quad_norm_reindex w v _
    have h_loc_18494 : f670928 D w t = f670928 D w v := fiber_height_comp_perm D w v _
    have exists_strip_exp_power : o153732 D w t < f670928 D w t := by rw [h_loc_18494]; exact hi
    have he : w (t 0 + t 1) = n746359 w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 2).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 2))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨exists_strip_exp_power, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, matrix_submodule_bound_combined, ← h23, heq]; exact hc
    have aev_102 : scaled_from_cols_weight_le w t = 1 := by
      unfold scaled_from_cols_weight_le
      rw [t0, t1, t2, matrix_submodule_bound_combined, hnA, ← h0, ← hei_103, max_eq_left (hle 2), max_eq_left (hle 3), min_self,
          div_self h_ne_zero_861]
    have hT := (normalized_tuple_max_bound D w δ t).2 he aev_102 (by rw [hnA, ← h0]; exact h_ne_zero_861)
    rw [h_loc_18494] at hT
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (∏ i, t i) = ∏ i, v i := by
      simp only [h_arg_10601, mul_eq_map_inv_of_inv_eq, Function.comp]; exact Equiv.prod_comp _ v
    have hjk : jacobian_matrix_identity D w δ t = jacobian_matrix_identity D w δ v := by
      unfold jacobian_matrix_identity
      rw [hnA, exists_ad_nilpotent_eigenvector_of_row_pairings, t1, t2, matrix_submodule_bound_combined, automorphy_factor_skew_1 D δ (v 2 / v 3), Odd.neg_pow (by decide),
          mul_neg,
        Valuation.map_neg]
    have hjs := (normalized_tuple_max_bound D w δ t).1
    rw [threshold_eq_jacobian_of_maximal_first D w δ t hnt (by rw [t0, hnA, h0]), hjk] at hjs
    rw [hR, h_le_4151, h_loc_5329]
    exact ⟨(seventh_pow_le_fourteenth_pow h_le_112).trans hT, (seventh_pow_le_fourteenth_pow h_le_3383).trans hT, hjs⟩
  ·
    change o153732 D w (mul_eq_map_inv_of_inv_eq 2 v) < f670928 D w v at hi
    have hR := quadratic_bound_of_valuation_extension hS D w δ q h2 ap fr wed_100 (Equiv.swap 1 (Fin.succ 2)) hi
    change arithmetic_compatibility_of_three_comparisons D w δ v = strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq 2 v) at hR
    have hnt := szp_100 2
    set t := mul_eq_map_inv_of_inv_eq 2 v with h_arg_10601
    have t0 : t 0 = v 0 := by simp [h_arg_10601, mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 3 := by simp [h_arg_10601, mul_eq_map_inv_of_inv_eq]
    have t2 : t 2 = v 2 := by simp [h_arg_10601, mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne]
    have matrix_submodule_bound_combined : t 3 = v 1 := by simp [h_arg_10601, mul_eq_map_inv_of_inv_eq]
    have hnA : n746359 w t = n746359 w v := quad_norm_reindex w v _
    have h_loc_18494 : f670928 D w t = f670928 D w v := fiber_height_comp_perm D w v _
    have exists_strip_exp_power : o153732 D w t < f670928 D w t := by rw [h_loc_18494]; exact hi
    have he : w (t 0 + t 1) = n746359 w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 3).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 3))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨exists_strip_exp_power, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, matrix_submodule_bound_combined, ← hei_103]; exact hc
    have aev_102 : scaled_from_cols_weight_le w t = 1 := by
      unfold scaled_from_cols_weight_le
      rw [t0, t1, t2, matrix_submodule_bound_combined, hnA, ← h0, ← hei_103, max_eq_left (hle 3), max_eq_right (hle 2), min_self,
          div_self h_ne_zero_861]
    have hT := (normalized_tuple_max_bound D w δ t).2 he aev_102 (by rw [hnA, ← h0]; exact h_ne_zero_861)
    rw [h_loc_18494] at hT
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (∏ i, t i) = ∏ i, v i := by
      simp only [h_arg_10601, mul_eq_map_inv_of_inv_eq, Function.comp]; exact Equiv.prod_comp _ v
    have hjs := (normalized_tuple_max_bound D w δ t).1
    rw [threshold_eq_jacobian_of_maximal_first D w δ t hnt (by rw [t0, hnA, h0])] at hjs
    have h_loc_2815 := section_factor_product_bound D w δ (v := t)
      (fun i => by simp only [h_arg_10601, mul_eq_map_inv_of_inv_eq, Function.comp]; exact eva_108 _)
      (by rw [t0, hnA, h0])
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, t0, t1, t2, matrix_submodule_bound_combined] at h_loc_2815
    have hx : v 1 / v 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
    have hy : v 2 / v 3 ≠ 0 := div_ne_zero (eva_108 2) (eva_108 3)
    have hinv := factor_inverse_change_error_le D ap h_loc_7101 hx hy
    have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
    have e2 : v 2 / v 3 * (v 3 / v 1) = v 2 / v 1 := by
      have := eva_108 3; field_simp
    rw [e1, e2] at hinv
    have h_le_535 : w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ≤
        max (w (sec_103 D δ (v 3 / v 1) (v 2 / v 1))) (max (w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 2 / v
            1)))) := by
      have e : sec_103 D δ (v 1 / v 3) (v 2 / v 3) =
          (sec_103 D δ (v 3 / v 1) (v 2 / v 1) + sec_103 D δ (v 1 / v 3) (v 2 / v 3)) - sec_103 D δ (v 3 / v 1)
                   (v 2 / v 1) := by
        ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le (hinv.trans (le_max_right _ _)) (le_max_left _ _))
    rw [hR]
    refine ⟨(seventh_pow_le_fourteenth_pow h_le_112).trans hT, (seventh_pow_le_fourteenth_pow h_le_3383).trans hT, ?_⟩
    rcases le_max_iff.mp h_le_535 with h | h
    · refine (pow_le_pow_left' (scaled_fourteenth_pow_mono w _ _ h) 7).trans ?_
      rw [h_loc_2815, h_loc_5329]; exact hjs
    rcases le_max_iff.mp h with h | h
    · refine (pow_le_pow_left' (scaled_fourteenth_pow_mono w _ _ h) 7).trans ?_
      rw [h_le_7145]; exact (seventh_pow_le_fourteenth_pow h_le_112).trans hT
    · refine (pow_le_pow_left' (scaled_fourteenth_pow_mono w _ _ h) 7).trans ?_
      rw [h_loc_3809]; exact (seventh_pow_le_fourteenth_pow h_le_7259).trans hT

theorem valuation_power_le_of_sq_bound {F : Type} [Field F] (w : Valuation F Γ) {X z P a : F} (ha : a ≠ 0)
    (h : w X ≤ w 2 * w z ^ 2) :
    w (P ^ 2 * (X / a) ^ 7 / a) ≤ w 2 ^ 7 * w (P ^ 2 * z ^ 14 / a ^ 8) := by
  have e : P ^ 2 * (X / a) ^ 7 / a = P ^ 2 * X ^ 7 / a ^ 8 := by field_simp
  rw [e]
  simp only [map_div₀, map_mul, map_pow]
  calc w P ^ 2 * w X ^ 7 / w a ^ 8 ≤ w P ^ 2 * (w 2 * w z ^ 2) ^ 7 / w a ^ 8 := by
        gcongr
        all_goals exact zero_le'
    _ = w 2 ^ 7 * (w P ^ 2 * w z ^ 14 / w a ^ 8) := by
        rw [mul_pow, ← pow_mul, show 2 * 7 = 14 from rfl, mul_div_assoc, mul_div_assoc,
            mul_div_assoc,
          mul_left_comm]

theorem directional_quadratic_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : SquareCornerBounds D (S.w d) (u ∘ σ)) (h_loc_21736 : ¬ SquareCornerBounds D S.wei_121 (u ∘ σ)) (szp_100 : (∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ))))
    (h_loc_23187 : S.wei_121 ((u ∘ σ) 0) = n746359 S.wei_121 (u ∘ σ)) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u ((transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (valuation_test_element D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have wed_100 := generic_fiber_relations_perm_1 hu σ
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    intro h0; apply h; rw [map_ofNat, map_zero]; exact h0
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_19040 := base_bound_of_directional_corner S d wed_100 h1
  have h_loc_9143 := directional_estimate_of_witness hA D u hu S q0 q hB tan_101 hq d (u ∘ σ) wed_100 h1 h_loc_7101
  have noe_100 := fiber_quadratic_estimate hS D S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101 wed_100 h_loc_7101 h_loc_23187 h_loc_19040.2.2 h_loc_19040.2.1
      h_loc_19040.1 szp_100
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101).2.1 σ).symm
  set v := u ∘ σ with h_arg_12360
  have eva_108 := wed_100.ne
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have hy : v 2 / v 3 ≠ 0 := div_ne_zero (eva_108 2) (eva_108 3)
  have log_height_le_of_size_bound : size D S.wei_121 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤
      max (S.wei_121 (sec_103 D S.δ0 (v 1 / v 3) (v 2 / v 3))) (max (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3))) (S.wei_121 (exists_integral_adjoint_separator D
          (v 2 / v 3)))) := by
    unfold size
    rw [neg_div, neg_div, log_derivative_neg_1, log_derivative_neg_1]
    refine max_le ?_ (le_max_right _ _)
    have hj := factor_sign_change_error_le D S.mul_vec_projection h_loc_7101 hx hy
    have e : sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) =
        (sec_103 D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) - sec_103 D S.δ0 (v 1 / v 3) (v 2 / v 3)) +
          sec_103 D S.δ0 (v 1 / v 3) (v 2 / v 3) := by ring
    rw [e]
    exact (S.wei_121.map_add _ _).trans (max_le (hj.trans (le_max_right _ _)) (le_max_left _ _))
  have hpu : (∏ i, u i) = ∏ i, v i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = v 0 := by rw [h_arg_12360, Function.comp, hσ]
  have hfin : ∀ z : F, size D S.wei_121 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ S.wei_121 z →
      S.wei_121 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v →
      exists_fixed_tripotent_of_idempotent S.wei_121 u ((transfer_derivation_bounds D S.δ0 q0 v / v 0) - (valuation_test_element D (S.δ d) (q d) v / v 0)) ≤
        S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    intro z hz hG
    unfold exists_fixed_tripotent_of_idempotent
    rw [hpu, hu0, ← sub_div, h_loc_4634]
    have hX : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 v - valuation_test_element D (S.δ d) (q d) v) ≤ S.wei_121 2 * S.wei_121 z ^ 2 :=
      h_loc_9143.trans (by gcongr)
    calc S.wei_121 ((∏ i, v i) ^ 2 * ((transfer_derivation_bounds D S.δ0 q0 v - valuation_test_element D (S.δ d) (q d) v) / v 0) ^ 7 / v 0) ^ 7
        ≤ (S.wei_121 2 ^ 7 * S.wei_121 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8)) ^ 7 :=
          pow_le_pow_left' (valuation_power_le_of_sq_bound S.wei_121 (eva_108 0) hX) 7
      _ = S.wei_121 2 ^ 49 * S.wei_121 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 := by rw [mul_pow, ← pow_mul]
      _ ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 v := by gcongr
  rcases le_max_iff.mp log_height_le_of_size_bound with h | h
  · exact hfin _ h noe_100.2.2
  rcases le_max_iff.mp h with h | h
  · exact hfin _ h noe_100.1
  · exact hfin _ h noe_100.2.1

namespace directional_valuation_of_generic_relations

def indexed_polynomial_row {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2

def P {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (v : Fin 4 → F) : Γ :=
  max (w (exists_integral_adjoint_separator D (v 1 / v 3)) * max (w (v 0) / w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 0 / v 1))))
    (w (v 0) / w (v 3) * max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1))) (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) ^ 2)

def B {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (v : Fin 4 → F) : Γ :=
  max (max (w (exists_integral_adjoint_separator D (v 1 / v 3)) * w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)) * w (exists_integral_adjoint_separator D (v 2 / v 3))))
    (max (w (v 0) / w (v 3) * max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3))) ^ 2) (w (v 3 * indexed_polynomial_row D δ q v)))

def map_bilinear_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-v 0 / v 3) - 2 * exists_integral_adjoint_separator D (-v 1 / v 3) ^ 2 - gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)

def e2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  (1 + -(v 0 + v 1) / v 1) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) -
    (-(v 0 + v 1) / v 1) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) -
    -(v 0 + v 1) / v 1 * exists_integral_adjoint_separator D (-v 1 / v 3) * (exists_integral_adjoint_separator D (-(v 0 + v 1) / v 1) - exists_integral_adjoint_separator D (-v 1 / v 3))

def spe_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) - gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - exists_integral_adjoint_separator D (-v 1 / v 3) ^ 2

def prime_specialization_of_uniformizer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) : F :=
  2 * exists_integral_adjoint_separator D (v 1 / v 3) * (-v 1 / v 3 * exists_integral_adjoint_separator D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * exists_integral_adjoint_separator D (v 0 / v 1))

theorem fiber_relations_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
    (hu : Com_101 D u) (σ : Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem scaled_height_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) : exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = exists_fixed_tripotent_of_idempotent w u E := by
  unfold exists_fixed_tripotent_of_idempotent
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  simp [hσ]

theorem normalized_pair_sum_unit {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hs : ∑ i, v i = 0)
    (h3 : v 3 ≠ 0) (h23 : w (v 2) = w (v 3)) : w (1 + (v 0 + v 1) / v 3) = 1 := by
  have hs' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs'
  rw [e, Valuation.map_neg, map_div₀, h23, div_self]
  exact (Valuation.ne_zero_iff w).2 h3

theorem valuation_mul_div_le {F : Type} [Field F] (w : Valuation F Γ) (X Y c : F) (hc : c ≠ 0)
    (hX : w X ≤ w c) : w (X * Y / c) ≤ w Y := by
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)),
    mul_comm (w Y)]
  gcongr

theorem operator_zero_and_unit_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  have h0 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]
    exact this
  refine ⟨h0, h1, ?_⟩
  have := ha 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact this

theorem automorphy_factor_neg_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) :
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (sec_103 D δ (-g) h - sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 → w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ g h : F, g ≠ 0 → 1 + g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * sec_103 D δ (1 + g) h - g * sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h)) ∧
    (∀ g h : F, sec_103 D δ g h = -sec_103 D δ h g) := by
  obtain ⟨_, h1, hm1⟩ := operator_zero_and_unit_bounds w δ hap
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    by_cases h_loc_8089 : (2 : F) = 0
    · simp [sec_103, h_loc_8089]
    have e : sec_103 D δ (-g) h - sec_103 D δ g h = -(δ (-g) + δ g) * exists_integral_adjoint_separator D h / (2 * g) := by
      unfold sec_103 symbol exists_integral_adjoint_separator
      rw [map_neg]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le w _ _ _ (mul_ne_zero h_loc_8089 hg) ?_
    have e2 : -(δ (-g) + δ g) = -((δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1)) := by
      rw [neg_one_mul]
      ring
    rw [e2, Valuation.map_neg, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact (hm (-1) g).trans_eq (by simp)
    · rw [map_mul, mul_comm]
      gcongr
  · intro g g' h hg hg' hh
    by_cases h_loc_8089 : (2 : F) = 0
    · simp [sec_103, h_loc_8089]
    have e : sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h =
        (δ (g * g') - g * δ g' - g' * δ g) * exists_integral_adjoint_separator D h / (2 * g * g') := by
      unfold sec_103 symbol exists_integral_adjoint_separator
      simp only [Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le w _ _ _ (mul_ne_zero (mul_ne_zero h_loc_8089 hg) hg') ?_
    rw [map_mul, map_mul, mul_assoc]
    exact hm g g'
  · intro g h hg hg1 hh h_loc_7995
    by_cases h_loc_8089 : (2 : F) = 0
    · simp [sec_103, h_loc_8089]
    have e : (1 + g) * sec_103 D δ (1 + g) h - g * sec_103 D δ g h = (δ (1 + g) - δ g) * exists_integral_adjoint_separator D h / 2 := by
      unfold sec_103 symbol exists_integral_adjoint_separator
      simp only [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le w _ _ _ h_loc_8089 ?_
    have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
    rw [e2]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
    have := ha 1 g
    rw [map_one, max_eq_left h_loc_7995, mul_one] at this
    exact this
  · intro g h
    unfold sec_103 symbol
    ring

theorem eq_of_first_eq_of_zero_orders (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b) (h_le_4113 : sum_109 a = 0)
    (h_loc_25128 : sum_109 b = 0) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl h_le_4113 h_loc_25128
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem base_valuation_eq_of_pair {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0) (h1 : SquareCornerBounds D (S.w d) v) : S.wei_121 (v 0) = S.wei_121 (v 1) := by
  unfold SquareCornerBounds at h1
  have hd : S.w d (v 0) = S.w d (v 1) := by
    by_contra eva_108
    have h := h1.2.1
    rw [Valuation.map_add_of_distinct_val (S.w d) eva_108] at h
    exact absurd h (not_lt.2 (le_max_right _ _))
  apply eq_of_first_eq_of_zero_orders
  · exact (Valuation.ne_zero_iff _).2 (wed_100 0)
  · exact (Valuation.ne_zero_iff _).2 (wed_100 1)
  · rw [← S.size d, ← S.size d, hd]
  · exact S.sum_compl_eq_zero_1 _
  · exact S.sum_compl_eq_zero_1 _

theorem log_deriv_div_explicit_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = D x / x - D y / y := by
  unfold exists_integral_adjoint_separator
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem scaled_quadratic_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F)
    (v : Fin 4 → F) (wed_100 : Com_101 D v) :
    v 3 * (indexed_polynomial_row D δ q v - valuation_test_element D δ q v / v 0) * (1 + (v 0 + v 1) / v 3) ^ 2 =
      prime_specialization_of_uniformizer D v + -v 0 / v 1 * (-v 1 / v 3) * map_bilinear_expression D δ q v + -v 1 / v 3 * e2 D δ q v / (-v 0 / v 1) -
        (-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * spe_100 D δ q v / (-v 0 / v 1) := by
  obtain ⟨heq, eva_108, hoff, -⟩ := wed_100
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have hei_103 : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hs : v 2 = -(v 0 + v 1 + v 3) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  unfold indexed_polynomial_row transfer_derivation_bounds valuation_test_element recursive_weight_bound map_bilinear_expression e2 spe_100 prime_specialization_of_uniformizer
  simp only [Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
  generalize gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) = f2
  generalize gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) = map_ring_bifiltration_exp_mul_exp
  generalize gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) = lie_bracket_matrix_intertwine
  rw [log_deriv_div_explicit_2 D h1 h3, log_deriv_div_explicit_2 D (neg_ne_zero.2 h1) h3,
    log_deriv_div_explicit_2 D h0 h1, log_deriv_div_explicit_2 D h2 h3, log_deriv_div_explicit_2 D hei_103 h3,
    log_deriv_div_explicit_2 D (neg_ne_zero.2 hei_103) h1]
  have h_ne_zero_498 : v 0 + v 1 + v 3 ≠ 0 := by
    intro h
    exact h2 (by rw [hs, h, neg_zero])
  rw [hs]
  simp only [map_neg, map_add]
  generalize D (v 0) = d0
  generalize D (v 1) = d1
  generalize D (v 3) = d3
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 3 = c at *
  have hbc : c + (a + b) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem gram_form_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum sec_103 symbol
  ring

theorem log_deriv_neg_arg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  simp [exists_integral_adjoint_separator, neg_div_neg_eq]

theorem log_deriv_mul_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : exists_integral_adjoint_separator D (g * g') = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D g' := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem valuation_four_term_sum_le {F : Type} [Field F] (w : Valuation F Γ) (a b c d : F) (m : Γ)
    (ha : w a ≤ m) (hb : w b ≤ m) (hc : w c ≤ m) (hd : w d ≤ m) : w (a + b + c + d) ≤ m :=
  (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ((w.map_add _ _).trans (max_le ha hb)) hc)) hd)

theorem factor_neg_one_le_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ)
    (U : F) (hU : U ≠ 0) : w (sec_103 D δ (-1) U) ≤ w (exists_integral_adjoint_separator D U) := by
  have blo_104 := (automorphy_factor_neg_bound D w δ h2 hap).1 1 U one_ne_zero hU
  have e : sec_103 D δ 1 U = δ 1 / 2 * exists_integral_adjoint_separator D U := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, Derivation.map_one_eq_zero]
    ring
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have h3 : w (sec_103 D δ 1 U) ≤ w (exists_integral_adjoint_separator D U) := by
    rw [e, map_mul, map_div₀]
    calc w (δ 1) / w 2 * w (exists_integral_adjoint_separator D U) ≤ 1 * w (exists_integral_adjoint_separator D U) := by
          gcongr
          exact div_le_one_of_le₀ h1 zero_le
      _ = w (exists_integral_adjoint_separator D U) := one_mul _
  calc w (sec_103 D δ (-1) U) = w ((sec_103 D δ (-1) U - sec_103 D δ 1 U) + sec_103 D δ 1 U) := by ring_nf
    _ ≤ max _ _ := w.map_add _ _
    _ ≤ w (exists_integral_adjoint_separator D U) := max_le blo_104 h3

theorem dyadic_fiber_estimate_2 (hL : EquivariantRadialContraction) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (wed_100 : Com_101 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_loc_5483 : w (v 0) < w (v 3)) :
    w (-v 0 / v 1 * (-v 1 / v 3) * map_bilinear_expression D δ q v) ≤ w 2 * P D w δ v := by
  have hl := hL K F D v wed_100 w δ q h2 hap hq
  have blo_104 := automorphy_factor_neg_bound D w δ h2 hap
  have h0 := wed_100.ne 0
  have h1 := wed_100.ne 1
  have h3 := wed_100.ne 3
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hA : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h1
  have hAU : -v 0 / v 1 * (-v 1 / v 3) ≠ 0 := mul_ne_zero hA hU
  have eA : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have eB : -v 0 / v 3 = -1 * (-v 0 / v 1 * (-v 1 / v 3)) := by
    field_simp
  have hcU : exists_integral_adjoint_separator D (-v 1 / v 3) = exists_integral_adjoint_separator D (v 1 / v 3) := by
    rw [neg_div, log_deriv_neg_arg]
  have h_loc_24499 : exists_integral_adjoint_separator D (-v 0 / v 1) = exists_integral_adjoint_separator D (v 0 / v 1) := by
    rw [neg_div, log_deriv_neg_arg]
  obtain ⟨M, hM⟩ : ∃ M : Γ, M = max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) := ⟨_, rfl⟩
  have analytic_differentiability_13 : w (exists_integral_adjoint_separator D (-v 1 / v 3)) ≤ M := by
    rw [hcU, hM]
    exact le_max_of_le_right (le_max_right _ _)
  have h_mem_1466 : w (exists_integral_adjoint_separator D (-v 0 / v 1)) ≤ M := by
    rw [h_loc_24499, hM]
    exact le_max_of_le_right (le_max_left _ _)
  have h_loc_12511 : w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)) ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have h_le_1214 : w (sec_103 D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ M := by
    have s1 := blo_104.1 (v 1 / v 3) (-v 0 / v 1) (div_ne_zero h1 h3) hA
    have s2 := blo_104.1 (v 0 / v 1) (v 1 / v 3) (div_ne_zero h0 h1) (div_ne_zero h1 h3)
    have s2' : w (sec_103 D δ (-v 0 / v 1) (v 1 / v 3) - sec_103 D δ (v 0 / v 1) (v 1 / v 3)) ≤ M := by
      rw [neg_div]
      refine s2.trans ?_
      rw [hM]
      exact le_max_of_le_right (le_max_right _ _)
    have s1' : w (sec_103 D δ (-v 1 / v 3) (-v 0 / v 1) - sec_103 D δ (v 1 / v 3) (-v 0 / v 1)) ≤ M := by
      rw [neg_div (v 3) (v 1)]
      exact s1.trans h_mem_1466
    rw [blo_104.2.2.2, Valuation.map_neg]
    calc w (sec_103 D δ (-v 1 / v 3) (-v 0 / v 1))
        = w ((sec_103 D δ (-v 1 / v 3) (-v 0 / v 1) - sec_103 D δ (v 1 / v 3) (-v 0 / v 1)) +
            sec_103 D δ (v 1 / v 3) (-v 0 / v 1)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ M := by
        refine max_le s1' ?_
        rw [blo_104.2.2.2, Valuation.map_neg]
        calc w (sec_103 D δ (-v 0 / v 1) (v 1 / v 3))
            = w ((sec_103 D δ (-v 0 / v 1) (v 1 / v 3) - sec_103 D δ (v 0 / v 1) (v 1 / v 3)) +
                sec_103 D δ (v 0 / v 1) (v 1 / v 3)) := by rw [sub_add_cancel]
          _ ≤ max _ _ := w.map_add _ _
          _ ≤ M := by
            refine max_le s2' ?_
            rw [blo_104.2.2.2, Valuation.map_neg]
            exact h_loc_12511
  have hom1 : exists_integral_adjoint_separator D (-1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  have h_loc_12483 : sec_103 D δ (-v 1 / v 3) (-v 1 / v 3) = 0 := by simp [sec_103, symbol]
  have hs1 : size D w δ (-1) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hom1, map_zero]
    exact max_le ((factor_neg_one_le_log_deriv D w δ h2 hap _ hU).trans analytic_differentiability_13) (max_le zero_le analytic_differentiability_13)
  have det_eq_weight_two_minor : size D w δ (-v 0 / v 1) (-v 1 / v 3) ≤ M :=
    max_le h_le_1214 (max_le h_mem_1466 analytic_differentiability_13)
  have h_le_7763 : size D w δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) ≤ M := by
    unfold size
    have t := blo_104.2.1 (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU
    rw [h_loc_12483, sub_zero] at t
    refine max_le ?_ (max_le ?_ analytic_differentiability_13)
    · calc w (sec_103 D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3))
          = w ((sec_103 D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
                sec_103 D δ (-v 0 / v 1) (-v 1 / v 3)) +
              sec_103 D δ (-v 0 / v 1) (-v 1 / v 3)) := by rw [sub_add_cancel]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ M := max_le (t.trans analytic_differentiability_13) h_le_1214
    · rw [log_deriv_mul_6 D _ _ hA hU]
      exact (w.map_add _ _).trans (max_le h_mem_1466 analytic_differentiability_13)
  have h_le_1065 : size D w δ (-v 1 / v 3) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [h_loc_12483, map_zero]
    exact max_le zero_le (max_le analytic_differentiability_13 analytic_differentiability_13)
  have T1 := (hl (-1) (-v 1 / v 3) (-v 0 / v 1 * (-v 1 / v 3)) (neg_ne_zero.2 one_ne_zero) hU hAU).1
  have adjoint_translation_formula := (hl (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU).1
  have h_loc_20250 := (hl 1 (-v 1 / v 3) 1 one_ne_zero hU one_ne_zero).2
  have mono : ∀ a : Γ, a ≤ M → w 2 * a ^ 2 ≤ w 2 * M ^ 2 :=
    fun a ha => mul_le_mul_right (pow_le_pow_left' ha 2) _
  have he1 : map_bilinear_expression D δ q v =
      (gram_form_eq_quadratic_of_sum D δ q (-1 * (-v 0 / v 1 * (-v 1 / v 3))) (-v 1 / v 3) - gram_form_eq_quadratic_of_sum D δ q (-1) (-v 1 / v 3) -
          gram_form_eq_quadratic_of_sum D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3)) +
        (gram_form_eq_quadratic_of_sum D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
          gram_form_eq_quadratic_of_sum D δ q (-v 0 / v 1) (-v 1 / v 3) -
          gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-v 1 / v 3)) +
        (gram_form_eq_quadratic_of_sum D δ q (-1) (-v 1 / v 3) - exists_integral_adjoint_separator D (-v 1 / v 3) ^ 2) +
        (gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-v 1 / v 3) - exists_integral_adjoint_separator D (-v 1 / v 3) ^ 2) := by
    unfold map_bilinear_expression
    rw [eA, eB, gram_form_swap D δ q (-v 1 / v 3) (-1 * (-v 0 / v 1 * (-v 1 / v 3))),
      gram_form_swap D δ q (-v 1 / v 3) (-v 0 / v 1)]
    ring
  have he : w (map_bilinear_expression D δ q v) ≤ w 2 * M ^ 2 := by
    rw [he1]
    exact valuation_four_term_sum_le w _ _ _ _ _ (T1.trans (mono _ (max_le hs1 h_le_7763)))
      (adjoint_translation_formula.trans (mono _ (max_le det_eq_weight_two_minor h_le_1065))) (h_loc_20250.1.trans (mono _ analytic_differentiability_13)) (h_loc_20250.2.1.trans (mono _ analytic_differentiability_13))
  have hρ : w (-v 0 / v 1 * (-v 1 / v 3)) = w (v 0) / w (v 3) := by
    rw [map_mul, map_div₀, map_div₀, Valuation.map_neg, Valuation.map_neg, hei_103,
      div_self ((Valuation.ne_zero_iff w).2 h1), one_mul]
  rw [Valuation.map_mul w (-v 0 / v 1 * (-v 1 / v 3)), hρ]
  unfold P
  rw [← hM]
  calc w (v 0) / w (v 3) * w (map_bilinear_expression D δ q v) ≤ w (v 0) / w (v 3) * (w 2 * M ^ 2) :=
        mul_le_mul_right he _
    _ = w 2 * (w (v 0) / w (v 3) * M ^ 2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (le_max_right _ _) _

theorem log_deriv_neg_cancel {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  simp [exists_integral_adjoint_separator, neg_div_neg_eq]

theorem factor_sign_change_le_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (g h : F) (hg : g ≠ 0)
    (hh : h ≠ 0) :
    w (sec_103 D δ (-g) (-h)) ≤ max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) := by
  obtain ⟨hJs, -, -, h_loc_2793⟩ := automorphy_factor_neg_bound D w δ h2 hap
  have e1 := hJs g (-h) hg (neg_ne_zero.2 hh)
  have e2 := hJs h g hh hg
  rw [log_deriv_neg_cancel] at e1
  have hsplit : sec_103 D δ (-g) (-h) = (sec_103 D δ (-g) (-h) - sec_103 D δ g (-h))
      + (-(sec_103 D δ (-h) g - sec_103 D δ h g)) + sec_103 D δ g h := by
    linear_combination h_loc_2793 g (-h) - h_loc_2793 g h
  rw [hsplit]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (le_max_left _ _))
  · exact e1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Valuation.map_neg]
    exact e2.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem dyadic_pair_estimate (hL : EquivariantRadialContraction) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (wed_100 : Com_101 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_loc_5483 : w (v 0) < w (v 3)) :
    w (prime_specialization_of_uniformizer D v) ≤ w 2 * P D w δ v ∧ w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have eva_108 := wed_100.ne
  have hv1 : v 1 ≠ 0 := eva_108 1
  have h_loc_21736 : v 1 / v 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_loc_23187 : v 0 / v 1 ≠ 0 := div_ne_zero (eva_108 0) (eva_108 1)
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 1)
  have hU : w (-v 1 / v 3) = w (v 0) / w (v 3) := by rw [map_div₀, Valuation.map_neg, ← hei_103]
  have hA1 : w (v 0 / v 1) = 1 := by rw [map_div₀, hei_103, div_self hw1]
  have hA : w (-v 0 / v 1) = 1 := by rw [neg_div, Valuation.map_neg, hA1]
  have hunit := normalized_pair_sum_unit w v wed_100.eq (eva_108 3) h23
  have h_loc_20177 : P D w δ v = max (w (exists_integral_adjoint_separator D (v 1 / v 3)) *
      max (w (v 0) / w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 0 / v 1))))
      (w (v 0) / w (v 3) * max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) ^ 2) := rfl
  constructor
  · unfold prime_specialization_of_uniformizer
    rw [map_mul, map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hx : w (-v 1 / v 3 * exists_integral_adjoint_separator D (v 1 / v 3)) = w (v 0) / w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) := by
      rw [map_mul, hU]
    have hy : w ((1 + (v 0 + v 1) / v 3) * exists_integral_adjoint_separator D (v 0 / v 1)) = w (exists_integral_adjoint_separator D (v 0 / v 1)) := by
      rw [map_mul, hunit, one_mul]
    have hsub : w (-v 1 / v 3 * exists_integral_adjoint_separator D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * exists_integral_adjoint_separator D (v 0 / v 1)) ≤
        max (w (v 0) / w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3))) (w (exists_integral_adjoint_separator D (v 0 / v 1))) :=
      (w.map_sub _ _).trans (le_of_eq (by rw [hx, hy]))
    refine (mul_le_mul_right hsub _).trans ?_
    rw [h_loc_20177]
    exact le_max_left _ _
  · have hg : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (eva_108 1)) (eva_108 3)
    have hh : -(v 0 + v 1) / v 1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (wed_100.off 0 1 (by decide))) (eva_108 1)
    have bounded_field_representation_one : 1 + -(v 0 + v 1) / v 1 = -(v 0 / v 1) := by
      field_simp
      ring
    have h_loc_89 : w (-(v 0 + v 1) / v 1) ≤ 1 := by
      rw [show -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 by field_simp; ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg, hA1]
      · rw [map_one]
    have hS := (hL K F D v wed_100 w δ q h2 hap hq (-v 1 / v 3) (-(v 0 + v 1) / v 1) (-v 1 / v 3)
      hg hh hg).2.2.2 h_loc_89 (by rw [bounded_field_representation_one, Valuation.map_neg, hA1])
    have hS' : w (e2 D δ q v) ≤ w 2 * max (w (sec_103 D δ (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)))
        (w (exists_integral_adjoint_separator D (-v 1 / v 3))) * w (exists_integral_adjoint_separator D (-v 1 / v 3)) := hS
    rw [bounded_field_representation_one, neg_div, log_deriv_neg_cancel] at hS'
    have blo_104 := factor_sign_change_le_max D w δ h2 hap (v 1 / v 3) (v 0 / v 1) h_loc_21736 h_loc_23187
    have com_102 : w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) =
        w (v 0) / w (v 3) * w (e2 D δ q v) := by
      rw [map_div₀, map_mul, hU, hA, div_one]
    have hM1 : max (w (sec_103 D δ (-(v 1 / v 3)) (-(v 0 / v 1)))) (w (exists_integral_adjoint_separator D (v 1 / v 3))) ≤
        max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) :=
      max_le (blo_104.trans (max_le (le_max_left _ _)
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hM2 : w (exists_integral_adjoint_separator D (v 1 / v 3)) ≤
        max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [com_102, h_loc_20177]
    refine (mul_le_mul_right (hS'.trans (mul_le_mul' (mul_le_mul_right hM1 _) hM2)) _).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [sq]
    ac_rfl

theorem gram_form_flip {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum sec_103 symbol
  ring

theorem log_derivative_neg_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem valuation_le_max_sub_1 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) :
    w a ≤ max (w (a - b)) (w b) := by
  simpa using w.map_add (a - b) b

theorem mul_max_le (a b c X : Γ) (hb : a * b ≤ X) (hc : a * c ≤ X) :
    a * max b c ≤ X := by
  rcases max_choice b c with e | e <;> rw [e] <;> assumption

theorem dyadic_quadratic_estimate_4 (hL : EquivariantRadialContraction) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) (wed_100 : Com_101 D v)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (g U : F) (hg : g ≠ 0) (hU : U ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q U (g * U) - gram_form_eq_quadratic_of_sum D δ q U g - exists_integral_adjoint_separator D U ^ 2) ≤
      w 2 * max (size D w δ g U) (w (exists_integral_adjoint_separator D U)) ^ 2 := by
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := hL K F D v wed_100 w δ q h2 hap hq g U U hg hU hU
  have h_loc_12483 : size D w δ U U = w (exists_integral_adjoint_separator D U) := by
    simp only [size, sec_103, symbol, sub_self, zero_div, map_zero, max_self]
    exact max_eq_right zero_le
  rw [h_loc_12483] at c1
  have e : gram_form_eq_quadratic_of_sum D δ q U (g * U) - gram_form_eq_quadratic_of_sum D δ q U g - exists_integral_adjoint_separator D U ^ 2 =
      (gram_form_eq_quadratic_of_sum D δ q (g * U) U - gram_form_eq_quadratic_of_sum D δ q g U - gram_form_eq_quadratic_of_sum D δ q U U) +
        (gram_form_eq_quadratic_of_sum D δ q U U - exists_integral_adjoint_separator D U ^ 2) := by
    rw [gram_form_flip D δ q U (g * U), gram_form_flip D δ q U g]
    ring
  rw [e]
  refine (Valuation.map_add w _ _).trans (max_le c1 (curve_point_vanishing_of_fiber_hypotheses.trans ?_))
  gcongr
  exact le_max_right _ _

theorem dyadic_size_estimate (hL : EquivariantRadialContraction) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (wed_100 : Com_101 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_loc_5483 : w (v 0) < w (v 3)) :
    w ((-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * spe_100 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have n0 := wed_100.ne 0
  have n1 := wed_100.ne 1
  have polynomial_bound_by_sixth_power := wed_100.ne 3
  have h_ne_zero_399 : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  obtain ⟨complex_sequence_estimate, -, continuous_derivative_bound_3, orthogonal_projection_differential_condition⟩ := automorphy_factor_neg_bound D w δ h2 hap
  have hb : (v 0 + v 1) / v 3 = (-(v 0 + v 1) / v 1) * (-v 1 / v 3) := by
    field_simp
  have hA1 : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have weighted_polynomial_element_1 : -(v 0 + v 1) / v 1 = -v 0 / v 1 - 1 := by
    field_simp
    ring
  have arithmetic_lie_lift : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h_ne_zero_399) n1
  have n746359 : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) n1
  have number_field_pair_height : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) polynomial_bound_by_sixth_power
  have h_le_14 : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have h_ne_zero_1115 : v 1 / v 3 ≠ 0 := div_ne_zero n1 polynomial_bound_by_sixth_power
  have tez_100 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 n1
  have h_loc_9225 : w (-v 0 / v 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, hei_103, div_self tez_100]
  have differential_height_of_truncation : w (-v 1 / v 3) = w (v 0) / w (v 3) := by
    rw [map_div₀, Valuation.map_neg, hei_103]
  have exists_compatible_valuation_family : w (-(v 0 + v 1) / v 1) ≤ 1 := by
    rw [weighted_polynomial_element_1]
    refine (Valuation.map_sub w _ _).trans ?_
    rw [h_loc_9225, map_one, max_self]
  have h_loc_22211 : exists_integral_adjoint_separator D (-v 1 / v 3) = exists_integral_adjoint_separator D (v 1 / v 3) := by
    rw [neg_div, log_derivative_neg_eq]
  have h_loc_23939 : exists_integral_adjoint_separator D (-v 0 / v 1) = exists_integral_adjoint_separator D (v 0 / v 1) := by
    rw [neg_div, log_derivative_neg_eq]
  have h_le_8667 : w (sec_103 D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) := by
    rw [orthogonal_projection_differential_condition, Valuation.map_neg, neg_div, neg_div]
    have a1 := complex_sequence_estimate (v 1 / v 3) (-(v 0 / v 1)) h_ne_zero_1115 (neg_ne_zero.2 h_le_14)
    have a2 := complex_sequence_estimate (v 0 / v 1) (v 1 / v 3) h_le_14 h_ne_zero_1115
    rw [log_derivative_neg_eq] at a1
    have evr_100 : w (sec_103 D δ (v 1 / v 3) (-(v 0 / v 1))) = w (sec_103 D δ (-(v 0 / v 1)) (v 1 / v 3)) := by
      rw [orthogonal_projection_differential_condition, Valuation.map_neg]
    have blm_100 : w (sec_103 D δ (v 0 / v 1) (v 1 / v 3)) = w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)) := by
      rw [orthogonal_projection_differential_condition, Valuation.map_neg]
    refine (valuation_le_max_sub_1 w _ (sec_103 D δ (v 1 / v 3) (-(v 0 / v 1)))).trans (max_le ?_ ?_)
    · exact a1.trans (le_max_of_le_right (le_max_left _ _))
    · rw [evr_100]
      refine (valuation_le_max_sub_1 w _ (sec_103 D δ (v 0 / v 1) (v 1 / v 3))).trans (max_le ?_ ?_)
      · exact a2.trans (le_max_of_le_right (le_max_right _ _))
      · rw [blm_100]
        exact le_max_left _ _
  have h_loc_11046 : w (-(v 0 + v 1) / v 1) * w (exists_integral_adjoint_separator D (-v 1 / v 3)) ≤
      max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) := by
    rw [h_loc_22211]
    exact (mul_le_of_le_one_left' exists_compatible_valuation_family).trans (le_max_of_le_right (le_max_right _ _))
  have linear_approximation_filter : w (-(v 0 + v 1) / v 1) * w (exists_integral_adjoint_separator D (-(v 0 + v 1) / v 1)) ≤
      max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) := by
    have e : -(v 0 + v 1) / v 1 * exists_integral_adjoint_separator D (-(v 0 + v 1) / v 1) = -v 0 / v 1 * exists_integral_adjoint_separator D (-v 0 / v 1) := by
      unfold exists_integral_adjoint_separator
      rw [mul_div_cancel₀ _ arithmetic_lie_lift, mul_div_cancel₀ _ n746359, weighted_polynomial_element_1, map_sub, Derivation.map_one_eq_zero,
        sub_zero]
    rw [← map_mul, e, map_mul, h_loc_9225, one_mul, h_loc_23939]
    exact le_max_of_le_right (le_max_left _ _)
  have integral_matrix_hypotheses_transfer : w (-(v 0 + v 1) / v 1) * w (sec_103 D δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) ≤
      max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) := by
    have t := continuous_derivative_bound_3 (-(v 0 + v 1) / v 1) (-v 1 / v 3) arithmetic_lie_lift (by rw [hA1]; exact n746359) number_field_pair_height exists_compatible_valuation_family
    rw [hA1, h_loc_22211] at t
    rw [← map_mul]
    refine (valuation_le_max_sub_1 w _ (-v 0 / v 1 * sec_103 D δ (-v 0 / v 1) (-v 1 / v 3))).trans
      (max_le ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]
      exact t.trans (le_max_of_le_right (le_max_right _ _))
    · rw [map_mul, h_loc_9225, one_mul]
      exact h_le_8667
  have integer_component_hom : w (-(v 0 + v 1) / v 1) * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3))
      (w (exists_integral_adjoint_separator D (-v 1 / v 3))) ≤
      max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) := by
    refine mul_max_le _ _ _ _ ?_ h_loc_11046
    exact mul_max_le _ _ _ _ integral_matrix_hypotheses_transfer (mul_max_le _ _ _ _ linear_approximation_filter h_loc_11046)
  have E := dyadic_quadratic_estimate_4 hL D v wed_100 w δ q h2 hap hq _ _ arithmetic_lie_lift number_field_pair_height
  unfold spe_100
  rw [hb, map_div₀, h_loc_9225, div_one, map_mul, map_mul, map_pow, differential_height_of_truncation]
  calc w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        w (gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1 * (-v 1 / v 3)) -
          gram_form_eq_quadratic_of_sum D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - exists_integral_adjoint_separator D (-v 1 / v 3) ^ 2)
      ≤ w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        (w 2 * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (exists_integral_adjoint_separator D (-v 1 / v 3))) ^ 2) := by
        gcongr
    _ = w 2 * (w (v 0) / w (v 3) * (w (-(v 0 + v 1) / v 1) *
        max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (exists_integral_adjoint_separator D (-v 1 / v 3)))) ^ 2) := by
        rw [mul_pow]
        ac_rfl
    _ ≤ w 2 * (w (v 0) / w (v 3) * max (w (sec_103 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3)))) ^ 2) := by
        gcongr
    _ ≤ w 2 * P D w δ v := by
        gcongr
        exact le_max_right _ _

theorem valuation_le_max_sub {F : Type} [Field F] (w : Valuation F Γ) (a c : F) :
    w a ≤ max (w c) (w (a - c)) := by
  have := w.map_add c (a - c)
  rwa [add_sub_cancel] at this

theorem log_deriv_neg_apply {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  simp only [exists_integral_adjoint_separator, map_neg, neg_div_neg_eq]

theorem log_deriv_product_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : exists_integral_adjoint_separator D (g * g') = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D g' := by
  simp only [exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem factor_self_eq_zero_of_skew {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) (h4 : ∀ g h : F, sec_103 D δ g h = -sec_103 D δ h g) : sec_103 D δ g g = 0 := by
  by_cases h : (2 : F) = 0
  · simp [sec_103, h]
  · have e := h4 g g
    have : 2 * sec_103 D δ g g = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h

theorem unit_shift_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) (hy1 : -y - 1 ≠ 0) (hwy : w y = 1) :
    w (-y - 1) * size D w δ (-x) ((-y - 1) * -x) ≤
      max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D y)) (w (exists_integral_adjoint_separator D x))) := by
  obtain ⟨complex_sequence_estimate, mutual_dependence_and_separation_1, continuous_derivative_bound_3, orthogonal_projection_differential_condition⟩ := automorphy_factor_neg_bound D w δ h2 hap
  have hU : -x ≠ 0 := neg_ne_zero.2 hx
  have hA : -y ≠ 0 := neg_ne_zero.2 hy
  have h_le_3732 : w (-y - 1) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_neg, hwy]
    · rw [w.map_one]
  set M := max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D y)) (w (exists_integral_adjoint_separator D x))) with hM
  have h_loc_11205 : w (exists_integral_adjoint_separator D (-x)) ≤ M := by
    rw [log_deriv_neg_apply]; exact le_max_of_le_right (le_max_right _ _)
  have isa_101 : w (exists_integral_adjoint_separator D (-y)) ≤ M := by
    rw [log_deriv_neg_apply]; exact le_max_of_le_right (le_max_left _ _)
  have hcU : w (-y - 1) * w (exists_integral_adjoint_separator D (-x)) ≤ M := (mul_le_of_le_one_left' h_le_3732).trans h_loc_11205
  have eval_to_adjoin : w (sec_103 D δ (-y) (-x)) ≤ M := by
    have e1 : sec_103 D δ (-y) (-x) = -sec_103 D δ (-x) (-y) := orthogonal_projection_differential_condition _ _
    have shifted_commutator_sandwich_eq_zero := complex_sequence_estimate x (-y) hx hA
    have mul_106 := complex_sequence_estimate y x hy hx
    have e2 : sec_103 D δ x (-y) = -sec_103 D δ (-y) x := orthogonal_projection_differential_condition _ _
    have spe_100 : sec_103 D δ y x = -sec_103 D δ x y := orthogonal_projection_differential_condition _ _
    rw [e1, Valuation.map_neg]
    refine (valuation_le_max_sub w _ (sec_103 D δ x (-y))).trans (max_le ?_ (shifted_commutator_sandwich_eq_zero.trans isa_101))
    rw [e2, Valuation.map_neg]
    refine (valuation_le_max_sub w _ (sec_103 D δ y x)).trans (max_le ?_ (mul_106.trans ?_))
    · rw [spe_100, Valuation.map_neg]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_right _ _)
  have sh : w ((-y - 1) * sec_103 D δ (-y - 1) (-x)) ≤ M := by
    have k := continuous_derivative_bound_3 (-y - 1) (-x) hy1 (by rw [show 1 + (-y - 1) = -y by ring]; exact hA) hU h_le_3732
    rw [show 1 + (-y - 1) = -y by ring] at k
    refine (valuation_le_max_sub w _ (-y * sec_103 D δ (-y) (-x))).trans (max_le ?_ ?_)
    · rw [w.map_mul, Valuation.map_neg, hwy, one_mul]; exact eval_to_adjoin
    · rw [Valuation.map_sub_swap]; exact k.trans h_loc_11205
  have hj : w (-y - 1) * w (sec_103 D δ (-x) ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, orthogonal_projection_differential_condition, mul_neg, Valuation.map_neg]
    have k := mutual_dependence_and_separation_1 (-y - 1) (-x) (-x) hy1 hU hU
    rw [factor_self_eq_zero_of_skew D δ (-x) orthogonal_projection_differential_condition, sub_zero] at k
    refine (valuation_le_max_sub w _ ((-y - 1) * sec_103 D δ (-y - 1) (-x))).trans (max_le sh ?_)
    rw [← mul_sub, w.map_mul]
    exact (mul_le_mul' le_rfl k).trans hcU
  have hb : w (-y - 1) * w (exists_integral_adjoint_separator D ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, log_deriv_product_2 D _ _ hy1 hU, mul_add]
    refine w.map_add_le ?_ (by rw [w.map_mul]; exact hcU)
    have e : (-y - 1) * exists_integral_adjoint_separator D (-y - 1) = -y * exists_integral_adjoint_separator D (-y) := by
      simp only [exists_integral_adjoint_separator, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [e, w.map_mul, Valuation.map_neg, hwy, one_mul]
    exact isa_101
  unfold size
  rw [mul_max, mul_max]
  exact max_le hj (max_le hcU hb)

theorem directional_bound_of_exists (hA : NaturalScalarFamilyCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (wed_100 : Com_101 D v) (S : DirectionalValuationData 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
    (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hei_103 : S.wei_121 (v 0) = S.wei_121 (v 1)) (h23 : S.wei_121 (v 2) = S.wei_121 (v 3)) (h_loc_5483 : S.wei_121 (v 0) < S.wei_121 (v 3)) :
    S.wei_121 (v 3 * (valuation_test_element D S.δ0 q0 v / v 0 - valuation_test_element D (S.δ d) (q d) v / v 0)) ≤ S.wei_121 2 * P D S.wei_121 S.δ0 v := by
  have n0 := wed_100.ne 0
  have n1 := wed_100.ne 1
  have polynomial_bound_by_sixth_power := wed_100.ne 3
  have h_ne_zero_399 : v 0 + v 1 ≠ 0 := wed_100.off 0 1 (by decide)
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have hap : WeightedFiberEstimate 2 S.wei_121 S.δ0 := S.mul_vec_projection
  have h_loc_10578 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) polynomial_bound_by_sixth_power
  have analytic_polynomial_condition_of_special_linear : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero h_ne_zero_399 polynomial_bound_by_sixth_power
  have huniq := hA.2.2.2 K F D v wed_100 S q0 q hB tan_101 hq d (-v 1 / v 3) ((v 0 + v 1) / v 3) h_loc_10578 analytic_polynomial_condition_of_special_linear
  have hunit : S.wei_121 (1 + (v 0 + v 1) / v 3) = 1 := normalized_pair_sum_unit S.wei_121 v wed_100.eq polynomial_bound_by_sixth_power h23
  have e1 : v 3 * (valuation_test_element D S.δ0 q0 v / v 0 - valuation_test_element D (S.δ d) (q d) v / v 0) =
      v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 *
        (gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) / (1 + (v 0 + v 1) / v 3) ^ 2 := by
    simp only [valuation_test_element]
    ring
  have e2 : v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 =
      v 1 / v 0 * (v 1 / v 3) * (-(v 0 + v 1) / v 1) ^ 2 := by
    field_simp
  have hy : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero n1 polynomial_bound_by_sixth_power
  have common_divisor_coordinates : -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 := by field_simp; ring
  have log_104 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have antilinear_part_eq : (v 0 + v 1) / v 3 = (-(v 0 / v 1) - 1) * -(v 1 / v 3) := by field_simp; ring
  have hy1 : -(v 0 / v 1) - 1 ≠ 0 := by rw [← common_divisor_coordinates]; exact div_ne_zero (neg_ne_zero.2 h_ne_zero_399) n1
  have hwy : S.wei_121 (v 0 / v 1) = 1 := by
    rw [map_div₀, hei_103, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have log_height_le_of_size_bound := unit_shift_valuation_bound D S.wei_121 S.δ0 h2 hap (v 1 / v 3) (v 0 / v 1) hx hy hy1 hwy
  rw [← antilinear_part_eq, ← common_divisor_coordinates, ← log_104] at log_height_le_of_size_bound
  rw [e1, e2, map_div₀, map_pow, hunit, one_pow, div_one, map_mul, map_mul, map_mul, map_pow]
  have r1 : S.wei_121 (v 1 / v 0) = 1 := by
    rw [map_div₀, hei_103, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have r2 : S.wei_121 (v 1 / v 3) = S.wei_121 (v 0) / S.wei_121 (v 3) := by rw [map_div₀, hei_103]
  rw [r1, r2, one_mul, Valuation.map_sub_swap]
  set M := max (S.wei_121 (sec_103 D S.δ0 (v 1 / v 3) (v 0 / v 1)))
    (max (S.wei_121 (exists_integral_adjoint_separator D (v 0 / v 1))) (S.wei_121 (exists_integral_adjoint_separator D (v 1 / v 3)))) with hM
  set ρ := S.wei_121 (v 0) / S.wei_121 (v 3)
  set hw := S.wei_121 (-(v 0 + v 1) / v 1)
  set sz := size D S.wei_121 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)
  calc ρ * hw ^ 2 * S.wei_121 (gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          gram_form_eq_quadratic_of_sum D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3))
      ≤ ρ * hw ^ 2 * (S.wei_121 2 * sz ^ 2) := mul_le_mul' le_rfl huniq
    _ = S.wei_121 2 * (ρ * (hw * sz) * (hw * sz)) := by rw [sq, sq]; ac_rfl
    _ ≤ S.wei_121 2 * (ρ * M * M) := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl log_height_le_of_size_bound) log_height_le_of_size_bound)
    _ = S.wei_121 2 * (ρ * M ^ 2) := by rw [sq, mul_assoc]
    _ ≤ S.wei_121 2 * P D S.wei_121 S.δ0 v := mul_le_mul' le_rfl (le_max_right _ _)

theorem log_derivative_invariant_under_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_mul_eq_add_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x * y) = exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem factor_self_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : sec_103 D δ g g = 0 := by
  simp [sec_103, symbol]

theorem mul_max_eq_max_mul (a b c : Γ) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_right h a)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_right h a)]

theorem max_sq_eq_max_sq (a b : Γ) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]

theorem factor_bound_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (symmetric_shear_conjugation g1 : F)
    (hg0 : symmetric_shear_conjugation ≠ 0) (hg1 : g1 ≠ 0) :
    w (sec_103 D δ g1 symmetric_shear_conjugation) ≤
      max (w (sec_103 D δ (-g1) (-(symmetric_shear_conjugation * g1)))) (max (w (exists_integral_adjoint_separator D symmetric_shear_conjugation)) (w (exists_integral_adjoint_separator D g1))) := by
  obtain ⟨hJ1, hJ2, -, differential_compatibility_5⟩ := automorphy_factor_neg_bound D w δ h2 hap
  have hP : symmetric_shear_conjugation * g1 ≠ 0 := mul_ne_zero hg0 hg1
  have h_mem_119 : -(symmetric_shear_conjugation * g1) ≠ 0 := neg_ne_zero.2 hP
  have hW : w (exists_integral_adjoint_separator D (-(symmetric_shear_conjugation * g1))) ≤ max (w (exists_integral_adjoint_separator D symmetric_shear_conjugation)) (w (exists_integral_adjoint_separator D g1)) := by
    rw [log_derivative_invariant_under_neg, log_deriv_mul_eq_add_1 D _ _ hg0 hg1]
    exact w.map_add _ _
  have e : sec_103 D δ g1 symmetric_shear_conjugation = sec_103 D δ (-g1) (-(symmetric_shear_conjugation * g1)) -
      (sec_103 D δ (-g1) (-(symmetric_shear_conjugation * g1)) - sec_103 D δ g1 (-(symmetric_shear_conjugation * g1))) +
      (sec_103 D δ (-(symmetric_shear_conjugation * g1)) g1 - sec_103 D δ (symmetric_shear_conjugation * g1) g1) +
      (sec_103 D δ (symmetric_shear_conjugation * g1) g1 - sec_103 D δ symmetric_shear_conjugation g1 - sec_103 D δ g1 g1) := by
    rw [differential_compatibility_5 g1 symmetric_shear_conjugation, differential_compatibility_5 (-(symmetric_shear_conjugation * g1)) g1, factor_self_eq_zero]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (le_max_left _ _) ?_) ?_) ?_
  · exact le_max_of_le_right ((hJ1 g1 _ hg1 h_mem_119).trans hW)
  · exact le_max_of_le_right ((hJ1 _ g1 hP hg1).trans (le_max_right _ _))
  · exact le_max_of_le_right ((hJ2 symmetric_shear_conjugation g1 g1 hg0 hg1 hg1).trans (le_max_right _ _))

theorem factor_bound_of_log_deriv_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : QuadraticValuationEstimates w δ q) (U W : F) (M : Γ)
    (analytic_differentiability_13 : w (exists_integral_adjoint_separator D U) ≤ M) (analytic_condition_9 : w (exists_integral_adjoint_separator D W) ≤ M) :
    w (sec_103 D δ U W) ^ 2 ≤ max (w (gram_form_eq_quadratic_of_sum D δ q U W)) (M ^ 2) := by
  have hb : ∀ g : F, w (q g / g ^ 2) ≤ 1 := by
    intro g
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hq.bound g) zero_le
  have e : sec_103 D δ U W ^ 2 = gram_form_eq_quadratic_of_sum D δ q U W -
      (q U / U ^ 2 * exists_integral_adjoint_separator D W ^ 2 + q W / W ^ 2 * exists_integral_adjoint_separator D U ^ 2 + exists_integral_adjoint_separator D U * exists_integral_adjoint_separator D W) := by
    unfold gram_form_eq_quadratic_of_sum
    ring
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb U) (pow_le_pow_left' analytic_condition_9 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb W) (pow_le_pow_left' analytic_differentiability_13 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, pow_two]
    exact mul_le_mul' analytic_differentiability_13 analytic_condition_9

theorem nested_max_estimate (h_loc_11205 isa_101 is_adic_complete_span_singleton ρ eval_to_adjoin t f X : Γ) (h_inj_43 : eval_to_adjoin ≤ max t (max isa_101 h_loc_11205))
    (hsq : t ^ 2 ≤ max f (max isa_101 h_loc_11205 ^ 2)) (hf : ρ * f ≤ max X (h_loc_11205 * max isa_101 is_adic_complete_span_singleton)) :
    max (h_loc_11205 * max (ρ * h_loc_11205) isa_101) (ρ * max eval_to_adjoin (max isa_101 h_loc_11205) ^ 2) ≤
      max (max (h_loc_11205 * isa_101) (h_loc_11205 * is_adic_complete_span_singleton)) (max (ρ * max isa_101 h_loc_11205 ^ 2) X) := by
  have hM : ρ * max isa_101 h_loc_11205 ^ 2 ≤ max (max (h_loc_11205 * isa_101) (h_loc_11205 * is_adic_complete_span_singleton)) (max (ρ * max isa_101 h_loc_11205 ^ 2) X) :=
    le_max_of_le_right (le_max_left _ _)
  have hF : ρ * f ≤ max (max (h_loc_11205 * isa_101) (h_loc_11205 * is_adic_complete_span_singleton)) (max (ρ * max isa_101 h_loc_11205 ^ 2) X) := by
    refine hf.trans (max_le (le_max_of_le_right (le_max_right _ _)) ?_)
    rw [mul_max_eq_max_mul]
    exact le_max_left _ _
  apply max_le
  · rw [mul_max_eq_max_mul]
    apply max_le
    · rw [mul_left_comm, ← pow_two]
      exact (mul_le_mul_right (pow_le_pow_left' (le_max_right _ _) 2) ρ).trans hM
    · exact le_max_of_le_left (le_max_left _ _)
  · have h1 : max eval_to_adjoin (max isa_101 h_loc_11205) ^ 2 ≤ max f (max isa_101 h_loc_11205 ^ 2) := by
      refine (pow_le_pow_left' (max_le h_inj_43 (le_max_right _ _)) 2).trans ?_
      rw [max_sq_eq_max_sq]
      exact max_le hsq (le_max_right _ _)
    refine (mul_le_mul_right h1 ρ).trans ?_
    rw [mul_max_eq_max_mul]
    exact max_le hF hM

theorem dyadic_quadratic_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (wed_100 : Com_101 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (h23 : w (v 2) = w (v 3)) : P D w δ v ≤ B D w δ q v := by
  have eva_108 := wed_100.ne
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2n := eva_108 2
  have h3 := eva_108 3
  have hg0 : v 0 / v 1 ≠ 0 := div_ne_zero h0 h1
  have hg1 : v 1 / v 3 ≠ 0 := div_ne_zero h1 h3
  have h_loc_4569 : -v 0 / v 3 = -(v 0 / v 1 * (v 1 / v 3)) := by field_simp
  have h_mem_1269 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have h_loc_12741 : transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) =
      gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) := by
    simp only [transfer_derivation_bounds, Function.comp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide)
        (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    rw [h_mem_1269, h_loc_4569]
  have hW : w (exists_integral_adjoint_separator D (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3))) := by
    rw [log_derivative_invariant_under_neg, log_deriv_mul_eq_add_1 D _ _ hg0 hg1]
    exact w.map_add _ _
  have analytic_differentiability_13 : w (exists_integral_adjoint_separator D (-(v 1 / v 3))) ≤ max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3))) := by
    rw [log_derivative_invariant_under_neg]
    exact le_max_right _ _
  have h_inj_43 := factor_bound_of_nonzero D w δ h2 hap _ _ hg0 hg1
  have hsq := factor_bound_of_log_deriv_le D w δ q hq _ _ _ analytic_differentiability_13 hW
  have hE : v 3 * indexed_polynomial_row D δ q v =
      v 0 / v 3 * gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 +
        exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v * (v 3 / v 2) := by
    unfold indexed_polynomial_row
    rw [h_loc_12741]
    field_simp
  have h32 : w (v 3 / v 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 h3)]
  have length_condition : w (recursive_weight_bound D v) ≤ max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 2 / v 3))) := by
    unfold recursive_weight_bound
    exact w.map_add _ _
  have hf : w (v 0) / w (v 3) * w (gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (v 3 * indexed_polynomial_row D δ q v))
        (w (exists_integral_adjoint_separator D (v 1 / v 3)) * max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 2 / v 3)))) := by
    have e2 : v 0 / v 3 * gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 =
        v 3 * indexed_polynomial_row D δ q v - exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v * (v 3 / v 2) := by
      rw [hE]
      ring
    rw [← map_div₀]
    calc _ = w (v 0 / v 3 * gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) *
          (v 3 / v 2) ^ 2) := by rw [map_mul, map_mul, map_pow, h32, one_pow, mul_one]
      _ ≤ _ := by
        rw [e2]
        refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
        rw [map_mul, map_mul, h32, mul_one]
        exact mul_le_mul_right length_condition _
  unfold P B
  exact nested_max_estimate _ _ _ _ _ _ _ _ h_inj_43 hsq hf

theorem scaled_height_le_two_pow_four {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) (has_normalized_inverse_data : Γ) (hX : w (v 3 * X) ≤ w 2 * has_normalized_inverse_data) :
    exists_fixed_tripotent_of_idempotent w v X ≤ w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * has_normalized_inverse_data ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100 3)
  have key : w ((∏ i, v i) ^ 2 * X ^ 7 / v 0) = (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 := by
    simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← hei_103, h23]
    have e1 : (w (v 0) * w (v 0) * w (v 3) * w (v 3)) ^ 2 * w X ^ 7 / w (v 0) =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_eq_iff hx]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    have e2 : (w (v 0) / w (v 3)) ^ 3 * (w (v 3) * w X) ^ 7 =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e1, e2]
  have step : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 ≤
      w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * has_normalized_inverse_data ^ 7) := by
    calc (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7
        ≤ (w (v 0) / w (v 3)) ^ 3 * (w 2 * has_normalized_inverse_data) ^ 7 := by gcongr
      _ = w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * has_normalized_inverse_data ^ 7) := by
        rw [mul_pow]; exact mul_left_comm _ _ _
  unfold exists_fixed_tripotent_of_idempotent
  rw [key]
  calc ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7
      ≤ (w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * has_normalized_inverse_data ^ 7)) ^ 7 := by gcongr
    _ = w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * has_normalized_inverse_data ^ 7) ^ 7 := by rw [mul_pow, ← pow_mul]

theorem tuple_max_eq_last {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_loc_5483 : w (v 0) < w (v 3)) :
    n746359 w v = w (v 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [← hei_103, h23, h_loc_5483.le]
  · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)

theorem weighted_seventh_pow_max_le (r x y R : Γ) (hx : (r ^ 3 * x ^ 7) ^ 7 ≤ R)
    (hy : (r ^ 3 * y ^ 7) ^ 7 ≤ R) : (r ^ 3 * max x y ^ 7) ^ 7 ≤ R := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem dyadic_corner_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (wed_100 : Com_101 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_loc_5483 : w (v 0) < w (v 3)) (hz : ¬ exists_transformed_value_lt_threshold D w v) (specialize_rename_eq_aeval : exists_fixed_tripotent_of_idempotent w v (indexed_polynomial_row D δ q v) ≤ arithmetic_compatibility_of_three_comparisons D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ v := by
  have hc := tuple_max_eq_last w v hei_103 h23 h_loc_5483
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100.ne 0)
  have hc0 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100.ne 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := div_le_one_of_le₀ h_loc_5483.le zero_le
  have h_loc_24594 : ∀ n : ℕ, (w (v 0) / w (v 3)) ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  have hep : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_loc_4634 : f670928 D w v ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D w δ v := by
    unfold arithmetic_compatibility_of_three_comparisons
    rw [dif_neg hz]
    exact pow_le_pow_left₀ zero_le (le_max_left _ _) 14
  have hsq : ∀ X : Γ, X ≤ f670928 D w v ^ 2 → X ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ v := fun X hX =>
    (pow_le_pow_left₀ zero_le hX 7).trans (by rw [← pow_mul]; exact h_loc_4634)
  have prime_value_eq_inv : pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← hei_103]
    field_simp
  have h_loc_5370 : pp D w v 1 3 = w (v 0) / w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← hei_103]
    field_simp
  have h_le_8510 : pp D w v 2 3 = w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, h23]
    field_simp
  unfold B
  refine weighted_seventh_pow_max_le _ _ _ _ (weighted_seventh_pow_max_le _ _ _ _ ?_ ?_)
    (weighted_seventh_pow_max_le _ _ _ _ ?_ ?_)
  · apply hsq
    calc _ = pp D w v 1 3 * pp D w v 0 1 := by rw [h_loc_5370, prime_value_eq_inv]; field_simp
      _ ≤ f670928 D w v * f670928 D w v := mul_le_mul' (hep 1 3) (hep 0 1)
      _ = f670928 D w v ^ 2 := (sq _).symm
  · apply hsq
    calc _ = (w (v 0) / w (v 3)) ^ 2 * (pp D w v 1 3 * pp D w v 2 3) := by
          rw [h_loc_5370, h_le_8510]; field_simp
      _ ≤ pp D w v 1 3 * pp D w v 2 3 := mul_le_of_le_one_left zero_le (h_loc_24594 2)
      _ ≤ f670928 D w v * f670928 D w v := mul_le_mul' (hep 1 3) (hep 2 3)
      _ = f670928 D w v ^ 2 := (sq _).symm
  · rcases max_choice (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3))) with h | h <;> rw [h] <;>
      apply hsq
    · calc _ = (w (v 0) / w (v 3)) ^ 6 * (pp D w v 0 1 * pp D w v 0 1) := by
            rw [prime_value_eq_inv]; field_simp
        _ ≤ pp D w v 0 1 * pp D w v 0 1 := mul_le_of_le_one_left zero_le (h_loc_24594 6)
        _ ≤ f670928 D w v * f670928 D w v := mul_le_mul' (hep 0 1) (hep 0 1)
        _ = f670928 D w v ^ 2 := (sq _).symm
    · calc _ = (w (v 0) / w (v 3)) ^ 8 * (pp D w v 1 3 * pp D w v 1 3) := by
            rw [h_loc_5370]; field_simp
        _ ≤ pp D w v 1 3 * pp D w v 1 3 := mul_le_of_le_one_left zero_le (h_loc_24594 8)
        _ ≤ f670928 D w v * f670928 D w v := mul_le_mul' (hep 1 3) (hep 1 3)
        _ = f670928 D w v ^ 2 := (sq _).symm
  · have e : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * indexed_polynomial_row D δ q v) ^ 7 =
        w ((∏ i, v i) ^ 2 * indexed_polynomial_row D δ q v ^ 7 / v 0) := by
      simp only [Fin.prod_univ_four, map_mul, map_pow, map_div₀, ← hei_103, h23]
      field_simp
    rw [e]
    exact specialize_rename_eq_aeval

theorem zero_reindex_eq_self {F : Type} (v : Fin 4 → F) : mul_eq_map_inv_of_inv_eq 0 v = v := by
  funext j
  simp [mul_eq_map_inv_of_inv_eq]

theorem sup_valuation_perm {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (v ∘ σ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem pair_height_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (v ∘ σ) = w_arith.LevelSeven_1.f670928 D w v := by
  have hp : ∀ i j, w_arith.LevelSeven_1.pp D w (v ∘ σ) i j = w_arith.LevelSeven_1.pp D w v (σ i) (σ j) := by
    intro i j
    simp only [w_arith.LevelSeven_1.pp, sup_valuation_perm, Function.comp_apply]
  unfold w_arith.LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w v c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w (v ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa only [hp, Equiv.apply_symm_apply] using h

theorem scaled_height_eq_ratio_power {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (wed_100 : ∀ i, v i ≠ 0) (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) :
    w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent w v X = ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100 3)
  unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent
  congr 1
  simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← hei_103, h23]
  field_simp

theorem power_nested_max_le (r x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two R : Γ) (h1 : (r ^ 3 * x1 ^ 7) ^ 7 ≤ R)
    (h2 : (r ^ 3 * deformed_anticommutator ^ 7) ^ 7 ≤ R) (h3 : (r ^ 3 * cubic_parameter_bound ^ 7) ^ 7 ≤ R)
    (h4 : (r ^ 3 * delta_le_initial_mul_pow_two ^ 7) ^ 7 ≤ R) : (r ^ 3 * max (max x1 deformed_anticommutator) (max cubic_parameter_bound delta_le_initial_mul_pow_two) ^ 7) ^ 7 ≤ R := by
  have hf : Monotone fun x : Γ => (r ^ 3 * x ^ 7) ^ 7 := fun x y hxy => by
    simp only
    gcongr
  have e1 := hf.map_max (a := max x1 deformed_anticommutator) (b := max cubic_parameter_bound delta_le_initial_mul_pow_two)
  have e2 := hf.map_max (a := x1) (b := deformed_anticommutator)
  have spe_100 := hf.map_max (a := cubic_parameter_bound) (b := delta_le_initial_mul_pow_two)
  rw [e1, e2, spe_100]
  exact max_le (max_le h1 h2) (max_le h3 h4)


theorem dyadic_square_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (wed_100 : Com_101 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (hei_103 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_loc_5483 : w (v 0) < w (v 3)) (hn : ¬ SquareCornerBounds D w v) (hz : exists_transformed_value_lt_threshold D w v) (specialize_rename_eq_aeval : exists_fixed_tripotent_of_idempotent w v (indexed_polynomial_row D δ q v) ≤ arithmetic_compatibility_of_three_comparisons D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ v := by
  have hN : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100.ne 3)
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (wed_100.ne 0)
  have hnA : n746359 w v = w (v 3) := by
    apply le_antisymm
    · unfold n746359
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simpa using h_loc_5483.le
      · simpa [← hei_103] using h_loc_5483.le
      · simpa using h23.le
      · simp
    · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := by
    calc w (v 0) / w (v 3) ≤ w (v 3) / w (v 3) := by gcongr; exact zero_le'
      _ = 1 := div_self hN
  have h_loc_12735 : ∀ k : ℕ, (w (v 0) / w (v 3)) ^ k ≤ 1 := fun k => pow_le_one₀ zero_le' hρ
  have prime_value_eq_inv : w_arith.LevelSeven_1.pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 := by
    simp only [w_arith.LevelSeven_1.pp, map_mul, map_pow, hnA, ← hei_103]
    field_simp
  have h_loc_5370 : w_arith.LevelSeven_1.pp D w v 1 3 = w (v 0) / w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 := by
    simp only [w_arith.LevelSeven_1.pp, map_mul, map_pow, hnA, ← hei_103]
    field_simp
  have h_le_8510 : w_arith.LevelSeven_1.pp D w v 2 3 = w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 := by
    simp only [w_arith.LevelSeven_1.pp, map_mul, map_pow, hnA, h23]
    field_simp
  have h_loc_17818 : w_arith.LevelSeven_1.pp D w v 0 1 ≤ w_arith.LevelSeven_1.f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w v c.1 c.2)
      (Finset.mem_univ (0, 1))
  have h_loc_12645 : w_arith.LevelSeven_1.pp D w v 1 3 ≤ w_arith.LevelSeven_1.f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w v c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_mem_1088 : w_arith.LevelSeven_1.pp D w v 2 3 ≤ w_arith.LevelSeven_1.f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w v c.1 c.2)
      (Finset.mem_univ (2, 3))
  have h_ne_zero_399 : w_arith.LevelSeven_1.pp D w v 0 1 ≤ w_arith.LevelSeven_1.o153732 D w v := le_max_left _ _
  have h_ne_zero_1183 : w_arith.LevelSeven_1.pp D w v 2 3 ≤ w_arith.LevelSeven_1.o153732 D w v := le_max_right _ _
  have ne : w_arith.LevelSeven_1.o153732 D w v ≤ w_arith.LevelSeven_1.f670928 D w v := max_le h_loc_17818 h_mem_1088
  have int_109 : (w_arith.LevelSeven_1.f670928 D w v * w_arith.LevelSeven_1.o153732 D w v) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ v ∧
      ((w (v 0) / w (v 3)) ^ 2 * w_arith.LevelSeven_1.f670928 D w v ^ 2) ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ v := by
    unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
    rw [dif_pos hz]
    have hs := hz.choose_spec
    generalize hz.choose = i at hs ⊢
    have h_loc_6409 : w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq i v) = w_arith.LevelSeven_1.f670928 D w v := pair_height_perm_1 D w v _
    have h_loc_9416 : n746359 w (mul_eq_map_inv_of_inv_eq i v) = w (v 3) := (sup_valuation_perm w v _).trans hnA
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have h_le_8549 : ((w_arith.LevelSeven_1.f670928 D w v) ^ 2) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq i v) →
        (w_arith.LevelSeven_1.f670928 D w v * w_arith.LevelSeven_1.o153732 D w v) ^ 7 ≤ w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq i v) ∧
        ((w (v 0) / w (v 3)) ^ 2 * w_arith.LevelSeven_1.f670928 D w v ^ 2) ^ 7 ≤
          w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq i v) := by
      intro h
      refine ⟨le_trans ?_ h, le_trans ?_ h⟩
      · rw [sq]
        gcongr
      · gcongr
        exact mul_le_of_le_one_left' (h_loc_12735 2)
    rcases hi with rfl | rfl | rfl
    · rw [zero_reindex_eq_self] at hs ⊢
      have h_le_5681 : w (v 0 + v 1) ≤ w (v 0) := (w.map_add _ _).trans (by rw [← hei_103, max_self])
      have h0 : w (v 0 + v 1) = w (v 0) := by
        refine le_antisymm h_le_5681 (not_lt.1 fun hlt => hn ⟨hs, ?_, lt_of_le_of_lt h_le_5681 h_loc_5483⟩)
        rwa [← hei_103]
      have aev_102 : scaled_from_cols_weight_le w v = w (v 0) / w (v 3) := by
        unfold scaled_from_cols_weight_le
        rw [hnA, ← hei_103, h23, max_self, max_self, min_eq_left h_loc_5483.le]
      unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
      refine ⟨le_max_of_le_left (le_max_left _ _),
        le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))⟩
      rw [h0, hnA, aev_102]
      field_simp
    · apply h_le_8549
      have hs1 : w (mul_eq_map_inv_of_inv_eq 1 v 0 + mul_eq_map_inv_of_inv_eq 1 v 1) = w (v 3) := by
        simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          Valuation.map_add_eq_of_lt_right _ (h23 ▸ h_loc_5483), h23]
      have aev_102 : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 1 v) = 1 := by
        unfold scaled_from_cols_weight_le
        rw [h_loc_9416]
        simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 2 = 1 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 3 = 3 by decide,
          ← hei_103, h23]
        simp only [max_eq_right h_loc_5483.le, min_self, div_self hN]
      unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, h_loc_9416, aev_102, h_loc_6409, div_self hN]
      simp
    · apply h_le_8549
      have hs1 : w (mul_eq_map_inv_of_inv_eq 2 v 0 + mul_eq_map_inv_of_inv_eq 2 v 1) = w (v 3) := by
        simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          Valuation.map_add_eq_of_lt_right _ h_loc_5483]
      have aev_102 : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq 2 v) = 1 := by
        unfold scaled_from_cols_weight_le
        rw [h_loc_9416]
        simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 2 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 3 = 1 by decide,
          ← hei_103, h23]
        simp only [max_eq_right h_loc_5483.le, max_eq_left h_loc_5483.le, min_self, div_self hN]
      unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, h_loc_9416, aev_102, h_loc_6409, div_self hN]
      simp
  have ten_101 : ∀ x y : Γ, x ≤ y → y ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ v →
      x ^ 7 ≤ w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ v :=
    fun x y hxy hy => le_trans (by gcongr) hy
  unfold B
  apply power_nested_max_le
  ·
    refine ten_101 _ _ ?_ int_109.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (exists_integral_adjoint_separator D (v 1 / v 3)) * w (exists_integral_adjoint_separator D (v 0 / v 1))) ^ 7 =
        w_arith.LevelSeven_1.pp D w v 1 3 * w_arith.LevelSeven_1.pp D w v 0 1 := by
      rw [h_loc_5370, prime_value_eq_inv]
      field_simp
    rw [e]
    exact mul_le_mul' h_loc_12645 h_ne_zero_399
  ·
    refine ten_101 _ _ ?_ int_109.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (exists_integral_adjoint_separator D (v 1 / v 3)) * w (exists_integral_adjoint_separator D (v 2 / v 3))) ^ 7 =
        (w (v 0) / w (v 3)) ^ 2 * (w_arith.LevelSeven_1.pp D w v 1 3 * w_arith.LevelSeven_1.pp D w v 2 3) := by
      rw [h_loc_5370, h_le_8510]
      field_simp
    rw [e]
    exact (mul_le_of_le_one_left' (h_loc_12735 2)).trans (mul_le_mul' h_loc_12645 h_ne_zero_1183)
  ·
    rcases max_choice (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 1 / v 3))) with hm | hm <;> rw [hm]
    · refine ten_101 _ _ ?_ int_109.1
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 6 * (w_arith.LevelSeven_1.pp D w v 0 1 * w_arith.LevelSeven_1.pp D w v 0 1) := by
        rw [prime_value_eq_inv]
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left' (h_loc_12735 6)).trans (mul_le_mul' h_loc_17818 h_ne_zero_399)
    · refine ten_101 _ _ ?_ int_109.2
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 2 * ((w (v 0) / w (v 3)) ^ 6 *
            (w_arith.LevelSeven_1.pp D w v 1 3 * w_arith.LevelSeven_1.pp D w v 1 3)) := by
        rw [h_loc_5370]
        field_simp
      rw [e]
      gcongr
      rw [← sq]
      exact (mul_le_of_le_one_left' (h_loc_12735 6)).trans (by gcongr)
  ·
    rw [← scaled_height_eq_ratio_power w v wed_100.ne hei_103 h23]
    exact specialize_rename_eq_aeval

end directional_valuation_of_generic_relations


theorem directional_valuation_of_generic_relations (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : SquareCornerBounds D (S.w d) (u ∘ σ)) (h_loc_21736 : ¬ SquareCornerBounds D S.wei_121 (u ∘ σ)) (szp_100 : (∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ))))
    (h_loc_23187 : S.wei_121 ((u ∘ σ) 0) < n746359 S.wei_121 (u ∘ σ)) (h2' : S.wei_121 ((u ∘ σ) 2) = n746359 S.wei_121 (u ∘ σ)) (h_loc_24669 : S.wei_121 ((u ∘ σ) 3) = n746359 S.wei_121 (u ∘ σ)) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u (((u ∘ σ) 0 * transfer_derivation_bounds D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2) -
      (valuation_test_element D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have intermediate_field_valuation_condition_holds_3 : Com_101 D (u ∘ σ) := directional_valuation_of_generic_relations.fiber_relations_perm hu σ
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have hei_103 : S.wei_121 ((u ∘ σ) 0) = S.wei_121 ((u ∘ σ) 1) := directional_valuation_of_generic_relations.base_valuation_eq_of_pair S d _ intermediate_field_valuation_condition_holds_3.ne h1
  have h23 : S.wei_121 ((u ∘ σ) 2) = S.wei_121 ((u ∘ σ) 3) := h2'.trans h_loc_24669.symm
  have h_loc_5483 : S.wei_121 ((u ∘ σ) 0) < S.wei_121 ((u ∘ σ) 3) := by rw [h_loc_24669]; exact h_loc_23187
  have hb1 := directional_valuation_of_generic_relations.normalized_pair_sum_unit S.wei_121 (u ∘ σ) intermediate_field_valuation_condition_holds_3.eq (intermediate_field_valuation_condition_holds_3.ne 3) h23
  have integral_finset := directional_valuation_of_generic_relations.scaled_quadratic_identity D S.δ0 q0 (u ∘ σ) intermediate_field_valuation_condition_holds_3
  have finite_group_eq := directional_valuation_of_generic_relations.dyadic_fiber_estimate_2 hA.2.1 D (u ∘ σ) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101 hei_103 h23 h_loc_5483
  have matrix_geometry_identity := directional_valuation_of_generic_relations.dyadic_pair_estimate hA.2.1 D (u ∘ σ) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101 hei_103 h23 h_loc_5483
  have submodule_geometry_eq := directional_valuation_of_generic_relations.dyadic_size_estimate hA.2.1 D (u ∘ σ) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101 hei_103 h23 h_loc_5483
  have h_le_6544 := directional_valuation_of_generic_relations.directional_bound_of_exists hA D (u ∘ σ) intermediate_field_valuation_condition_holds_3 S q0 q hB tan_101 hq d hei_103 h23 h_loc_5483
  have h_loc_1907 := directional_valuation_of_generic_relations.dyadic_quadratic_bound D (u ∘ σ) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101 h23
  have hc0 : S.wei_121 ((u ∘ σ) 3 * (directional_valuation_of_generic_relations.indexed_polynomial_row D S.δ0 q0 (u ∘ σ) - valuation_test_element D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.wei_121 2 * directional_valuation_of_generic_relations.P D S.wei_121 S.δ0 (u ∘ σ) := by
    have e := congrArg S.wei_121 integral_finset
    rw [map_mul, map_pow, hb1, one_pow, mul_one] at e
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ matrix_geometry_identity.1 finite_group_eq) matrix_geometry_identity.2) submodule_geometry_eq
  have hdiff : S.wei_121 ((u ∘ σ) 3 * (directional_valuation_of_generic_relations.indexed_polynomial_row D S.δ0 q0 (u ∘ σ) - valuation_test_element D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.wei_121 2 * directional_valuation_of_generic_relations.B D S.wei_121 S.δ0 q0 (u ∘ σ) := by
    have e : (u ∘ σ) 3 * (directional_valuation_of_generic_relations.indexed_polynomial_row D S.δ0 q0 (u ∘ σ) - valuation_test_element D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) =
        (u ∘ σ) 3 * (directional_valuation_of_generic_relations.indexed_polynomial_row D S.δ0 q0 (u ∘ σ) - valuation_test_element D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) +
        (u ∘ σ) 3 * (valuation_test_element D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0 - valuation_test_element D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) := by ring
    rw [e]
    exact (Valuation.map_add_le _ hc0 h_le_6544).trans (by gcongr)
  have h_loc_6260 := directional_valuation_of_generic_relations.scaled_height_le_two_pow_four S.wei_121 (u ∘ σ) intermediate_field_valuation_condition_holds_3.ne hei_103 h23 _ _ hdiff
  have specialize_rename_eq_aeval : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) (directional_valuation_of_generic_relations.indexed_polynomial_row D S.δ0 q0 (u ∘ σ)) ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ σ) :=
    ((hN K F D (u ∘ σ) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101).2 _ (Or.inr ⟨szp_100, Or.inr ⟨h_loc_23187, h2', h_loc_24669, rfl⟩⟩)).1
  have h_loc_4634 : ((S.wei_121 ((u ∘ σ) 0) / S.wei_121 ((u ∘ σ) 3)) ^ 3 * directional_valuation_of_generic_relations.B D S.wei_121 S.δ0 q0 (u ∘ σ) ^ 7) ^ 7 ≤
      arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ σ) := by
    by_cases hz : exists_transformed_value_lt_threshold D S.wei_121 (u ∘ σ)
    · exact directional_valuation_of_generic_relations.dyadic_square_estimate_1 D (u ∘ σ) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101 hei_103 h23 h_loc_5483 h_loc_21736 hz specialize_rename_eq_aeval
    · exact directional_valuation_of_generic_relations.dyadic_corner_bound D (u ∘ σ) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101 hei_103 h23 h_loc_5483 hz specialize_rename_eq_aeval
  have hsym : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := (hS K F D u hu S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101).2.1 σ
  show exists_fixed_tripotent_of_idempotent S.wei_121 u (directional_valuation_of_generic_relations.indexed_polynomial_row D S.δ0 q0 (u ∘ σ) - valuation_test_element D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) ≤ _
  rw [← directional_valuation_of_generic_relations.scaled_height_comp_perm S.wei_121 u σ hσ, ← hsym]
  exact h_loc_6260.trans (by gcongr)

theorem valuation_eq_of_add_lt_right_2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (h : w (x + y) < w y) :
    w x = w y := by
  by_contra eva_108
  rw [Valuation.map_add_of_distinct_val w eva_108] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem pp_eq_wronskian_of_equal_values {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (a : Γ) (ha : a ≠ 0) (hx : ∀ k, w (x k) = a)
    (k l : Fin 4) :
    w_arith.LevelSeven_1.pp D w x k l = w (x l * D (x k) - x k * D (x l)) ^ 7 / (a * a) ^ 6 / a ^ 2 := by
  have hA : n746359 w x = a := by
    unfold n746359
    simp only [hx]
    exact Finset.sup_const Finset.univ_nonempty a
  have hk : x k ≠ 0 := fun h => ha (by rw [← hx k, h, map_zero])
  have hl : x l ≠ 0 := fun h => ha (by rw [← hx l, h, map_zero])
  have e : x k * x l * exists_integral_adjoint_separator D (x k / x l) ^ 7 =
      (x l * D (x k) - x k * D (x l)) ^ 7 / (x k * x l) ^ 6 := by
    unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold w_arith.LevelSeven_1.pp
  rw [hA, e, map_div₀, map_pow, map_pow, map_mul, hx k, hx l]

theorem corner_bounds_of_reindex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (eva_108 : ∀ k, v k ≠ 0) (hsum : ∑ k, v k = 0) (i : Fin 3)
    (hi : i ≠ 0) (h : SquareCornerBounds D w v) (h' : SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i v)) : False := by
  have h_le_1065 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have h_loc_17818 : w (v 0) = w (v 1) := valuation_eq_of_add_lt_right_2 w h.2.1
  have h_mem_1088 : w (v 2) = w (v 3) := by
    apply valuation_eq_of_add_lt_right_2 w
    have e : v 2 + v 3 = -(v 0 + v 1) := by linear_combination h_le_1065
    rw [e, Valuation.map_neg]
    exact h.2.2
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → Fin 4 → F, P = fun k l => v l * D (v k) - v k * D (v l) :=
    ⟨_, rfl⟩
  have hPz : ∀ k, P k k = 0 := fun k => by simp only [hP, sub_self]
  have hPs : ∀ k l, w (P l k) = w (P k l) := fun k l => by
    rw [show P l k = -P k l by simp only [hP]; ring, Valuation.map_neg]
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h_le_1065, map_zero]
  have hrel : ∀ l, P 0 l + P 1 l + P 2 l + P 3 l = 0 := fun l => by
    simp only [hP]
    linear_combination v l * hD - D (v l) * h_le_1065
  have exi_200 : ∀ k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) →
      w (P k₁ l) ≤ max (w (P k₂ l)) (w (P k₃ l)) := fun k₁ k₂ k₃ l e => by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add w _ _
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (eva_108 0)
  obtain ⟨f, hf⟩ : ∃ f : Γ → Γ, f = fun t => t ^ 7 / (w (v 0) * w (v 0)) ^ 6 / w (v 0) ^ 2 :=
    ⟨_, rfl⟩
  have complex_point_set_mono : Monotone f := fun s t hst => by
    simp only [hf, div_eq_mul_inv]
    exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hst 7) _) _
  have pair_eq_code_of_equality : f 0 = 0 := by simp [hf]
  have hpp : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ k l,
      w_arith.LevelSeven_1.pp D w x k l = f (w (x l * D (x k) - x k * D (x l))) :=
    fun x hx k l => by rw [hf]; exact pp_eq_wronskian_of_equal_values D w x _ ha hx k l
  have hep : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ M,
      (∀ k l, f (w (x l * D (x k) - x k * D (x l))) ≤ M) → w_arith.LevelSeven_1.f670928 D w x ≤ M :=
    fun x hx M hb => by
      unfold w_arith.LevelSeven_1.f670928
      refine Finset.sup_le fun c _ => ?_
      rw [hpp x hx]
      exact hb c.1 c.2
  have dg : ∀ M k, f (w (P k k)) ≤ M := fun M k => by rw [hPz, map_zero, pair_eq_code_of_equality]; exact zero_le
  have auxiliary_polynomial_substitution_1 : ∀ M k l, f (w (P k l)) ≤ M → f (w (P l k)) ≤ M := fun M k l hb => by
    rw [hPs]; exact hb
  have up : ∀ M k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) → f (w (P k₂ l)) ≤ M →
      f (w (P k₃ l)) ≤ M → f (w (P k₁ l)) ≤ M := fun M k₁ k₂ k₃ l e b₂ b₃ =>
    (complex_point_set_mono (exi_200 k₁ k₂ k₃ l e)).trans (by rw [complex_point_set_mono.map_max]; exact max_le b₂ b₃)
  fin_cases i
  · exact absurd rfl hi
  · have t : w (v 0) = w (v 2) := valuation_eq_of_add_lt_right_2 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact h_loc_17818.symm
      · exact t.symm
      · exact h_mem_1088.symm.trans t.symm
    have hx1 : ∀ k, w (mul_eq_map_inv_of_inv_eq 1 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 2))) (f (w (P 1 3)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 2)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 1 3)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have h_loc_19190 : f (w (P 0 3)) ≤ M :=
      up M 0 1 2 3 (by linear_combination hrel 3 - hPz 3) b₄ b₂
    have b₆ : f (w (P 1 2)) ≤ M :=
      up M 1 0 3 2 (by linear_combination hrel 2 - hPz 2) b₃ (auxiliary_polynomial_substitution_1 M 2 3 b₂)
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact h_loc_19190 | exact b₆
        | exact auxiliary_polynomial_substitution_1 M _ _ b₁ | exact auxiliary_polynomial_substitution_1 M _ _ b₂ | exact auxiliary_polynomial_substitution_1 M _ _ b₃ | exact auxiliary_polynomial_substitution_1 M _ _ b₄
        | exact auxiliary_polynomial_substitution_1 M _ _ h_loc_19190 | exact auxiliary_polynomial_substitution_1 M _ _ b₆
    have hn : w_arith.LevelSeven_1.o153732 D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold w_arith.LevelSeven_1.o153732
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq 1 v) = max (f (w (P 0 2))) (f (w (P 1 3))) := by
      unfold w_arith.LevelSeven_1.o153732
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : w_arith.LevelSeven_1.f670928 D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have lie_bracket_eq_zero_of_ne : w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq 1 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 1) k) (Equiv.swap 1 (Fin.succ 1) l)
        rw [hP] at b
        exact b
    have c1 : w_arith.LevelSeven_1.o153732 D w v < w_arith.LevelSeven_1.f670928 D w v := h.1
    have c2 : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq 1 v) < w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq 1 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le lie_bracket_eq_zero_of_ne))
  · have t : w (v 0) = w (v 3) := valuation_eq_of_add_lt_right_2 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact h_loc_17818.symm
      · exact h_mem_1088.trans t.symm
      · exact t.symm
    have hx1 : ∀ k, w (mul_eq_map_inv_of_inv_eq 2 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 3))) (f (w (P 2 1)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 3)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 2 1)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have h_loc_19190 : f (w (P 0 2)) ≤ M :=
      up M 0 1 3 2 (by linear_combination hrel 2 - hPz 2) (auxiliary_polynomial_substitution_1 M 2 1 b₄) (auxiliary_polynomial_substitution_1 M 2 3 b₂)
    have b₆ : f (w (P 1 3)) ≤ M :=
      up M 1 0 2 3 (by linear_combination hrel 3 - hPz 3) b₃ b₂
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact h_loc_19190 | exact b₆
        | exact auxiliary_polynomial_substitution_1 M _ _ b₁ | exact auxiliary_polynomial_substitution_1 M _ _ b₂ | exact auxiliary_polynomial_substitution_1 M _ _ b₃ | exact auxiliary_polynomial_substitution_1 M _ _ b₄
        | exact auxiliary_polynomial_substitution_1 M _ _ h_loc_19190 | exact auxiliary_polynomial_substitution_1 M _ _ b₆
    have hn : w_arith.LevelSeven_1.o153732 D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold w_arith.LevelSeven_1.o153732
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq 2 v) = max (f (w (P 0 3))) (f (w (P 2 1))) := by
      unfold w_arith.LevelSeven_1.o153732
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : w_arith.LevelSeven_1.f670928 D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have lie_bracket_eq_zero_of_ne : w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq 2 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 2) k) (Equiv.swap 1 (Fin.succ 2) l)
        rw [hP] at b
        exact b
    have c1 : w_arith.LevelSeven_1.o153732 D w v < w_arith.LevelSeven_1.f670928 D w v := h.1
    have c2 : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq 2 v) < w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq 2 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le lie_bracket_eq_zero_of_ne))

theorem directional_corner_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (hN : number_field_tuple_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (S : DirectionalValuationData 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FinitelyIndexedField S t) (tan_101 : QuadraticValuationEstimates S.wei_121 S.δ0 q0) (hq : ∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : SquareCornerBounds D (S.w d) (u ∘ σ)) (hno : ¬ ∃ E'', valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E'') :
    ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ ∃ E'', valuation_constraint D S.wei_121 S.δ0 q0 ((u ∘ σ) ∘ τ) E'' ∧
      exists_fixed_tripotent_of_idempotent S.wei_121 u (E'' - (valuation_test_element D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  exfalso
  have eva_108 : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hu.ne _
  have hsum : ∑ k, (u ∘ σ) k = 0 := by
    rw [← hu.eq]
    exact Equiv.sum_comp σ u
  have h_loc_12630 : ∃ i, SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) := by
    by_contra szp_100
    push_neg at szp_100
    apply hno
    have hle : S.wei_121 ((u ∘ σ) 0) ≤ n746359 S.wei_121 (u ∘ σ) :=
      Finset.le_sup (f := fun i => S.wei_121 ((u ∘ σ) i)) (Finset.mem_univ 0)
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨_, Or.inr ⟨szp_100, Or.inl ⟨heq, rfl⟩⟩⟩
    · have h_le_1065 : (u ∘ σ) 0 + (u ∘ σ) 1 + (u ∘ σ) 2 + (u ∘ σ) 3 = 0 := by
        simpa [Fin.sum_univ_four] using hsum
      have h_loc_17818 : S.w d ((u ∘ σ) 0) = S.w d ((u ∘ σ) 1) := valuation_eq_of_add_lt_right_2 (S.w d) h1.2.1
      have h_mem_1088 : S.w d ((u ∘ σ) 2) = S.w d ((u ∘ σ) 3) := by
        apply valuation_eq_of_add_lt_right_2 (S.w d)
        have e : (u ∘ σ) 2 + (u ∘ σ) 3 = -((u ∘ σ) 0 + (u ∘ σ) 1) := by
          linear_combination h_le_1065
        rw [e, Valuation.map_neg]
        exact h1.2.2
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d ((u ∘ σ) i))
      have hj' : n746359 (S.w d) (u ∘ σ) = S.w d ((u ∘ σ) j) := hj
      have top : S.w d ((u ∘ σ) 0) = n746359 (S.w d) (u ∘ σ) ∨
          (S.w d ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ) ∧ S.w d ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ)) := by
        fin_cases j
        · exact Or.inl hj'.symm
        · exact Or.inl (h_loc_17818.trans hj'.symm)
        · exact Or.inr ⟨hj'.symm, h_mem_1088.symm.trans hj'.symm⟩
        · exact Or.inr ⟨h_mem_1088.trans hj'.symm, hj'.symm⟩
      rcases top with t | ⟨t2, matrix_submodule_bound_combined⟩
      · exact absurd (base_max_of_directional_max_1 S d _ 0 t) hlt.ne
      · exact ⟨_, Or.inr ⟨szp_100, Or.inr ⟨hlt, base_max_of_directional_max_1 S d _ 2 t2,
          base_max_of_directional_max_1 S d _ 3 matrix_submodule_bound_combined, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := h_loc_12630
  by_cases mul_vec_mem_kernel : i = 0
  · subst mul_vec_mem_kernel
    apply hno
    have e : mul_eq_map_inv_of_inv_eq 0 (u ∘ σ) = u ∘ σ := by
      funext k
      simp [mul_eq_map_inv_of_inv_eq]
    rw [e] at hi
    exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
  · exact corner_bounds_of_reindex D (S.w d) (u ∘ σ) eva_108 hsum i mul_vec_mem_kernel h1 (directional_square_corner_bound S d _ hi)

end PolynomialValuation_8

theorem polynomial_valuation_property_10 : valuation_comparison_condition_44 := by
  intro hA hS hN K F _ _ _ _ _ D u hu S q0 q hB tan_101 hq d σ E E' hσ hE hle_121
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have lie_103 := hN K F D u hu S.wei_121 S.δ0 q0 h2 S.mul_vec_projection tan_101
  suffices key : ∃ σ' : Perm (Fin 4), σ' 0 = 0 ∧ ∃ E'', valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ') E'' ∧
      exists_fixed_tripotent_of_idempotent S.wei_121 u (E'' - E') ≤ S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u by
    obtain ⟨σ', hσ', E'', h_loc_129, hc⟩ := key
    have h1 := (lie_103.2 E hE).2 σ' E'' hσ' h_loc_129
    calc exists_fixed_tripotent_of_idempotent S.wei_121 u (E - E') = exists_fixed_tripotent_of_idempotent S.wei_121 u ((E - E'') + (E'' - E')) := by rw [sub_add_sub_cancel]
      _ ≤ max (exists_fixed_tripotent_of_idempotent S.wei_121 u (E - E'')) (exists_fixed_tripotent_of_idempotent S.wei_121 u (E'' - E')) := PolynomialValuation_8.scaled_height_add_le_max _ _ _ _
      _ ≤ _ := max_le h1 hc
  have h_mem_2285 : (∀ i, ¬ SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq i (u ∘ σ))) → ∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) :=
    fun h i hn => h i (PolynomialValuation_8.directional_square_corner_bound S d _ hn)
  have hle : S.wei_121 ((u ∘ σ) 0) ≤ n746359 S.wei_121 (u ∘ σ) :=
    Finset.le_sup (f := fun i => S.wei_121 ((u ∘ σ) i)) (Finset.mem_univ 0)
  rcases hle_121 with ⟨hn, rfl⟩ | ⟨szp_100, ⟨h0, rfl⟩ | ⟨hlt, h2t, h_loc_12196, rfl⟩⟩
  ·
    by_cases form_nonneg_of_mem : SquareCornerBounds D S.wei_121 (u ∘ σ)
    · exact ⟨σ, hσ, _, Or.inl ⟨form_nonneg_of_mem, rfl⟩,
        PolynomialValuation_8.directional_ratio_estimate hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ hn form_nonneg_of_mem⟩
    by_cases hc : ∃ E'', valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E''
    · obtain ⟨E'', h_loc_129⟩ := hc
      rcases h_loc_129 with ⟨h, _⟩ | ⟨h_loc_22195, ⟨h0, rfl⟩ | ⟨h_loc_6654, h_le_6587, h_le_6153, rfl⟩⟩
      · exact absurd h form_nonneg_of_mem
      · exact ⟨σ, hσ, _, Or.inr ⟨h_loc_22195, Or.inl ⟨h0, rfl⟩⟩,
          PolynomialValuation_8.directional_quadratic_estimate hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ hn form_nonneg_of_mem h_loc_22195 h0⟩
      · exact ⟨σ, hσ, _, Or.inr ⟨h_loc_22195, Or.inr ⟨h_loc_6654, h_le_6587, h_le_6153, rfl⟩⟩,
          PolynomialValuation_8.directional_valuation_of_generic_relations hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ hn form_nonneg_of_mem h_loc_22195 h_loc_6654 h_le_6587 h_le_6153⟩
    · obtain ⟨τ, hτ, E'', h_loc_129, hc'⟩ := PolynomialValuation_8.directional_corner_estimate hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ hn hc
      refine ⟨τ.trans σ, by simp [hτ, hσ], E'', ?_, hc'⟩
      have e : u ∘ ⇑(τ.trans σ) = (u ∘ σ) ∘ τ := by ext; simp
      rw [e]; exact h_loc_129
  ·
    have h_loc_23187 := PolynomialValuation_8.base_max_of_directional_max_1 S d _ 0 h0
    refine ⟨σ, hσ, _, Or.inr ⟨h_mem_2285 szp_100, Or.inl ⟨h_loc_23187, rfl⟩⟩, ?_⟩
    by_cases hz : exists_transformed_value_lt_threshold D S.wei_121 u
    · exact PolynomialValuation_8.directional_pair_estimate_1 hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ szp_100 h0 (h_mem_2285 szp_100) h_loc_23187 hz
    · exact PolynomialValuation_8.directional_fiber_estimate hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ szp_100 h0 (h_mem_2285 szp_100) h_loc_23187 hz
  ·
    have h2' := PolynomialValuation_8.base_max_of_directional_max_1 S d _ 2 h2t
    have h_loc_24669 := PolynomialValuation_8.base_max_of_directional_max_1 S d _ 3 h_loc_12196
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · refine ⟨σ, hσ, _, Or.inr ⟨h_mem_2285 szp_100, Or.inr ⟨hlt', h2', h_loc_24669, rfl⟩⟩, ?_⟩
      by_cases hz : exists_transformed_value_lt_threshold D S.wei_121 u
      · exact PolynomialValuation_8.directional_power_estimate hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ szp_100 hlt h2t h_loc_12196 (h_mem_2285 szp_100) hlt' h2' h_loc_24669 hz
      · exact PolynomialValuation_8.directional_size_estimate hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ szp_100 hlt h2t h_loc_12196 (h_mem_2285 szp_100) hlt' h2' h_loc_24669 hz
    · refine ⟨σ, hσ, _, Or.inr ⟨h_mem_2285 szp_100, Or.inl ⟨heq', rfl⟩⟩, ?_⟩
      by_cases hz : exists_transformed_value_lt_threshold D S.wei_121 u
      · exact PolynomialValuation_8.directional_product_estimate_1 hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ szp_100 hlt h2t h_loc_12196 (h_mem_2285 szp_100) heq' h2' h_loc_24669 hz
      · exact PolynomialValuation_8.directional_gram_estimate hA hS hN D u hu S q0 q hB tan_101 hq d σ hσ szp_100 hlt h2t h_loc_12196 (h_mem_2285 szp_100) heq' h2' h_loc_24669 hz

end w_arith.LevelSeven_1
