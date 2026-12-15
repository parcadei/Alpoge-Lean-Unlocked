import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace directional_polynomial_condition_holds

def SmoothHomogeneousPresentation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : DirectionalValuationData 2 K F D) (q0 : F → F) (q : S.Dir → F → F) : Prop :=
  Loc ∧ Com_101 D u ∧ (∃ t, FinitelyIndexedField S t) ∧ QuadraticValuationEstimates S.wei_121 S.δ0 q0 ∧ (∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) ∧
    wit_100 D S.wei_121 S.δ0 q0 u ∧ ¬ exists_transformed_value_lt_threshold D S.wei_121 u ∧ pair_sum_valuation_lt_threshold S.wei_121 u

def derivation_valuation_scale {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)

def directional_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (τ : F) (d : S.Dir) : ℤ :=
  max (max 0 (sum_109 (S.w d τ))) (max (sum_109 (S.w d (τ + 1))) (-sum_109 (S.w d τ)))

def directional_valuation_quadruple_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : DirectionalValuationData 2 K F D) (τ : F) : Prop :=
  exists_integral_adjoint_separator D (u 1 / u 3) ≠ 0 ∧
    S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ∧
    S.wei_121 τ = 1 ∧ S.wei_121 (τ + 1) = 1

theorem exists_maximal_coordinate_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : ∀ i j, w (u i + u j) < w_arith.PolyValuations.n746359 w u) (i : Fin 4) :
    w (u i) = w_arith.PolyValuations.n746359 w u := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hk' : w_arith.PolyValuations.n746359 w u = w (u k) := hk
  have hle : w (u i) ≤ w_arith.PolyValuations.n746359 w u :=
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [hk'] at hlt
  have h := hO i k
  rw [w.map_add_eq_of_lt_right hlt, hk'] at h
  exact lt_irrefl _ h

theorem tuple_max_perm_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : w_arith.PolyValuations.n746359 w (u ∘ σ) = w_arith.PolyValuations.n746359 w u := by
  unfold w_arith.PolyValuations.n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem pair_bound_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928 w_arith.LevelSeven_1.pp
  rw [tuple_max_perm_1 w u σ]
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    exact Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (u c.1 * u c.2 * exists_integral_adjoint_separator D (u c.1 / u c.2) ^ 7) /
        w_arith.PolyValuations.n746359 w u ^ 2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((u ∘ σ) c.1 * (u ∘ σ) c.2 *
        exists_integral_adjoint_separator D ((u ∘ σ) c.1 / (u ∘ σ) c.2) ^ 7) / w_arith.PolyValuations.n746359 w u ^ 2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem fourth_power_ratio_cancel (a x : Γ) (ha : a ≠ 0) : (a ^ 4) ^ 2 * (x / a) ^ 7 / a = x ^ 7 := by
  rw [div_eq_iff ha, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 7 ha), ← pow_mul,
    mul_assoc, ← pow_succ', mul_comm]

theorem smooth_derivation_transfer {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) :
    S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) ^ 7 < max (f670928 D S.wei_121 u) (derivation_valuation_scale D S.wei_121 S.δ0 u) ^ 2 := by
  obtain ⟨_, hu, _, _, _, h_le_2504, int_109, hO⟩ := hS
  have szp_100 := exists_maximal_coordinate_1 S.wei_121 u hO
  have hnot : ∀ i, ¬ SquareCornerBounds D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) := fun i h =>
    int_109 ⟨i, lt_of_lt_of_eq h.1 (by exact pair_bound_perm D S.wei_121 u (Equiv.swap 1 i.succ))⟩
  have h1 := h_le_2504 (Equiv.refl _) (transfer_derivation_bounds D S.δ0 q0 u / u 0)
  simp only [Equiv.coe_refl, Function.comp_id] at h1
  have h2 := h1 (Or.inr ⟨hnot, Or.inl ⟨szp_100 0, rfl⟩⟩)
  have ha : w_arith.PolyValuations.n746359 S.wei_121 u ≠ 0 := by
    rw [← szp_100 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  have height_bound_prod : S.wei_121 (∏ i, u i) = w_arith.PolyValuations.n746359 S.wei_121 u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, szp_100 0, szp_100 1, szp_100 2, szp_100 3]
    simp only [pow_succ, pow_zero, one_mul]
  have h_loc_6260 : exists_fixed_tripotent_of_idempotent S.wei_121 u (transfer_derivation_bounds D S.δ0 q0 u / u 0) = (S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) ^ 7) ^ 7 := by
    unfold exists_fixed_tripotent_of_idempotent
    rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, height_bound_prod, szp_100 0,
      fourth_power_ratio_cancel _ _ ha]
  have hR : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u =
      (max (f670928 D S.wei_121 u) (derivation_valuation_scale D S.wei_121 S.δ0 u) ^ 2) ^ 7 := by
    rw [arithmetic_compatibility_of_three_comparisons, dif_neg int_109, ← pow_mul]
    rfl
  rw [h_loc_6260, hR] at h2
  refine lt_of_not_ge fun hc => ?_
  exact absurd (pow_le_pow_left' hc 7) (not_le.mpr h2)

theorem valuation_add_pow_seven_le {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 ≤ M) (hy : w y ^ 7 ≤ M) : w (x + y) ^ 7 ≤ M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact (pow_le_pow_left' h 7).trans hx
  · exact (pow_le_pow_left' h 7).trans hy

theorem seventh_pow_add_lt {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 < M) (hy : w y ^ 7 < M) : w (x + y) ^ 7 < M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hx
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hy

theorem valuation_triple_seventh_lt_sq {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (k y z : F)
    (hk : w k < 1) (hy : w y ^ 7 ≤ M) (hz : w z ^ 7 ≤ M) (hM : 0 < M) :
    w (k * y * z) ^ 7 < M ^ 2 := by
  have h_le_866 : w k ^ 7 < 1 := pow_lt_one₀ zero_le hk (by norm_num)
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [map_mul, map_mul, mul_pow, mul_pow, mul_assoc]
  calc w k ^ 7 * (w y ^ 7 * w z ^ 7) ≤ w k ^ 7 * M ^ 2 := by
        rw [sq]; exact mul_le_mul' le_rfl (mul_le_mul' hy hz)
    _ < 1 * M ^ 2 := mul_lt_mul_of_pos_right h_le_866 (zero_lt_iff.mpr hM2)
    _ = M ^ 2 := one_mul _

theorem quadratic_ratio_sq_mod_small {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (h_le_6587 : (2 : F) ≠ 0) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (g : F) (hg : w (g - 1) < 1) :
    ∃ s r : F, q g / g ^ 2 = s ^ 2 + r ∧ w s ≤ 1 ∧ w r < 1 := by
  set e := g - 1 with he
  have has_independent_restrictions : g = 1 + e := by rw [he]; ring
  have h_loc_7995 : w g = 1 := by
    rw [has_independent_restrictions, Valuation.map_add_eq_of_lt_left w (by rwa [w.map_one])]; exact w.map_one
  have hg0 : g ≠ 0 := by intro h; rw [h, w.map_zero] at h_loc_7995; exact zero_ne_one h_loc_7995
  have h_ne_zero_1197 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h_le_6587
  have hmax : max (w 1) (w e) = 1 := by rw [w.map_one]; exact max_eq_left hg.le
  have exists_normalized_moment_derivative : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, w.map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have hΔ : w (δ (1 + e) - δ 1 - δ e) ≤ w 2 := by
    have := hA.add 1 e
    rwa [hmax, Nat.cast_ofNat, mul_one] at this
  have tangent_size_one_of_height_axioms : w (q 1 + (δ 1 / 2) ^ 2) ≤ w 2 := by
    have := hF.mul 1 1
    simp only [mul_one, one_mul, one_pow, w.map_one] at this
    rwa [show q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 = -(q 1 + (δ 1 / 2) ^ 2) by ring,
      Valuation.map_neg] at this
  have hqa : w (q (1 + e) - q 1 - q e - 1 * e - ((δ (1 + e) - δ 1 - δ e) / 2) ^ 2) ≤ w 2 := by
    have := hF.add 1 e
    rwa [hmax, one_pow, mul_one] at this
  have h_loc_5649 : w (q e) < 1 := lt_of_le_of_lt (hF.bound e) (pow_lt_one₀ zero_le hg (by norm_num))
  set Δ := δ (1 + e) - δ 1 - δ e with h_loc_24320
  set s0 := (Δ + δ 1) / 2 with hs0
  have h_loc_10447 : w s0 ≤ 1 := by
    have h : w (Δ + δ 1) ≤ w 2 := (w.map_add _ _).trans (max_le hΔ exists_normalized_moment_derivative)
    have h' : s0 * 2 = Δ + δ 1 := by rw [hs0]; field_simp
    have h'' : w s0 * w 2 ≤ 1 * w 2 := by rw [← map_mul, h', one_mul]; exact h
    by_contra hc
    rw [not_le] at hc
    exact absurd h'' (not_le.mpr (mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h_ne_zero_1197)))
  set tendsto_inv_pow_at_top_zero := q g - s0 ^ 2 with hr0
  have h_loc_8684 : tendsto_inv_pow_at_top_zero = (q (1 + e) - q 1 - q e - 1 * e - (Δ / 2) ^ 2) + (q 1 + (δ 1 / 2) ^ 2) +
      q e + e + (-(δ 1 * s0)) := by
    rw [hr0, hs0, has_independent_restrictions]; field_simp; ring
  have hds : w (-(δ 1 * s0)) < 1 := by
    rw [Valuation.map_neg, map_mul]
    calc w (δ 1) * w s0 ≤ w 2 * 1 := mul_le_mul' exists_normalized_moment_derivative h_loc_10447
      _ < 1 := by rwa [mul_one]
  have h_mem_778 : w tendsto_inv_pow_at_top_zero < 1 := by
    rw [h_loc_8684]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hds)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ h_loc_5649)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt tangent_size_one_of_height_axioms h2))
    exact lt_of_le_of_lt hqa h2
  refine ⟨s0 / g, tendsto_inv_pow_at_top_zero / g ^ 2, ?_, ?_, ?_⟩
  · rw [show q g = s0 ^ 2 + tendsto_inv_pow_at_top_zero by rw [hr0]; ring]; field_simp
  · rw [map_div₀, h_loc_7995, div_one]; exact h_loc_10447
  · rw [map_div₀, map_pow, h_loc_7995, one_pow, div_one]; exact h_mem_778

theorem dyadic_local_fiber_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : Com_101 D u) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hO : pair_sum_valuation_lt_threshold w u) :
    w (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 ≤ f670928 D w u ^ 2 ∧
    ∃ X : F, w (transfer_derivation_bounds D δ q u - X ^ 2 - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 <
        max (f670928 D w u) (w X ^ 7) ^ 2 ∧
      w (sec_103 D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7 ≤ max (f670928 D w u) (w X ^ 7) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_le_6587 : (2 : F) ≠ 0 := two_ne_zero
  have hN : ∀ i, w (u i) = n746359 w u := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hle : w (u i) ≤ n746359 w u :=
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    have hj' : w (u i) < w (u j) := by rw [← hj]; exact hc
    have := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hj', ← hj] at this
    exact lt_irrefl _ (this.trans_le le_rfl)
  have lie_103 : n746359 w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hpp : ∀ i j, pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 lie_103)
  have hle : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_lt_475 : 0 < f670928 D w u := by
    obtain ⟨i, j, hij⟩ := hu.mat_109
    have hx : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
    have ho : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := div_ne_zero hij hx
    have : w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 ≠ 0 := pow_ne_zero 7 ((Valuation.ne_zero_iff w).mpr ho)
    exact lt_of_lt_of_le (zero_lt_iff.mpr this) (hle i j)
  have hom : ∀ i, exists_integral_adjoint_separator D (-u i / u 3) = exists_integral_adjoint_separator D (u i / u 3) := by
    intro i
    unfold exists_integral_adjoint_separator
    rw [neg_div, map_neg, neg_div_neg_eq]
  have h_le_4175 : ∀ i, w (-u i / u 3 - 1) < 1 := by
    intro i
    have e1 : -u i / u 3 - 1 = -((u i + u 3) / u 3) := by field_simp [hu.ne 3]; ring
    rw [e1, Valuation.map_neg, map_div₀, hN 3]
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_le_mul' hc (le_refl (n746359 w u))
    rw [one_mul, div_mul_cancel₀ _ lie_103] at h1
    exact absurd (hO i 3) (not_lt.mpr h1)
  obtain ⟨sg, weierstrass_invariants_and_torsion_mem, hsg, h_le_8156, h_arg_11017⟩ := quadratic_ratio_sq_mod_small w δ q h2 h_le_6587 hA hF _ (h_le_4175 1)
  obtain ⟨sh, exists_residue_hom, h_loc_20222, h_loc_10928, h_arg_3165⟩ := quadratic_ratio_sq_mod_small w δ q h2 h_le_6587 hA hF _ (h_le_4175 2)
  have h_loc_12741 : transfer_derivation_bounds D δ q u = sec_103 D δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 +
      (sg ^ 2 + weierstrass_invariants_and_torsion_mem) * exists_integral_adjoint_separator D (u 2 / u 3) ^ 2 + (sh ^ 2 + exists_residue_hom) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 +
      exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) := by
    unfold transfer_derivation_bounds gram_form_eq_quadratic_of_sum
    rw [hsg, h_loc_20222, hom 1, hom 2]
  set a := exists_integral_adjoint_separator D (u 1 / u 3) with ha
  set c := exists_integral_adjoint_separator D (u 2 / u 3) with hc
  set n := sec_103 D δ (-u 1 / u 3) (-u 2 / u 3) with hn
  have h_le_5614 : w a ^ 7 ≤ f670928 D w u := hle 1 3
  have h_le_6282 : w c ^ 7 ≤ f670928 D w u := hle 2 3
  refine ⟨?_, n + sg * c + sh * a, ?_⟩
  · rw [map_mul, mul_pow, sq]
    exact mul_le_mul' h_le_5614 h_le_6282
  set X := n + sg * c + sh * a with hX
  set M := max (f670928 D w u) (w X ^ 7) with hM
  have first_period_eq : 0 < M := lt_of_lt_of_le h_lt_475 (le_max_left _ _)
  have haM : w a ^ 7 ≤ M := h_le_5614.trans (le_max_left _ _)
  have hcM : w c ^ 7 ≤ M := h_le_6282.trans (le_max_left _ _)
  have h_loc_13758 : w X ^ 7 ≤ M := le_max_right _ _
  have eval2_smul_of_is_homogeneous : ∀ s y : F, w s ≤ 1 → w y ^ 7 ≤ M → w (-(s * y)) ^ 7 ≤ M := by
    intro s y hs hy
    rw [Valuation.map_neg, map_mul]
    exact (pow_le_pow_left' (mul_le_of_le_one_left' hs) 7).trans hy
  have h_le_6398 : w n ^ 7 ≤ M := by
    have e2 : n = X + -(sg * c) + -(sh * a) := by rw [hX]; ring
    rw [e2]
    exact valuation_add_pow_seven_le w M _ _ (valuation_add_pow_seven_le w M _ _ h_loc_13758 (eval2_smul_of_is_homogeneous _ _ h_le_8156 hcM))
      (eval2_smul_of_is_homogeneous _ _ h_loc_10928 haM)
  refine ⟨?_, h_le_6398⟩
  have h2s : ∀ s : F, w s ≤ 1 → w (-(2 * s)) < 1 := by
    intro s hs
    rw [Valuation.map_neg, map_mul]
    calc w 2 * w s ≤ w 2 * 1 := mul_le_mul' le_rfl hs
      _ < 1 := by rwa [mul_one]
  have h_lt_1331 : w (-(2 * sg * sh)) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul]
    calc w 2 * w sg * w sh ≤ w 2 * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl h_le_8156) h_loc_10928
      _ < 1 := by rwa [mul_one, mul_one]
  have spe_100 : transfer_derivation_bounds D δ q u - X ^ 2 - a * c = weierstrass_invariants_and_torsion_mem * c * c + exists_residue_hom * a * a + (-(2 * sg)) * n * c +
      (-(2 * sh)) * n * a + (-(2 * sg * sh)) * a * c := by
    rw [h_loc_12741, hX]; ring
  rw [spe_100]
  refine seventh_pow_add_lt w _ _ _ ?_ (valuation_triple_seventh_lt_sq w M _ _ _ h_lt_1331 haM hcM first_period_eq)
  refine seventh_pow_add_lt w _ _ _ ?_ (valuation_triple_seventh_lt_sq w M _ _ _ (h2s _ h_loc_10928) h_le_6398 haM first_period_eq)
  refine seventh_pow_add_lt w _ _ _ ?_ (valuation_triple_seventh_lt_sq w M _ _ _ (h2s _ h_le_8156) h_le_6398 hcM first_period_eq)
  exact seventh_pow_add_lt w _ _ _ (valuation_triple_seventh_lt_sq w M _ _ _ h_arg_11017 hcM hcM first_period_eq)
    (valuation_triple_seventh_lt_sq w M _ _ _ h_arg_3165 haM haM first_period_eq)

theorem delta_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {p : ℕ}
    (hA : WeightedFiberEstimate p w δ) : δ 0 = 0 := by
  have h := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
  simpa using h

theorem valuation_delta_neg_one_le_2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := delta_zero hA
  have h1 := hA.mul 1 1
  have h2 := hA.add 1 (-1)
  simp only [mul_one, one_mul, map_one, Valuation.map_neg, max_self, add_neg_cancel, h0,
    Nat.cast_ofNat] at h1 h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) + (δ 1 - δ 1 - δ 1) := by ring
  rw [e]
  exact Valuation.map_add_le w (by rwa [Valuation.map_neg]) h1

theorem valuation_le_of_sub_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h : w (x - y) ≤ M) (hy : w y ≤ M) : w x ≤ M := by
  simpa using Valuation.map_add_le w h hy

theorem log_deriv_neg_eq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  simp [exists_integral_adjoint_separator, neg_div_neg_eq]

theorem section_factor_antisymm_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  simp only [sec_103, symbol]
  ring

theorem factor_mul_left_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (h_loc_7101 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h) := by
  have hm := hA.mul g g'
  simp only [Nat.cast_ofNat] at hm
  obtain ⟨A, h_arg_14139⟩ : ∃ A, A = δ (g * g') - g * δ g' - g' * δ g := ⟨_, rfl⟩
  rw [← h_arg_14139] at hm
  have e : sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h = A * exists_integral_adjoint_separator D h / (g * g' * 2) := by
    have hd : δ (g * g') = A + g * δ g' + g' * δ g := by rw [h_arg_14139]; ring
    simp only [sec_103, symbol, exists_integral_adjoint_separator, hd, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul]
  have hpos : 0 < w g * w g' * w 2 := by
    simp only [zero_lt_iff, ne_eq, mul_eq_zero, Valuation.zero_iff, not_or]
    exact ⟨⟨hg, hg'⟩, h_loc_7101⟩
  rw [div_le_iff₀ hpos]
  calc w A * w (exists_integral_adjoint_separator D h) ≤ w 2 * (w g * w g') * w (exists_integral_adjoint_separator D h) := mul_le_mul_left hm _
    _ = w (exists_integral_adjoint_separator D h) * (w g * w g' * w 2) := by ac_rfl

theorem factor_neg_left_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (h_loc_7101 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (sec_103 D δ (-g) h - sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h) := by
  have h1 := factor_mul_left_error D w δ hA h_loc_7101 (neg_ne_zero.mpr one_ne_zero) hg hh
  rw [neg_one_mul] at h1
  have h0 : w (sec_103 D δ (-1) h) ≤ w (exists_integral_adjoint_separator D h) := by
    have hn := valuation_delta_neg_one_le_2 hA
    have e : sec_103 D δ (-1) h = -(δ (-1) * exists_integral_adjoint_separator D h / 2) := by
      simp only [sec_103, symbol, exists_integral_adjoint_separator, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
        sub_zero]
      field_simp
    rw [e, Valuation.map_neg, map_div₀, map_mul]
    have hp : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h_loc_7101)
    rw [div_le_iff₀ hp]
    calc w (δ (-1)) * w (exists_integral_adjoint_separator D h) ≤ w 2 * w (exists_integral_adjoint_separator D h) := mul_le_mul_left hn _
      _ = w (exists_integral_adjoint_separator D h) * w 2 := mul_comm _ _
  have e2 : sec_103 D δ (-g) h - sec_103 D δ g h =
      (sec_103 D δ (-g) h - sec_103 D δ (-1) h - sec_103 D δ g h) + sec_103 D δ (-1) h := by ring
  rw [e2]
  exact Valuation.map_add_le w h1 h0

theorem automorphy_factor_neg_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ)
    (h_loc_7101 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ g (-h) - sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D g) := by
  have e : sec_103 D δ g (-h) - sec_103 D δ g h = -(sec_103 D δ (-h) g - sec_103 D δ h g) := by
    rw [section_factor_antisymm_1 D δ g (-h), section_factor_antisymm_1 D δ g h]
    ring
  rw [e, Valuation.map_neg]
  exact factor_neg_left_error D w δ hA h_loc_7101 hh hg

theorem factor_product_left_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ)
    (h_loc_7101 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (g / g') h - (sec_103 D δ g h - sec_103 D δ g' h)) ≤ w (exists_integral_adjoint_separator D h) := by
  have h1 := factor_mul_left_error D w δ hA h_loc_7101 (div_ne_zero hg hg') hg' hh
  rw [div_mul_cancel₀ g hg'] at h1
  have e : sec_103 D δ (g / g') h - (sec_103 D δ g h - sec_103 D δ g' h) =
      -(sec_103 D δ g h - sec_103 D δ (g / g') h - sec_103 D δ g' h) := by ring
  rw [e, Valuation.map_neg]
  exact h1

theorem factor_product_right_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ)
    (h_loc_7101 : (2 : F) ≠ 0) {g h h' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    w (sec_103 D δ g (h / h') - (sec_103 D δ g h - sec_103 D δ g h')) ≤ w (exists_integral_adjoint_separator D g) := by
  have e : sec_103 D δ g (h / h') - (sec_103 D δ g h - sec_103 D δ g h') =
      -(sec_103 D δ (h / h') g - (sec_103 D δ h g - sec_103 D δ h' g)) := by
    rw [section_factor_antisymm_1 D δ g (h / h'), section_factor_antisymm_1 D δ g h, section_factor_antisymm_1 D δ g h']
    ring
  rw [e, Valuation.map_neg]
  exact factor_product_left_bound D w δ hA h_loc_7101 hh hh' hg

theorem valuation_middle_le {F : Type} [Field F] (w : Valuation F Γ) {x y z X Y Z : F} {M : Γ}
    (hx : w x = w z) (hy : w y = w z) (hz : z ≠ 0) (hk : w (y * X + x * Y) ≤ w (z * Z))
    (hX : w X ≤ M) (int_109 : w Z ≤ M) : w Y ≤ M := by
  have h_loc_8439 : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact h_loc_8439.ne hx
  have e : Y = ((y * X + x * Y) - y * X) / x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx0]
  rw [e, map_div₀, hx, div_le_iff₀ h_loc_8439]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · refine hk.trans ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul_left int_109 _
  · rw [map_mul, hy, mul_comm]
    exact mul_le_mul_left hX _

theorem generic_relations_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem dyadic_local_quadratic_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : Com_101 D u) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (hO : pair_sum_valuation_lt_threshold w u) :
    derivation_valuation_scale D w δ u ≤ max (f670928 D w u) (w (sec_103 D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7) := by
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  obtain ⟨⟨-, -, h_le_3523, -⟩, -⟩ := hL
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  have szp_100 : ∀ i, w (u i) = n746359 w u := by
    intro i
    have hle : w (u i) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    by_contra hne'
    have hlt : w (u i) < w (u j) := lt_of_lt_of_eq (lt_of_le_of_ne hle hne') hj
    have h := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hlt] at h
    exact (lt_irrefl _) (lt_of_lt_of_eq h hj)
  have lie_103 : n746359 w u ≠ 0 := by
    rw [← szp_100 0]
    exact (Valuation.ne_zero_iff w).mpr (eva_108 0)
  have hnA : ∀ v : Fin 4 → F, (∀ i, w (v i) = n746359 w u) → n746359 w v = n746359 w u := by
    intro v wed_100
    refine le_antisymm (Finset.sup_le fun i _ => (wed_100 i).le) ?_
    rw [← wed_100 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  have hjk : ∀ v : Fin 4 → F, (∀ i, w (v i) = n746359 w u) →
      jacobian_matrix_identity D w δ v = w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
    intro v wed_100
    unfold jacobian_matrix_identity
    rw [hnA v wed_100, map_mul, map_pow, map_prod]
    simp only [wed_100, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 lie_103)
  obtain ⟨E, h_loc_18443⟩ : ∃ E, E = Finset.univ.sup fun c : Fin 4 × Fin 4 =>
      w (exists_integral_adjoint_separator D (u c.1 / u c.2)) := ⟨_, rfl⟩
  have hE : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ E := fun i j => by
    rw [h_loc_18443]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
      (Finset.mem_univ (i, j))
  have h_le_7831 : E ^ 7 ≤ f670928 D w u := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => w (exists_integral_adjoint_separator D (u c.1 / u c.2)))
    have hc' : E = w (exists_integral_adjoint_separator D (u c.1 / u c.2)) := h_loc_18443.trans hc
    have hp : pp D w u c.1 c.2 = w (exists_integral_adjoint_separator D (u c.1 / u c.2)) ^ 7 := by
      unfold pp
      rw [map_mul, map_mul, map_pow, szp_100, szp_100, ← sq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 lie_103)
    rw [hc', ← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  obtain ⟨M, h_arg_5284⟩ : ∃ M, M = max E (w (sec_103 D δ (-u 1 / u 3) (-u 2 / u 3))) := ⟨_, rfl⟩
  have hom : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ M := fun i j => by
    rw [h_arg_5284]
    exact le_max_of_le_left (hE i j)
  have h3 : u 3 ≠ 0 := eva_108 3
  have hq : ∀ i j, u i / u j ≠ 0 := fun i j => div_ne_zero (eva_108 i) (eva_108 j)
  have s0 : w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ≤ M := by
    have blo_104 : w (sec_103 D δ (-(u 1 / u 3)) (-(u 2 / u 3))) ≤ M := by
      rw [h_arg_5284, ← neg_div, ← neg_div]
      exact le_max_right _ _
    have hA1 := factor_neg_left_error D w δ hA h_loc_7101 (hq 1 3) (neg_ne_zero.mpr (hq 2 3))
    rw [log_deriv_neg_eq_3, Valuation.map_sub_swap] at hA1
    have hB := valuation_le_of_sub_le w (hA1.trans (hom 2 3)) blo_104
    have hA2 := automorphy_factor_neg_error D w δ hA h_loc_7101 (hq 1 3) (hq 2 3)
    rw [Valuation.map_sub_swap] at hA2
    exact valuation_le_of_sub_le w (hA2.trans (hom 1 3)) hB
  have matrix_comparison_of_local_data := (h_le_3523 K F D u hu w δ q h2 hA hF (szp_100 3)).1
  have s1 : w (sec_103 D δ (u 0 / u 3) (u 2 / u 3)) ≤ M :=
    valuation_middle_le w ((szp_100 0).trans (szp_100 3).symm) ((szp_100 1).trans (szp_100 3).symm) h3 matrix_comparison_of_local_data
      s0 (hom 2 3)
  have h_loc_13680 : ∀ i, w ((u ∘ Equiv.swap 1 2) i) = n746359 w u := fun i => szp_100 _
  have valuation_condition_of_analytic_hypotheses := (h_le_3523 K F D (u ∘ Equiv.swap 1 2) (generic_relations_perm_1 hu _) w δ q h2 hA hF
    (by rw [hnA _ h_loc_13680]; exact h_loc_13680 3)).1
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  have spe_100 : Equiv.swap (1 : Fin 4) 2 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, e0, e1, e2, spe_100] at valuation_condition_of_analytic_hypotheses
  have s2 : w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ M := by
    have hX : w (sec_103 D δ (u 2 / u 3) (u 1 / u 3)) ≤ M := by
      rw [section_factor_antisymm_1, Valuation.map_neg]
      exact s0
    have h' := valuation_middle_le w ((szp_100 0).trans (szp_100 3).symm) ((szp_100 2).trans (szp_100 3).symm)
      h3 valuation_condition_of_analytic_hypotheses hX (hom 1 3)
    rw [section_factor_antisymm_1, Valuation.map_neg]
    exact h'
  have hba : (u 1 / u 3) / (u 0 / u 3) = u 1 / u 0 := by field_simp
  have hca : (u 2 / u 3) / (u 0 / u 3) = u 2 / u 0 := by field_simp
  have mul_vec_eq_zero_of_det_ne_zero : w (sec_103 D δ (u 1 / u 0) (u 2 / u 0)) ≤ M := by
    have t1 := factor_product_left_bound D w δ hA h_loc_7101 (hq 1 3) (hq 0 3)
      (div_ne_zero (hq 2 3) (hq 0 3))
    rw [hba, hca] at t1
    have t2 := factor_product_right_bound D w δ hA h_loc_7101 (hq 1 3) (hq 2 3) (hq 0 3)
    rw [hca] at t2
    have matrix_submodule_bound_combined := factor_product_right_bound D w δ hA h_loc_7101 (hq 0 3) (hq 2 3) (hq 0 3)
    rw [hca] at matrix_submodule_bound_combined
    have idempotent_1 : sec_103 D δ (u 0 / u 3) (u 0 / u 3) = 0 := by simp [sec_103, symbol]
    rw [idempotent_1, sub_zero] at matrix_submodule_bound_combined
    have evr_100 : w (sec_103 D δ (u 1 / u 3) (u 2 / u 0)) ≤ M :=
      valuation_le_of_sub_le w (t2.trans (hom 1 3)) (Valuation.map_sub_le w s0 s2)
    have blm_100 : w (sec_103 D δ (u 0 / u 3) (u 2 / u 0)) ≤ M := valuation_le_of_sub_le w (matrix_submodule_bound_combined.trans (hom 0 3)) s1
    exact valuation_le_of_sub_le w (t1.trans (hom 2 0)) (Valuation.map_sub_le w evr_100 blm_100)
  unfold derivation_valuation_scale
  refine Finset.sup_le fun k _ => ?_
  rw [hjk (u ∘ Equiv.swap 0 k) fun i => szp_100 _]
  have hb : w (sec_103 D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ M := by
    fin_cases k <;> simp [Equiv.swap_apply_def] <;> assumption
  rw [h_arg_5284] at hb
  rcases le_max_iff.mp hb with h | h
  · exact le_max_of_le_left ((pow_le_pow_left' h 7).trans h_le_7831)
  · exact le_max_of_le_right (pow_le_pow_left' h 7)

theorem seventh_power_max_comparison {F : Type} [Field F] (w : Valuation F Γ) (H X P : F) (e J n : Γ)
    (hP : w P ^ 7 ≤ e ^ 2) (hX : w (H - X ^ 2 - P) ^ 7 < max e (w X ^ 7) ^ 2)
    (hn : n ≤ max e (w X ^ 7)) (blo_104 : J ≤ max e n) (hH : w H ^ 7 < max e J ^ 2) :
    J ≤ e ∧ w H ^ 7 < e ^ 2 := by
  have h_loc_19144 : J ≤ e := by
    by_contra hc
    push Not at hc
    have smo_100 : e < n := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hc blo_104) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    have h_exists_25 : J ≤ n := by rwa [max_eq_right smo_100.le] at blo_104
    have h_loc_17223 : e < w X ^ 7 := by
      rcases lt_max_iff.1 (lt_of_lt_of_le smo_100 hn) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    rw [max_eq_right h_loc_17223.le] at hX hn
    have hsq : (w X ^ 7) ^ 2 = w (X ^ 2) ^ 7 := by
      simp only [w.map_pow, ← pow_mul]
    have hP2 : w P < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rw [← hsq]
      exact lt_of_le_of_lt hP (pow_lt_pow_left₀ h_loc_17223 zero_le two_ne_zero)
    have hR : w (H - X ^ 2 - P) < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rwa [← hsq]
    have h_loc_18716 : w (P + (H - X ^ 2 - P)) < w (X ^ 2) := w.map_add_lt hP2 hR
    have h_cont_93 : w H = w (X ^ 2) := by
      have hsplit : H = X ^ 2 + (P + (H - X ^ 2 - P)) := by ring
      rw [hsplit, w.map_add_eq_of_lt_left h_loc_18716]
    have h_loc_15676 : max e J ^ 2 ≤ w H ^ 7 := by
      rw [max_eq_right hc.le, h_cont_93, ← hsq]
      exact pow_le_pow_left' (h_exists_25.trans hn) 2
    exact absurd hH (not_lt.2 h_loc_15676)
  refine ⟨h_loc_19144, ?_⟩
  rwa [max_eq_left h_loc_19144] at hH

theorem tuple_max_eq_of_constant {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ)
    (wed_100 : ∀ k, w (v k) = c) : n746359 w v = c := by
  apply le_antisymm
  · exact Finset.sup_le fun k _ => (wed_100 k).le
  · rw [← wed_100 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)

theorem pair_weight_eq_pow {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ) (wed_100 : ∀ k, w (v k) = c) (hc : c ≠ 0)
    (i j : Fin 4) : pp D w v i j = w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 := by
  unfold pp
  rw [tuple_max_eq_of_constant w v c wed_100, map_mul, map_mul, map_pow, wed_100, wed_100,
    show c * c * w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 = w (exists_integral_adjoint_separator D (v i / v j)) ^ 7 * c ^ 2 by
      rw [sq, mul_comm]]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)

theorem log_deriv_div_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold exists_integral_adjoint_separator
  rw [h]
  field_simp
  ring

theorem exists_coordinate_eq_max {F : Type} [Field F] {w : Valuation F Γ} {u : Fin 4 → F}
    (hO : pair_sum_valuation_lt_threshold w u) (k : Fin 4) : w (u k) = n746359 w u := by
  obtain ⟨com_109, -, matrix_comparison_of_local_data⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hle : w (u k) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h1 : w (u com_109) = n746359 w u := matrix_comparison_of_local_data.symm
  have h2 := hO com_109 k
  rw [Valuation.map_add_eq_of_lt_left w (h1 ▸ hlt), h1] at h2
  exact lt_irrefl _ h2

theorem smooth_frame_value_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) (X : F)
    (hX : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u - X ^ 2 - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 <
      max (f670928 D S.wei_121 u) (S.wei_121 X ^ 7) ^ 2)
    (hH : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) ^ 7 < f670928 D S.wei_121 u ^ 2) :
    directional_valuation_quadruple_condition u S (X / exists_integral_adjoint_separator D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, int_109, hO⟩ := hS
  have hN : ∀ k, S.wei_121 (u k) = n746359 S.wei_121 u := exists_coordinate_eq_max hO
  have lie_103 : n746359 S.wei_121 u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero S.wei_121).2 (hu.ne 0)
  have hpp : ∀ i j, pp D S.wei_121 u i j = S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ^ 7 :=
    pair_weight_eq_pow D S.wei_121 u _ hN lie_103
  have h_loc_6738 : ∀ (t : Fin 3) i j,
      pp D S.wei_121 (mul_eq_map_inv_of_inv_eq t u) i j = S.wei_121 (exists_integral_adjoint_separator D (mul_eq_map_inv_of_inv_eq t u i / mul_eq_map_inv_of_inv_eq t u j)) ^ 7 :=
    fun t => pair_weight_eq_pow D S.wei_121 (mul_eq_map_inv_of_inv_eq t u) _ (fun k => hN _) lie_103
  have hx : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hu.ne k) (hu.ne 3)
  have hdiff : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i / u 3) - exists_integral_adjoint_separator D (u j / u 3) := by
    intro i j
    rw [← log_deriv_div_4 D (hx i) (hx j)]
    congr 1
    field_simp [hu.ne i, hu.ne j, hu.ne 3]
  have h_loc_14523 : exists_integral_adjoint_separator D (u 3 / u 3) = 0 := by
    rw [div_self (hu.ne 3)]
    simp [exists_integral_adjoint_separator]
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 3))) (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))))
      (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) := ⟨_, rfl⟩
  have haM : ∀ k, S.wei_121 (exists_integral_adjoint_separator D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k <;> simp [hM, h_loc_14523]
  have hom : ∀ i j, S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ≤ M := fun i j => by
    rw [hdiff]
    exact (S.wei_121.map_sub _ _).trans (max_le (haM i) (haM j))
  have h_le_2874 : f670928 D S.wei_121 u ≤ M ^ 7 := by
    unfold w_arith.LevelSeven_1.f670928
    exact Finset.sup_le fun c _ => by
      rw [hpp]
      exact pow_le_pow_left₀ zero_le (hom _ _) 7
  have h_le_8013 : ∀ k, S.wei_121 (exists_integral_adjoint_separator D (u k / u 3)) ^ 7 ≤ f670928 D S.wei_121 u := fun k => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
      (Finset.mem_univ (k, 3))
  have hMk : ∃ k, S.wei_121 (exists_integral_adjoint_separator D (u k / u 3)) = M := by
    rcases le_total (max (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 3))) (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))))
      (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) with h | h
    · exact ⟨2, by rw [hM, max_eq_right h]⟩
    · rcases le_total (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 3))) (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) with h' | h'
      · exact ⟨1, by rw [hM, max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [hM, max_eq_left h, max_eq_left h']⟩
  have h_le_3561 : M ^ 7 ≤ f670928 D S.wei_121 u := by
    obtain ⟨k, hk⟩ := hMk
    rw [← hk]
    exact h_le_8013 k
  have first_period_eq : M ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hu.mat_109
    intro h0
    have h1 := hom i j
    rw [h0] at h1
    have h2 := (map_eq_zero S.wei_121).1 (le_antisymm h1 zero_le)
    exact div_ne_zero hij (div_ne_zero (hu.ne i) (hu.ne j)) h2
  have h_le_7479 : 0 < M := zero_lt_iff.2 first_period_eq
  have hsum : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    field_simp [hu.ne 3]
    linear_combination h
  have hDs : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    rw [← map_add, ← map_add, hsum]
    simp
  have hR : exists_integral_adjoint_separator D (u 0 / u 3) + exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3) =
      exists_integral_adjoint_separator D (u 0 / u 3) * (u 0 / u 3 + 1) + exists_integral_adjoint_separator D (u 1 / u 3) * (u 1 / u 3 + 1) +
        exists_integral_adjoint_separator D (u 2 / u 3) * (u 2 / u 3 + 1) := by
    have e : ∀ k, exists_integral_adjoint_separator D (u k / u 3) * (u k / u 3) = D (u k / u 3) :=
      fun k => div_mul_cancel₀ _ (hx k)
    linear_combination -(e 0) - e 1 - e 2 - hDs
  have hη : ∀ k, S.wei_121 (u k / u 3 + 1) < 1 := fun k => by
    rw [show u k / u 3 + 1 = (u k + u 3) / u 3 by field_simp [hu.ne 3], map_div₀, hN 3]
    exact (div_lt_one₀ (zero_lt_iff.2 lie_103)).2 (hO k 3)
  have h_loc_5629 : ∀ k, S.wei_121 (exists_integral_adjoint_separator D (u k / u 3) * (u k / u 3 + 1)) < M := fun k => by
    rw [map_mul]
    calc _ ≤ M * S.wei_121 (u k / u 3 + 1) := by gcongr; exact haM k
      _ < M * 1 := mul_lt_mul_of_pos_left (hη     k) h_le_7479
      _ = M := mul_one M
  have h_loc_6413 : S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 3) + exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3)) < M := by
    rw [hR]
    exact S.wei_121.map_add_lt (S.wei_121.map_add_lt (h_loc_5629 0) (h_loc_5629 1)) (h_loc_5629 2)
  have h2 : S.wei_121 2 < 1 := by
    have h := S.small
    simpa using h
  have h_ne_209 : ∀ y, S.wei_121 y ≤ M → S.wei_121 (2 * y) < M := fun y hy => by
    rw [map_mul]
    calc S.wei_121 2 * S.wei_121 y ≤ S.wei_121 2 * M := by gcongr
      _ < 1 * M := mul_lt_mul_of_pos_right h2               h_le_7479
      _ = M := one_mul M
  have hz : ∀ t, f670928 D S.wei_121 u ≤ o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq t u) := fun t => not_lt.1 fun h => int_109 ⟨t, h⟩
  have key : ∀ y z : F, S.wei_121 y < M → S.wei_121 z < M →
      ¬ f670928 D S.wei_121 u ≤ max (S.wei_121 y ^ 7) (S.wei_121 z ^ 7) := by
    intro y z hy hz' h
    have h7 := h.trans_lt (max_lt (pow_lt_pow_left₀ hy zero_le (by norm_num))
      (pow_lt_pow_left₀ hz' zero_le (by norm_num)))
    exact lt_irrefl _ (h_le_3561.trans_lt h7)
  have n0 : o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq 0 u) =
      max (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7) (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7) := by
    unfold w_arith.LevelSeven_1.o153732
    rw [h_loc_6738, h_loc_6738]
    rfl
  have n1 : o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq 1 u) =
      max (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 2)) ^ 7) (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7) := by
    unfold w_arith.LevelSeven_1.o153732
    rw [h_loc_6738, h_loc_6738]
    rfl
  have power_growth_estimate_of_le_pow : o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq 2 u) =
      max (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7) (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 1)) ^ 7) := by
    unfold w_arith.LevelSeven_1.o153732
    rw [h_loc_6738, h_loc_6738]
    rfl
  have hc' : S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) = M := by
    by_contra eva_108
    have hlt := lt_of_le_of_ne (haM 2) eva_108
    refine key (exists_integral_adjoint_separator D (u 0 / u 1)) (exists_integral_adjoint_separator D (u 2 / u 3)) ?_ hlt (n0 ▸ hz 0)
    rw [show exists_integral_adjoint_separator D (u 0 / u 1) = (exists_integral_adjoint_separator D (u 0 / u 3) + exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3)) -
      2 * exists_integral_adjoint_separator D (u 1 / u 3) - exists_integral_adjoint_separator D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.wei_121.map_sub_lt (S.wei_121.map_sub_lt h_loc_6413 (h_ne_209 _ (haM 1))) hlt
  have ha' : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) = M := by
    by_contra eva_108
    have hlt := lt_of_le_of_ne (haM 1) eva_108
    refine key (exists_integral_adjoint_separator D (u 0 / u 2)) (exists_integral_adjoint_separator D (u 1 / u 3)) ?_ hlt (n1 ▸ hz 1)
    rw [show exists_integral_adjoint_separator D (u 0 / u 2) = (exists_integral_adjoint_separator D (u 0 / u 3) + exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3)) -
      exists_integral_adjoint_separator D (u 1 / u 3) - 2 * exists_integral_adjoint_separator D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.wei_121.map_sub_lt (S.wei_121.map_sub_lt h_loc_6413 hlt) (h_ne_209 _ (haM 2))
  have ha0 : S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 3)) = M := by
    by_contra eva_108
    have hlt := lt_of_le_of_ne (haM 0) eva_108
    refine key (exists_integral_adjoint_separator D (u 0 / u 3)) (exists_integral_adjoint_separator D (u 2 / u 1)) hlt ?_ (power_growth_estimate_of_le_pow ▸ hz 2)
    rw [show exists_integral_adjoint_separator D (u 2 / u 1) = (exists_integral_adjoint_separator D (u 0 / u 3) + exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3)) -
      exists_integral_adjoint_separator D (u 0 / u 3) - 2 * exists_integral_adjoint_separator D (u 1 / u 3) by rw [hdiff]; ring]
    exact S.wei_121.map_sub_lt (S.wei_121.map_sub_lt h_loc_6413 hlt) (h_ne_209 _ (haM 1))
  have hac : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3)) = M := by
    rw [show exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3) = -exists_integral_adjoint_separator D (u 0 / u 3) +
      (exists_integral_adjoint_separator D (u 0 / u 3) + exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3)) by ring,
      S.wei_121.map_add_eq_of_lt_left, S.wei_121.map_neg, ha0]
    rw [S.wei_121.map_neg, ha0]
    exact h_loc_6413
  have hP : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) = M ^ 2 := by
    rw [map_mul, ha', hc', sq]
  have h_le_3515 : S.wei_121 X ^ 7 ≤ f670928 D S.wei_121 u := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le, show (S.wei_121 X ^ 7) ^ 2 = (S.wei_121 X ^ 2) ^ 7 by
      rw [← pow_mul, ← pow_mul]] at hX
    have hE := lt_of_pow_lt_pow_left₀ 7 zero_le hX
    have h_le_7456 : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) < S.wei_121 X ^ 2 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans ?_)
      rw [show (S.wei_121 X ^ 2) ^ 7 = (S.wei_121 X ^ 7) ^ 2 by rw [← pow_mul, ← pow_mul]]
      exact pow_lt_pow_left₀ hgt zero_le two_ne_zero
    have hP' : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) < S.wei_121 X ^ 2 := by
      rw [hP]
      exact pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 7 zero_le (h_le_3561.trans_lt hgt)) zero_le
        two_ne_zero
    have h3 : S.wei_121 (X ^ 2) < S.wei_121 X ^ 2 := by
      rw [show X ^ 2 = transfer_derivation_bounds D S.δ0 q0 u - (transfer_derivation_bounds D S.δ0 q0 u - X ^ 2 -
        exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) by ring]
      exact S.wei_121.map_sub_lt (S.wei_121.map_sub_lt h_le_7456 hE) hP'
    rw [map_pow] at h3
    exact lt_irrefl _ h3
  have hmax : max (f670928 D S.wei_121 u) (S.wei_121 X ^ 7) ≤ M ^ 7 := max_le h_le_2874 (h_le_3515.trans h_le_2874)
  have h_loc_9173 : (M ^ 7) ^ 2 = (M ^ 2) ^ 7 := by rw [← pow_mul, ← pow_mul]
  have hE : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u - X ^ 2 - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hX.trans_le ?_)
    rw [← h_loc_9173]
    exact pow_le_pow_left₀ zero_le hmax 2
  have hle_122 : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans_le ?_)
    rw [← h_loc_9173]
    exact pow_le_pow_left₀ zero_le h_le_2874 2
  have hY : S.wei_121 (X ^ 2 - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) < M ^ 2 := by
    rw [show X ^ 2 - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) = transfer_derivation_bounds D S.δ0 q0 u -
      (transfer_derivation_bounds D S.δ0 q0 u - X ^ 2 - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) -
      2 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) by ring]
    refine S.wei_121.map_sub_lt (S.wei_121.map_sub_lt hle_122 hE) ?_
    rw [map_mul, hP]
    exact mul_lt_of_lt_one_left (pow_pos h_le_7479 2) h2
  have hX2 : S.wei_121 X ^ 2 = M ^ 2 := by
    rw [← map_pow, ← hP]
    exact S.wei_121.map_eq_of_sub_lt (by rw [hP]; exact hY)
  have h_mem_432 : S.wei_121 X = M :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.ge)
  have harnack_imaginary_part : exists_integral_adjoint_separator D (u 1 / u 3) ≠ 0 := fun h => first_period_eq (by rw [← ha', h, map_zero])
  have hτ : S.wei_121 (X / exists_integral_adjoint_separator D (u 1 / u 3)) = 1 := by
    rw [map_div₀, h_mem_432, ha', div_self first_period_eq]
  refine ⟨harnack_imaginary_part, ?_, hτ, ?_⟩
  · rw [show exists_integral_adjoint_separator D (u 2 / u 3) - (X / exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) =
      -(X ^ 2 - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) / exists_integral_adjoint_separator D (u 1 / u 3) by
        field_simp
        ring, map_div₀, Valuation.map_neg, ha']
    exact (div_lt_iff₀ h_le_7479).2 (by rw [← sq]; exact hY)
  · have e : (X / exists_integral_adjoint_separator D (u 1 / u 3) + 1) ^ 2 =
        (exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3)) / exists_integral_adjoint_separator D (u 1 / u 3) +
          ((X ^ 2 - exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3)) / exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 +
            2 * (X / exists_integral_adjoint_separator D (u 1 / u 3))) := by
      field_simp
      ring
    have h1 : S.wei_121 ((exists_integral_adjoint_separator D (u 1 / u 3) + exists_integral_adjoint_separator D (u 2 / u 3)) / exists_integral_adjoint_separator D (u 1 / u 3)) = 1 := by
      rw [map_div₀, hac, ha', div_self first_period_eq]
    have hsq : S.wei_121 ((X / exists_integral_adjoint_separator D (u 1 / u 3) + 1) ^ 2) = 1 := by
      rw [e, S.wei_121.map_add_eq_of_lt_left, h1]
      rw [h1]
      refine S.wei_121.map_add_lt ?_ ?_
      · rw [map_div₀, map_pow, ha']
        exact (div_lt_one₀ (pow_pos h_le_7479 2)).2 hY
      · rw [map_mul, hτ, mul_one]
        exact h2
    rw [map_pow] at hsq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))

theorem exists_lex_coordinates_of_ne_zero_2 {a : Γ} (ha : a ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ, a = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧
      eta_100 a = r ∧ sum_109 a = -n := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  refine ⟨(ofLex (Multiplicative.toAdd b)).1, (ofLex (Multiplicative.toAdd b)).2, ?_, ?_, ?_⟩
  · rfl
  · simp [eta_100, ha]
  · simp [sum_109, ha]

theorem lex_value_lt_iff_2 (r s : ℝ) (n m : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ n < m := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem one_eq_coe_of_add_lex_zero_pair :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem sum_compl_coordinates_one : sum_109 (1 : Γ) = 0 := by
  have h1 := one_eq_coe_of_add_lex_zero_pair
  rw [h1]; simp [sum_109]

theorem order_mul_of_ne_zero_4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨r, n, rfl, -, hn⟩ := exists_lex_coordinates_of_ne_zero_2 ha
  obtain ⟨s, m, rfl, -, hm⟩ := exists_lex_coordinates_of_ne_zero_2 hb
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add]
  have h : ((Multiplicative.ofAdd (toLex (r, n) + toLex (s, m)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≠ 0 :=
    WithZero.coe_ne_zero
  simp only [sum_109, h, dite_false, WithZero.unzero_coe, toAdd_ofAdd]
  show -(n + m) = -n + -m
  ring

theorem order_pow_of_ne_zero {a : Γ} (ha : a ≠ 0) (k : ℕ) : sum_109 (a ^ k) = k * sum_109 a := by
  induction k with
  | zero => rw [pow_zero, sum_compl_coordinates_one]; simp
  | succ k ih =>
    rw [pow_succ, order_mul_of_ne_zero_4 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem order_max_one (x : Γ) (hx : eta_100 x = 0) : sum_109 (max 1 x) = min 0 (sum_109 x) := by
  by_cases h0 : x = 0
  · subst h0; rw [max_eq_left zero_le, sum_compl_coordinates_one]; simp [sum_109]
  obtain ⟨r, n, rfl, hr, hn⟩ := exists_lex_coordinates_of_ne_zero_2 h0
  have hr0 : r = 0 := by rw [← hr, hx]
  subst hr0
  have h1 := one_eq_coe_of_add_lex_zero_pair
  rw [hn]
  rcases le_or_gt n 0 with form_nonneg_of_mem | form_nonneg_of_mem
  · have : ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤ 1 := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, form_nonneg_of_mem⟩
    rw [max_eq_left this, sum_compl_coordinates_one]; omega
  · have : (1 : Γ) ≤
        ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, form_nonneg_of_mem.le⟩
    rw [max_eq_right this, ← hn]; omega

theorem weight_strict_mono {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha0 : sum_109 a = 0) (analytic_polynomial_condition_of_special_linear : sum_109 b = 0)
    (h : a < b) : eta_100 a < eta_100 b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := exists_lex_coordinates_of_ne_zero_2 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := exists_lex_coordinates_of_ne_zero_2 hb
  rw [lex_value_lt_iff_2] at h
  rw [hr, hs]
  rcases h with h | ⟨-, h⟩
  · exact h
  · omega

theorem lt_of_weight_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := exists_lex_coordinates_of_ne_zero_2 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := exists_lex_coordinates_of_ne_zero_2 hb
  rw [lex_value_lt_iff_2]; left; rwa [← hr, ← hs]

theorem weight_one : eta_100 (1 : Γ) = 0 := by
  have h1 := one_eq_coe_of_add_lex_zero_pair
  rw [h1]; simp [eta_100]

theorem log_deriv_quotient_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem directional_eq_of_sub_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DirectionalValuationData p K F D) (d : S.Dir) {x y : F} (h : S.wei_121 (x - y) < S.wei_121 y) :
    S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hy : y ≠ 0 := by
    intro hy; rw [hy, map_zero] at h; exact absurd h (not_lt.mpr zero_le)
  have h1 := weight_strict_mono ((S.wei_121.ne_zero_iff).mpr hxy) ((S.wei_121.ne_zero_iff).mpr hy)
    (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _) h
  rw [← S.size d (x - y), ← S.size d y] at h1
  have h2 := lt_of_weight_lt (((S.w d).ne_zero_iff).mpr hxy) (((S.w d).ne_zero_iff).mpr hy) h1
  have : x = y + (x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ h2]

theorem valuation_mul_lt {F : Type} [Field F] (v : Valuation F Γ) {s x : F} {N α : Γ}
    (hs : v s < N) (hx : v x ≤ α) (hα : α ≠ 0) : v (s * x) < N * α := by
  rw [map_mul]
  calc v s * v x ≤ v s * α := mul_le_mul_right hx _
    _ < N * α := (mul_lt_mul_iff_left₀ (zero_lt_iff.mpr hα)).mpr hs

theorem smooth_directional_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) (d : S.Dir) :
    sum_109 (f670928 D (S.w d) u) = 7 * (sum_109 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) + 2 * min 0 (sum_109 (S.w d τ))) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨h_ne_zero_861, hCA, hτ1, h_arg_7530⟩ := hτ
  have eva_108 := hu.ne
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have hN : ∀ j, S.wei_121 (u j) = n746359 S.wei_121 u := by
    intro j
    apply le_antisymm (Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ j))
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.wei_121 (u i))
    have hk' : n746359 S.wei_121 u = S.wei_121 (u k) := hk
    by_contra hlt
    rw [not_le, hk] at hlt
    have := hO k j
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hk'] at this
    exact lt_irrefl _ this
  have hU : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    rw [← Valuation.map_neg (S.w d) (u 3)]
    apply directional_eq_of_sub_lt
    rw [Valuation.map_neg, sub_neg_eq_add, hN 3]
    exact hO i 3
  have h_loc_1758 : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hU i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (eva_108 3)
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = fun i => exists_integral_adjoint_separator D (u i) := ⟨_, rfl⟩
  have hom : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = E i - E j := fun i j => by
    rw [hE]; exact log_deriv_quotient_4 D (eva_108 i) (eva_108 j)
  have he : ∀ i, u i * E i = D (u i) := fun i => by
    rw [hE]; simp only [exists_integral_adjoint_separator]; field_simp [eva_108 i]
  rw [hom] at h_ne_zero_861 hCA
  rw [hom] at hCA
  rw [hom]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hsum; simpa [map_add] using this
  have hrel : u 0 * (E 0 - E 3) + u 1 * (E 1 - E 3) + u 2 * (E 2 - E 3) = 0 := by
    linear_combination he 0 + he 1 + he 2 + he 3 + hD - E 3 * hsum
  set A := E 1 - E 3 with h_arg_14139
  set B := E 0 - E 3 with h_arg_4920
  set C := E 2 - E 3 with h_loc_13171
  set α := S.wei_121 A with hα
  have hα0 : α ≠ 0 := (S.wei_121.ne_zero_iff).mpr h_ne_zero_861
  have h_ne_zero_1280 : (0 : Γ) < α := zero_lt_iff.mpr hα0
  have h_loc_25007 : S.wei_121 (u 3) ≠ 0 := (S.wei_121.ne_zero_iff).mpr (eva_108 3)
  have hQ : S.wei_121 (τ ^ 2 * A) = α := by rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hP : S.wei_121 ((τ + 1) ^ 2 * A) = α := by rw [map_mul, map_pow, h_arg_7530, one_pow, one_mul]
  have h_mem_890 : S.wei_121 (τ * A) = α := by rw [map_mul, hτ1, one_mul]
  have hC : S.wei_121 C = α := by
    rw [← hQ]; apply Valuation.map_eq_of_sub_lt; rw [hQ]; exact hCA
  have hB : S.wei_121 B ≤ α := by
    have e1 : u 0 * B = -(u 1 * A + u 2 * C) := by linear_combination hrel
    have e2 : S.wei_121 (u 0 * B) ≤ S.wei_121 (u 3) * α := by
      rw [e1, Valuation.map_neg]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hN 1, hN 3]
      · rw [map_mul, hN 2, hN 3, hC]
    rw [map_mul, hN 0, ← hN 3] at e2
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr h_loc_25007)).mp e2
  have h_le_8449 : ∀ x : F, S.wei_121 x ≤ α → S.wei_121 (2 * x) < α := fun x hx => by
    rw [map_mul]
    calc S.wei_121 2 * S.wei_121 x ≤ S.wei_121 2 * α := mul_le_mul_right hx _
      _ < α := mul_lt_of_lt_one_left h_ne_zero_1280 h2
  have eval2_smul_of_is_homogeneous : ∀ i x, S.wei_121 x ≤ α → S.wei_121 ((u i + u 3) * x) < S.wei_121 (u 3) * α := fun i x hx =>
    valuation_mul_lt _ (by rw [hN 3]; exact hO i 3) hx hα0
  have h_lt_317 : S.wei_121 (B + A + C) < α := by
    have e1 : u 3 * (B + A + C) = (u 0 + u 3) * B + (u 1 + u 3) * A + (u 2 + u 3) * C := by
      linear_combination -hrel
    have e2 : S.wei_121 (u 3 * (B + A + C)) < S.wei_121 (u 3) * α := by
      rw [e1]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (eval2_smul_of_is_homogeneous 0 B hB) (eval2_smul_of_is_homogeneous 1 A le_rfl))
        (eval2_smul_of_is_homogeneous 2 C hC.le)
    rw [map_mul] at e2
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr h_loc_25007)).mp e2
  have residue_difference_mem : S.w d C = S.w d (τ ^ 2 * A) := by
    apply directional_eq_of_sub_lt; rw [hQ]; exact hCA
  have span_pow_le_derivation_filtration : S.w d B = S.w d ((τ + 1) ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) B]
    apply directional_eq_of_sub_lt
    rw [hP, show -B - (τ + 1) ^ 2 * A = -(B + A + C) + (C - τ ^ 2 * A) + -(2 * (τ * A)) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hCA) ?_
    · rw [Valuation.map_neg]; exact h_lt_317
    · rw [Valuation.map_neg]; exact h_le_8449 _ h_mem_890.le
  have h_loc_23768 : S.w d (A - C) = S.w d ((τ + 1) ^ 2 * A) := by
    apply directional_eq_of_sub_lt
    rw [hP, show A - C - (τ + 1) ^ 2 * A = -(C - τ ^ 2 * A) + -(2 * (τ * A)) + -(2 * (τ ^ 2 * A))
      by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_neg]; exact hCA
    · rw [Valuation.map_neg]; exact h_le_8449 _ h_mem_890.le
    · rw [Valuation.map_neg]; exact h_le_8449 _ hQ.le
  have h_loc_15181 : S.w d (B - A) = S.w d (τ ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) (B - A)]
    apply directional_eq_of_sub_lt
    rw [hQ, show -(B - A) - τ ^ 2 * A = -(B + A + C) + 2 * A + (C - τ ^ 2 * A) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (h_le_8449 _ le_rfl)) hCA
    rw [Valuation.map_neg]; exact h_lt_317
  have h_loc_11408 : S.w d (B - C) = S.w d A := by
    rw [← Valuation.map_neg (S.w d) (B - C)]
    apply directional_eq_of_sub_lt
    rw [show -(B - C) - A = -(B + A + C) + 2 * C by ring]
    refine Valuation.map_add_lt _ ?_ (h_le_8449 _ hC.le)
    rw [Valuation.map_neg]; exact h_lt_317
  set M := max 1 (S.w d τ) with hM
  set T := M ^ 2 * S.w d A with hT
  have hM1 : 1 ≤ M := le_max_left _ _
  have extend_rational_matrix_algebra : S.w d A ≤ T := by
    calc S.w d A = 1 * S.w d A := (one_mul _).symm
      _ ≤ T := mul_le_mul_left (one_le_pow_of_one_le' hM1 2) _
  have bQ : S.w d (τ ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    exact mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) 2) _
  have transform_root_certificate : S.w d ((τ + 1) ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_max_right _ _) ?_)
    rw [map_one]; exact le_max_left _ _

  have h_loc_24894 : S.w d (E 0 - E 1) ≤ T := by
    rw [show E 0 - E 1 = B - A by rw [h_arg_4920, h_arg_14139]; ring, h_loc_15181]; exact bQ
  have h_loc_1488 : S.w d (E 0 - E 2) ≤ T := by
    rw [show E 0 - E 2 = B - C by rw [h_arg_4920, h_loc_13171]; ring, h_loc_11408]; exact extend_rational_matrix_algebra
  have hlo_114 : S.w d (E 0 - E 3) ≤ T := span_pow_le_derivation_filtration.le.trans transform_root_certificate
  have hle_128 : S.w d (E 1 - E 2) ≤ T := by
    rw [show E 1 - E 2 = A - C by rw [h_arg_14139, h_loc_13171]; ring, h_loc_23768]; exact transform_root_certificate
  have h_loc_5799 : S.w d (E 1 - E 3) ≤ T := extend_rational_matrix_algebra
  have h_le_4294 : S.w d (E 2 - E 3) ≤ T := residue_difference_mem.le.trans bQ
  have rational_representation_exists : S.w d (E 1 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_loc_24894
  have h_loc_21176 : S.w d (E 2 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_loc_1488
  have h_le_3418 : S.w d (E 3 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hlo_114
  have h_loc_17239 : S.w d (E 2 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact hle_128
  have h_le_5410 : S.w d (E 3 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact h_loc_5799
  have h_loc_6072 : S.w d (E 3 - E 2) ≤ T := by rw [Valuation.map_sub_swap]; exact h_le_4294
  have hV : ∀ i j, S.w d (E i - E j) ≤ T := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (rw [sub_self, map_zero]; exact zero_le)
      | exact h_loc_24894 | exact h_loc_1488 | exact hlo_114 | exact rational_representation_exists | exact hle_128 | exact h_loc_5799
      | exact h_loc_21176 | exact h_loc_17239 | exact h_le_4294 | exact h_le_3418 | exact h_le_5410 | exact h_loc_6072
  have hpp : ∀ i j, pp D (S.w d) u i j = S.w d (E i - E j) ^ 7 := by
    intro i j
    show S.w d (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) / n746359 (S.w d) u ^ 2 = _
    rw [map_mul, map_mul, map_pow, hU i, hU j, h_loc_1758, hom, pow_two]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hu3 hu3)
  have hep : w_arith.LevelSeven_1.f670928 D (S.w d) u = T ^ 7 := by
    unfold w_arith.LevelSeven_1.f670928
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by rw [hpp]; exact pow_le_pow_left' (hV c.1 c.2) 7
    · rcases le_total (S.w d τ) 1 with h | h
      · have h_loc_17865 : T = S.w d (E 1 - E 3) := by
          show M ^ 2 * S.w d A = S.w d A
          rw [show M = 1 from max_eq_left h, one_pow, one_mul]
        rw [h_loc_17865, ← hpp 1 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (1, 3))
      · have h_loc_17865 : T = S.w d (E 2 - E 3) := by
          show M ^ 2 * S.w d A = S.w d C
          rw [show M = S.w d τ from max_eq_right h, residue_difference_mem, map_mul, map_pow]
        rw [h_loc_17865, ← hpp 2 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (2, 3))
  have first_period_eq : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have h_ne_zero_510 : S.w d A ≠ 0 := ((S.w d).ne_zero_iff).mpr h_ne_zero_861
  have adj_101 : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 first_period_eq) h_ne_zero_510
  have hlg : eta_100 (S.w d τ) = 0 := by rw [S.size d τ, hτ1, weight_one]
  rw [hep, order_pow_of_ne_zero adj_101 7, hT, order_mul_of_ne_zero_4 (pow_ne_zero 2 first_period_eq) h_ne_zero_510,
    order_pow_of_ne_zero first_period_eq 2, hM, order_max_one _ hlg]
  push_cast
  ring

theorem exists_lex_coordinates {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem primary_value_mk (r : ℝ) (n : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [eta_100]

theorem order_of_lex (r : ℝ) (n : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [sum_109]

theorem lex_value_mul_2 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem order_mul_1 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : sum_109 (γ * η) = sum_109 γ + sum_109 η := by
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates hγ
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates hη
  rw [lex_value_mul_2, order_of_lex, order_of_lex, order_of_lex]
  ring

theorem weight_mul_1 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : eta_100 (γ * η) = eta_100 γ + eta_100 η := by
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates hγ
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates hη
  rw [lex_value_mul_2, primary_value_mk, primary_value_mk, primary_value_mk]

theorem le_iff_order_ge {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : eta_100 γ = eta_100 η) :
    γ ≤ η ↔ sum_109 η ≤ sum_109 γ := by
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates hγ
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates hη
  rw [primary_value_mk, primary_value_mk] at h
  subst h
  rw [order_of_lex, order_of_lex, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem lt_of_strict_weight {γ η : Γ} (hη : η ≠ 0) (h : eta_100 γ < eta_100 η) : γ < η := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact pos_iff_ne_zero.2 hη
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates hγ
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates hη
  rw [primary_value_mk, primary_value_mk] at h
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem coordinates_one_2 : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  have h : (1 : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, primary_value_mk, order_of_lex]
  simp

theorem real_coord_mono_left {γ η : Γ} (hγ : γ ≠ 0) (h : γ ≤ η) : eta_100 γ ≤ eta_100 η := by
  by_contra hlt
  exact absurd h (not_le.mpr (lt_of_strict_weight hγ (lt_of_not_ge hlt)))

theorem log_value_inv_4 {γ : Γ} (h : γ ≠ 0) : eta_100 γ⁻¹ = -eta_100 γ := by
  have e := weight_mul_1 h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, coordinates_one_2.1] at e
  linarith

theorem order_nat_pow_1 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : sum_109 (γ ^ n) = n * sum_109 γ := by
  induction n with
  | zero => simp [coordinates_one_2.2]
  | succ n ih =>
    rw [pow_succ, order_mul_1 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem log_value_max {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (max a b) = max (eta_100 a) (eta_100 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (real_coord_mono_left ha h)]
  · rw [max_eq_left h, max_eq_left (real_coord_mono_left hb h)]


def value_relation (a b : Γ) : Prop := (a = 0 ↔ b = 0) ∧ eta_100 a = eta_100 b

theorem valuation_relation_mul {a a' b b' : Γ} (ha : value_relation a a')
    (hb : value_relation b b') : value_relation (a * b) (a' * b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [value_relation, h0, e]
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    simp [value_relation, h1, e]
  have h_loc_23187 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h_loc_21736 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨by simp [h0, h1, h_loc_23187, h_loc_21736], ?_⟩
  rw [weight_mul_1 h0 h1, weight_mul_1 h_loc_23187 h_loc_21736, ha.2, hb.2]

theorem equivalent_inv {a a' : Γ} (ha : value_relation a a') :
    value_relation a⁻¹ a'⁻¹ := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [value_relation, h0, e]
  have h_loc_23187 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  refine ⟨by simp [h0, h_loc_23187], ?_⟩
  rw [log_value_inv_4 h0, log_value_inv_4 h_loc_23187, ha.2]

theorem valuation_relation_div {a a' b b' : Γ} (ha : value_relation a a')
    (hb : value_relation b b') : value_relation (a / b) (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact valuation_relation_mul ha (equivalent_inv hb)

theorem valuation_relation_pow {a a' : Γ} (ha : value_relation a a') (n : ℕ) :
    value_relation (a ^ n) (a' ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_relation_mul ih ha

theorem equivalent_max {a a' b b' : Γ} (ha : value_relation a a')
    (hb : value_relation b b') : value_relation (max a b) (max a' b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    rw [h0, e, max_eq_right zero_le, max_eq_right zero_le]
    exact hb
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    rw [h1, e, max_eq_left zero_le, max_eq_left zero_le]
    exact ha
  have h_loc_23187 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h_loc_21736 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨⟨fun h => absurd h ?_, fun h => absurd h ?_⟩, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_loc_23187) (le_max_left _ _))
  · rw [log_value_max h0 h1, log_value_max h_loc_23187 h_loc_21736, ha.2, hb.2]

theorem compatible_finset_sup {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, value_relation (f i) (g i)) : value_relation (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact equivalent_max (h i) ih

theorem directional_base_compatible {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) : value_relation (S.w d g) (S.wei_121 g) :=
  ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩

theorem coordinate_max_relation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    value_relation (n746359 (S.w d) v) (n746359 S.wei_121 v) :=
  compatible_finset_sup _ _ _ fun i => directional_base_compatible S d (v i)

theorem pair_bound_equivalent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    value_relation (f670928 D (S.w d) v) (f670928 D S.wei_121 v) :=
  compatible_finset_sup _ _ _ fun _ =>
    valuation_relation_div (directional_base_compatible S d _)
      (valuation_relation_pow (coordinate_max_relation S d v) 2)

theorem jacobian_value_equivalent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F) :
    value_relation (jacobian_matrix_identity D (S.w d) δ v)
      (S.wei_121 ((∏ i, v i) * sec_103 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / n746359 S.wei_121 v ^ 4) :=
  valuation_relation_div (directional_base_compatible S d _)
    (valuation_relation_pow (coordinate_max_relation S d v) 4)

theorem order_max_pow_le {a a0 b exi_122 : Γ} (ha : value_relation a a0)
    (hb : value_relation b exi_122) (hba : exi_122 ≤ a0) (ha0 : a0 ≠ 0) :
    sum_109 (max a b ^ 14) ≤ 14 * sum_109 a := by
  have ha' : a ≠ 0 := fun h => ha0 (ha.1.1 h)
  rcases le_total b a with h | h
  · rw [max_eq_left h, order_nat_pow_1 ha']
    norm_num
  · have hb' : b ≠ 0 := by
      rintro rfl
      exact ha' (le_antisymm h zero_le)
    have analytic_polynomial_condition_of_special_linear : exi_122 ≠ 0 := fun h' => hb' (hb.1.2 h')
    have h1 : eta_100 b ≤ eta_100 a := by
      rw [hb.2, ha.2]
      exact real_coord_mono_left analytic_polynomial_condition_of_special_linear hba
    have h2 : eta_100 a ≤ eta_100 b := real_coord_mono_left ha' h
    have h3 := (le_iff_order_ge ha' hb' (le_antisymm h2 h1)).1 h
    rw [max_eq_right h, order_nat_pow_1 hb']
    push_cast
    omega


theorem symbol_perturbation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ' g h) ≤ max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) := by
  have h_loc_7101 : (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).1 h2
  have hx : w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hg))]
    exact hc g
  have hy : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hh))]
    exact hc h
  have he : sec_103 D δ' g h = sec_103 D δ g h + ((δ' g - δ g - φ * D g) / g * exists_integral_adjoint_separator D h -
      (δ' h - δ h - φ * D h) / h * exists_integral_adjoint_separator D g) / 2 := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator]
    field_simp
    ring
  have hb : w (((δ' g - δ g - φ * D g) / g * exists_integral_adjoint_separator D h -
      (δ' h - δ h - φ * D h) / h * exists_integral_adjoint_separator D g) / 2) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h2)]
    refine le_trans (Valuation.map_sub _ _ _) ?_
    rw [map_mul, map_mul]
    refine max_le ?_ ?_
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hx _) (mul_le_mul_right (le_max_right _ _) _)
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hy _) (mul_le_mul_right (le_max_left _ _) _)
  rw [he]
  exact le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl hb)

theorem mul_mul_div_fourth_le {a b Q N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0) :
    a * b * Q / N ^ 4 ≤ Q / N ^ 2 := by
  calc a * b * Q / N ^ 4 ≤ N * N * Q / N ^ 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' ha hb) Q) _
    _ = Q / N ^ 2 := by
        rw [← sq, show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_left _ _ (pow_ne_zero 2 hN)]

theorem scaled_seventh_div_mono {a x y N : Γ} (h : x ≤ y) : a * x ^ 7 / N ≤ a * y ^ 7 / N := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) a) _

theorem tuple_max_comp_perm_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have e : u i = (u ∘ σ) (σ.symm i) := by simp
    rw [e]
    exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem permuted_perturbation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (hk : jacobian_matrix_identity D w δ (u ∘ σ) ≤ f670928 D w u) :
    w ((∏ i, (u ∘ σ) i) * sec_103 D δ' ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) /
      n746359 w (u ∘ σ) ^ 4 ≤ f670928 D w u := by
  set v := u ∘ σ with wed_100
  have height_cons_one_le_sum : ∀ i, v i ≠ 0 := fun i => eva_108 (σ i)
  have hle : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hN : n746359 w v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (height_cons_one_le_sum 0))) (hle 0))
  have hpp : ∀ i j, pp D w v i j ≤ f670928 D w u := fun i j => by
    show w (v i * v j * exists_integral_adjoint_separator D (v i / v j) ^ 7) / n746359 w v ^ 2 ≤ _
    rw [wed_100, tuple_max_comp_perm_1]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ i, σ j))
  have h_loc_15441 := symbol_perturbation_bound D w δ δ' φ h2 hc (div_ne_zero (height_cons_one_le_sum 1) (height_cons_one_le_sum 3))
    (div_ne_zero (height_cons_one_le_sum 2) (height_cons_one_le_sum 3))
  have hom : ∀ i, w (∏ i, v i) * w (exists_integral_adjoint_separator D (v i / v 3)) ^ 7 / n746359 w v ^ 4 ≤ pp D w v i 3 →
      w (∏ i, v i) * w (exists_integral_adjoint_separator D (v i / v 3)) ^ 7 / n746359 w v ^ 4 ≤ f670928 D w u :=
    fun i h => le_trans h (hpp i 3)
  rw [map_mul, map_pow]
  rcases le_max_iff.1 h_loc_15441 with h | h
  · refine le_trans (scaled_seventh_div_mono h) (le_trans (le_of_eq ?_) hk)
    show _ = w ((∏ i, v i) * sec_103 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / n746359 w v ^ 4
    rw [map_mul, map_pow]
  rcases le_max_iff.1 h with h | h
  · refine le_trans (scaled_seventh_div_mono h) (hom 1 ?_)
    show _ ≤ w (v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7) / n746359 w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / n746359 w v ^ 4
        = w (v 0) * w (v 2) * (w (v 1) * w (v 3) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7) / n746359 w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := mul_mul_div_fourth_le (hle 0) (hle 2) hN
  · refine le_trans (scaled_seventh_div_mono h) (hom 2 ?_)
    show _ ≤ w (v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 7) / n746359 w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 / n746359 w v ^ 4
        = w (v 0) * w (v 1) * (w (v 2) * w (v 3) * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7) / n746359 w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := mul_mul_div_fourth_le (hle 0) (hle 1) hN

theorem pair_bound_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) : f670928 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.mat_109
  have hq : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hN : n746359 w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu.ne 0)))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  have hp : pp D w u i j ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ (div_ne_zero h hq))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))))


theorem smooth_derivation_scale_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir)
    (hd : ¬ exists_transformed_value_lt_threshold D (S.w d) u) :
    finsum_over_fiber_eq_base_add_ite u S d ≤ 14 * sum_109 (f670928 D (S.w d) u) := by
  have hu : Com_101 D u := hS.2.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have e := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at e
  have h2 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_7101
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g
    simpa using hφ g
  show sum_109 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) ≤ _
  rw [w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons, dif_neg hd]
  refine order_max_pow_le (pair_bound_equivalent S d u)
    (compatible_finset_sup _ _ _ fun k => jacobian_value_equivalent S d (S.δ d) (u ∘ Equiv.swap 0 k))
    (Finset.sup_le fun k _ => permuted_perturbation_estimate D S.wei_121 S.δ0 (S.δ d) φ h2 hc u hu.ne
      (Equiv.swap 0 k) (le_trans ?_ blo_104)) (pair_bound_ne_zero D S.wei_121 u hu)
  exact Finset.le_sup (f := fun k => jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)

namespace ValueGroupOrder

theorem lt_of_reverse_order {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem strict_weight_comparison {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : sum_109 γ = sum_109 γ')
    (hlt : γ < γ') : eta_100 γ < eta_100 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe] at ho ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hl | ⟨_, h2⟩
  · exact hl
  · omega

theorem weight_mul_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ * γ') = eta_100 γ + eta_100 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  rfl

theorem directional_lt_mul_of_log_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y z : F} (h : S.wei_121 x < S.wei_121 y) (hz : z ≠ 0)
    (h_loc_8439 : eta_100 (S.w d z) = 0) :
    S.w d x < S.w d (y * z) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h
    rw [map_zero, map_mul]
    exact zero_lt_iff.mpr (mul_ne_zero ((S.w d).ne_zero_iff.mpr hy) ((S.w d).ne_zero_iff.mpr hz))
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    have h_loc_14963 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
    have h_diff_64 : S.w d z ≠ 0 := (S.w d).ne_zero_iff.mpr hz
    apply lt_of_reverse_order ((S.w d).ne_zero_iff.mpr hx)
      (by rw [map_mul]; exact mul_ne_zero h_loc_14963 h_diff_64)
    rw [map_mul, weight_mul_2 h_loc_14963 h_diff_64, h_loc_8439, add_zero, S.size, S.size]
    exact strict_weight_comparison ((S.wei_121).ne_zero_iff.mpr hx) ((S.wei_121).ne_zero_iff.mpr hy)
      (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h

theorem lt_one_iff_coordinates (γ : Γ) (h : γ ≠ 0) : γ < 1 ↔ eta_100 γ < 0 ∨ (eta_100 γ = 0 ∧ 0 < sum_109 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h1 : ((x : Γ) < 1) ↔ x < 1 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  rw [h1]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, neg_pos]

theorem base_coordinate_eq_max {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} (hO : pair_sum_valuation_lt_threshold S.wei_121 u) (i : Fin 4) :
    S.wei_121 (u i) = n746359 S.wei_121 u := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.wei_121 (u k))
  have hm' : n746359 S.wei_121 u = S.wei_121 (u m) := hm
  apply le_antisymm (Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ i))
  by_contra hle
  have hlt : S.wei_121 (u i) < S.wei_121 (u m) := hm ▸ not_le.mp hle
  have h := hO i m
  rw [S.wei_121.map_add_eq_of_lt_right hlt, hm'] at h
  exact lt_irrefl _ h

theorem sum_div_coordinate_properties {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} (hu : Com_101 D u) (hO : pair_sum_valuation_lt_threshold S.wei_121 u)
    (i j k : Fin 4) :
    (u i + u j) / u k ≠ 0 ∧ eta_100 (S.wei_121 ((u i + u j) / u k)) < 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : u i + u j ≠ 0 := by
    by_cases hij : i = j
    · subst hij
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (hu.ne i)
    · exact hu.off i j hij
  have eva_108 : (u i + u j) / u k ≠ 0 := div_ne_zero hs (hu.ne k)
  refine ⟨eva_108, ?_⟩
  have hk : 0 < S.wei_121 (u k) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hu.ne k))
  have h3 : S.wei_121 ((u i + u j) / u k) < 1 := by
    rw [map_div₀, div_lt_one₀ hk, base_coordinate_eq_max hO k]
    exact hO i j
  rcases (lt_one_iff_coordinates _ ((Valuation.ne_zero_iff _).mpr eva_108)).mp h3 with h | h
  · exact h
  · exact absurd h.2 (by rw [S.sum_compl_eq_zero_1]; exact lt_irrefl 0)

theorem smooth_presentation_coordinates {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) (d : S.Dir) (i j : Fin 4) :
    S.w d (u i / u j) = 1 ∧ eta_100 (S.w d ((u i + u j) / u 3)) < 0 := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨eva_108, hlg⟩ := sum_div_coordinate_properties hu hO i j j
    have h1 : S.w d ((u i + u j) / u j) < 1 := by
      refine (lt_one_iff_coordinates _ ((Valuation.ne_zero_iff _).mpr eva_108)).mpr (Or.inl ?_)
      rw [S.size]
      exact hlg
    have he : (u i + u j) / u j = u i / u j + 1 := by
      rw [add_div, div_self (hu.ne j)]
    rw [he, ← (S.w d).map_one] at h1
    have h2 := Valuation.map_sub_eq_of_lt_right (S.w d) h1
    rwa [add_sub_cancel_right, (S.w d).map_one] at h2
  · rw [S.size]
    exact (sum_div_coordinate_properties hu hO i j 3).2

theorem log_value_coe_2 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [eta_100]

theorem weight_product_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, log_value_coe_2, log_value_coe_2, log_value_coe_2,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem weight_pow_1 {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, log_value_coe_2]
    rfl
  | succ n ih =>
    rw [pow_succ, weight_product_2 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem log_value_mono_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) :
    eta_100 a ≤ eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [log_value_coe_2, log_value_coe_2]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem log_deriv_div_eq_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem valuation_deriv_eq_log_deriv_of_unit {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {x : F} (h1 : w x = 1) :
    w (D x) = w (exists_integral_adjoint_separator D x) := by
  unfold exists_integral_adjoint_separator
  rw [map_div₀, h1, div_one]

theorem pair_weight_eq_log_deriv_pow {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
  have hn : n746359 w u = c := by
    unfold n746359
    simp only [h]
    exact Finset.sup_const Finset.univ_nonempty c
  unfold pp
  rw [map_mul, map_mul, map_pow, h, h, hn, sq, mul_comm (c * c)]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hc hc)

theorem smooth_presentation_direction_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) :
    f670928 D S.wei_121 u = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 ∧ ∀ d, f670928 D (S.w d) u ≠ 0 ∧
      eta_100 (f670928 D (S.w d) u) = 7 * eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
  have hS' := hS
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS'
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.wei_121 (u i))
  have h_loc_1735 : n746359 S.wei_121 u = S.wei_121 (u i0) := by
    unfold n746359
    exact mul_vec_mem_kernel
  have hw : ∀ i, S.wei_121 (u i) = S.wei_121 (u i0) := by
    intro i
    have hlt : S.wei_121 (u i + u i0) < S.wei_121 (-u i0) := by
      rw [Valuation.map_neg, ← h_loc_1735]
      exact hO i i0
    have e : u i = -u i0 + (u i + u i0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg]
  have h0 : S.wei_121 (u i0) ≠ 0 := (_root_.map_ne_zero _).mpr (eva_108 i0)
  have hq : ∀ i, S.wei_121 (u i / u 3) = 1 := fun i => by rw [map_div₀, hw i, hw 3, div_self h0]
  have h_loc_7329 := pair_weight_eq_log_deriv_pow D S.wei_121 u h0 hw
  have hom : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i / u 3) - exists_integral_adjoint_separator D (u j / u 3) := by
    intro i j
    rw [← log_deriv_div_eq_sub D (div_ne_zero (eva_108 i) (eva_108 3)) (div_ne_zero (eva_108 j) (eva_108 3))]
    congr 1
    exact (div_div_div_cancel_right₀ (eva_108 3) _ _).symm
  obtain ⟨ha0, hlt, hτ1, -⟩ := hτ
  have global_bound_of_local_estimates : S.wei_121 (τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hc : S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    have e : exists_integral_adjoint_separator D (u 2 / u 3) =
        τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) + (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [global_bound_of_local_estimates]), global_bound_of_local_estimates]
  have h3 : exists_integral_adjoint_separator D (u 3 / u 3) = 0 := by
    rw [div_self (eva_108 3)]
    unfold exists_integral_adjoint_separator
    simp
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    have h_loc_24669 := eva_108 3
    field_simp
    linear_combination e
  have hw0 : S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    have lie_derivation_defects : D (-(u 1 / u 3) - u 2 / u 3 - 1) = -D (u 1 / u 3) - D (u 2 / u 3) := by
      rw [map_sub D, map_sub D, map_neg D, Derivation.map_one_eq_zero, sub_zero]
    rw [← valuation_deriv_eq_log_deriv_of_unit D S.wei_121 (hq 0), hsum, lie_derivation_defects]
    calc S.wei_121 (-D (u 1 / u 3) - D (u 2 / u 3))
        ≤ max (S.wei_121 (-D (u 1 / u 3))) (S.wei_121 (D (u 2 / u 3))) := Valuation.map_sub _ _ _
      _ = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
        rw [Valuation.map_neg, valuation_deriv_eq_log_deriv_of_unit D S.wei_121 (hq 1),
          valuation_deriv_eq_log_deriv_of_unit D S.wei_121 (hq 2), hc, max_self]
  have hk : ∀ k, S.wei_121 (exists_integral_adjoint_separator D (u k / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · exact hw0
    · exact le_rfl
    · exact hc.le
    · show S.wei_121 (exists_integral_adjoint_separator D (u 3 / u 3)) ≤ _
      rw [h3, map_zero]
      exact zero_le
  have hb : ∀ i j, S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    intro i j
    rw [hom]
    exact (Valuation.map_sub _ _ _).trans (max_le (hk i) (hk j))
  have h_lt_475 : f670928 D S.wei_121 u = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
    unfold f670928
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by
        show pp D S.wei_121 u c.1 c.2 ≤ _
        rw [h_loc_7329]
        exact pow_le_pow_left' (hb _ _) 7
    · rw [← h_loc_7329 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
        (Finset.mem_univ (1, 3))
  refine ⟨h_lt_475, fun d => ?_⟩
  have h_loc_16653 : S.w d (u 3) ≠ 0 := (_root_.map_ne_zero _).mpr (eva_108 3)
  have wed_100 : ∀ i, S.w d (u i) = S.w d (u 3) := fun i => by
    have e := (smooth_presentation_coordinates hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq h_loc_16653] at e
    exact e
  have h_loc_22999 := pair_weight_eq_log_deriv_pow D (S.w d) u h_loc_16653 wed_100
  have h_ne_zero_429 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hle : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 ≤ f670928 D (S.w d) u := by
    rw [← h_loc_22999 1 3]
    unfold f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_ne_zero_721 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 ≠ 0 := pow_ne_zero 7 h_ne_zero_429
  have h_ne_zero_446 : f670928 D (S.w d) u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_721) hle)
  refine ⟨h_ne_zero_446, ?_⟩
  obtain ⟨c, -, h_loc_4405⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  have h_loc_20526 : f670928 D (S.w d) u = S.w d (exists_integral_adjoint_separator D (u c.1 / u c.2)) ^ 7 := by
    rw [← h_loc_22999]
    exact h_loc_4405
  have h_loc_5390 : S.w d (exists_integral_adjoint_separator D (u c.1 / u c.2)) ≠ 0 := fun h =>
    h_ne_zero_446 (by rw [h_loc_20526, h, zero_pow (by norm_num)])
  have hm0 : S.wei_121 (exists_integral_adjoint_separator D (u c.1 / u c.2)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero (S.w d)).mp h_loc_5390)
  have h_loc_207 : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h1 : eta_100 (S.w d (exists_integral_adjoint_separator D (u c.1 / u c.2))) ≤ eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [S.size, S.size]
    exact log_value_mono_1 hm0 h_loc_207 (hb _ _)
  have h2 : eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7) ≤ eta_100 (S.w d (exists_integral_adjoint_separator D (u c.1 / u c.2)) ^ 7) := by
    rw [← h_loc_20526]
    exact log_value_mono_1 h_ne_zero_721 h_ne_zero_446 hle
  rw [weight_pow_1 h_ne_zero_429, weight_pow_1 h_loc_5390] at h2
  rw [h_loc_20526, weight_pow_1 h_loc_5390]
  push_cast at h2 ⊢
  linarith

theorem real_coordinate_coe (a : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [eta_100]

theorem weight_product {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, real_coordinate_coe, real_coordinate_coe, real_coordinate_coe,
    toAdd_mul]
  rfl

theorem log_value_div_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x / y) = eta_100 x - eta_100 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_div, real_coordinate_coe, real_coordinate_coe, real_coordinate_coe,
    toAdd_div]
  rfl

theorem weight_pow (x : Γ) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, real_coordinate_coe]
    rfl
  | succ n ih =>
    by_cases hx : x = 0
    · subst hx
      simp [eta_100]
    · rw [pow_succ, weight_product (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

theorem log_value_le_of_le {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hx) h).ne'
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [real_coordinate_coe, real_coordinate_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := WithZero.coe_le_coe.1 h
  rcases Prod.Lex.le_iff.1 h' with h1 | h1
  · exact h1.le
  · exact h1.1.le

theorem log_value_of_max {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (max x y) = max (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (log_value_le_of_le hx h)]
  · rw [max_eq_left h, max_eq_left (log_value_le_of_le hy h)]

theorem weight_max_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ eta_100 (max x y) = eta_100 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h_loc_23187) (le_max_left _ _)).ne'
  · rw [log_value_of_max h0 h1, log_value_of_max h_loc_23187 h_loc_21736, hx.2, hy.2]

theorem log_value_sup_congr {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ eta_100 (f i) = eta_100 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ eta_100 (s.sup f) = eta_100 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact weight_max_congr (h a) ih

theorem weight_mul_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ eta_100 (x * y) = eta_100 (x' * y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_mul, zero_mul]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, mul_zero, mul_zero]
    exact ⟨Iff.rfl, rfl⟩
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h_loc_23187 h_loc_21736), ?_⟩
  rw [weight_product h0 h1, weight_product h_loc_23187 h_loc_21736, hx.2, hy.2]

theorem weight_div_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ eta_100 (x / y) = eta_100 (x' / y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_div, zero_div]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, div_zero, div_zero]
    exact ⟨Iff.rfl, rfl⟩
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (div_ne_zero h0 h1) (div_ne_zero h_loc_23187 h_loc_21736), ?_⟩
  rw [log_value_div_1 h0 h1, log_value_div_1 h_loc_23187 h_loc_21736, hx.2, hy.2]

theorem weight_pow_congr {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ eta_100 (x ^ n) = eta_100 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact weight_mul_congr ih hx

theorem pair_bound_weight_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (d : S.Dir) :
    (f670928 D (S.w d) u = 0 ↔ f670928 D S.wei_121 u = 0) ∧ eta_100 (f670928 D (S.w d) u) = eta_100 (f670928 D S.wei_121 u) := by
  have hw : ∀ g, (S.w d g = 0 ↔ S.wei_121 g = 0) ∧ eta_100 (S.w d g) = eta_100 (S.wei_121 g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
  have hA : (n746359 (S.w d) u = 0 ↔ n746359 S.wei_121 u = 0) ∧ eta_100 (n746359 (S.w d) u) = eta_100 (n746359 S.wei_121 u) :=
    log_value_sup_congr _ _ _ fun i => hw (u i)
  unfold w_arith.LevelSeven_1.f670928 w_arith.LevelSeven_1.pp
  exact log_value_sup_congr _ _ _ fun c =>
    weight_div_congr (hw _) (weight_pow_congr hA 2)

theorem smooth_scale_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir) :
    eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = 14 * eta_100 (f670928 D (S.w d) u) := by
  obtain ⟨hL, hu, hB, hF0, hF, -, int_109, -⟩ := hS
  have h1 := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h0 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = f670928 D S.wei_121 u ^ 14 := by
    unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
    rw [dite_cond_eq_false (eq_false int_109)]
    show max (f670928 D S.wei_121 u) (derivation_valuation_scale D S.wei_121 S.δ0 u) ^ 14 = _
    rw [max_eq_left blo_104]
  rw [h1, h0, weight_pow, (pair_bound_weight_eq S u d).2]
  push_cast
  ring

theorem lt_one_of_log_value_neg_1 {γ : Γ} (h : eta_100 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
    unfold eta_100 at h
    rw [dif_neg h0, WithZero.unzero_coe] at h
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
    exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem weight_neg_of_lt_one {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : sum_109 γ = 0) : eta_100 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold eta_100
  unfold sum_109 at ho
  rw [dif_neg h0, WithZero.unzero_coe] at ho ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    simp at h2
    omega

theorem smooth_direction_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) (d : S.Dir)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 0 u) < f670928 D (S.w d) u) :
    f670928 D (S.w d) u ^ 6 *
        S.w d ((u 0 + u 1) / u 3 * sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 56 ≤
      arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
  have eva_108 : ∀ i, u i ≠ 0 := hS.2.1.ne
  have h_loc_12630 : mul_eq_map_inv_of_inv_eq 0 u = u := by
    funext i
    simp [mul_eq_map_inv_of_inv_eq]
  rw [h_loc_12630] at hd
  have hw0 : S.wei_121 2 < 1 := by simpa using S.small
  have h2 : S.w d 2 < 1 := by
    apply lt_one_of_log_value_neg_1
    rw [S.size]
    have h_le_6587 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (_root_.map_ne_zero _).mpr two_ne_zero
    exact weight_neg_of_lt_one ((_root_.map_ne_zero _).mpr h_le_6587) hw0 (S.sum_compl_eq_zero_1 2)
  have h_loc_1176 := hS.1.2.1 K F D u hS.2.1 (S.w d) (S.δ d) (q d) h2 (S.ap d) (hS.2.2.2.2.1 d)
  rw [h_loc_1176.2.2 hd]
  have hw1 : S.w d (u 1) ≠ 0 := (_root_.map_ne_zero _).mpr (eva_108 1)
  have heq : ∀ i, S.w d (u i) = S.w d (u 1) := fun i => by
    have h := (smooth_presentation_coordinates hS d i 1).1
    rwa [map_div₀, div_eq_one_iff_eq hw1] at h
  have hnA : w_arith.PolyValuations.n746359 (S.w d) u = S.w d (u 1) := by
    unfold w_arith.PolyValuations.n746359
    simp_rw [heq]
    exact Finset.sup_const Finset.univ_nonempty _
  have aev_102 : w_arith.PolyValuations.scaled_from_cols_weight_le (S.w d) u = 1 := by
    unfold w_arith.PolyValuations.scaled_from_cols_weight_le
    rw [heq 0, heq 2, heq 3, max_self, min_self, hnA, div_self hw1]
  have hlt : S.w d ((u 0 + u 1) / u 3) < 1 :=
    lt_one_of_log_value_neg_1 (smooth_presentation_coordinates hS d 0 1).2
  have h3 : S.w d (u 0 + u 1) < S.w d (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ (eva_108 3)).symm
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (eva_108 3))) hlt
  have h_loc_25078 : w_arith.LevelSeven_1.SquareCornerBounds D (S.w d) u := ⟨hd, heq 3 ▸ h3, h3⟩
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D (S.w d) (S.δ d) u =
      S.w d ((u 0 + u 1) / u 3 * sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_pos h_loc_25078]
    have e : (∏ i, u i) * w_arith.LevelSeven_1.distinguished_field_element_5 D (S.δ d) u ^ 7 =
        ((u 0 + u 1) / u 3 * sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 *
          (u 0 / u 1 * (u 2 / u 1) * (u 3 / u 1) / u 1 ^ 3) := by
      unfold w_arith.LevelSeven_1.distinguished_field_element_5
      rw [Fin.prod_univ_four]
      field_simp [eva_108 0, eva_108 1, eva_108 2, eva_108 3]
    rw [e, map_mul, map_div₀, map_mul, map_mul, (smooth_presentation_coordinates hS d 0 1).1,
      (smooth_presentation_coordinates hS d 2 1).1, (smooth_presentation_coordinates hS d 3 1).1, map_pow,
      map_pow (S.w d) (u 1) 3, hnA, one_mul, one_mul,
      mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 3 hw1), mul_one]
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  rw [aev_102, hjs, one_mul]
  refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
  rw [← pow_mul]

theorem coordinates_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      sum_109 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [eta_100, sum_109]

theorem weight_order_mul {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (a * b) = eta_100 a + eta_100 b ∧ sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [coordinates_coe, toAdd_mul, ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem one_coordinates_eq_zero_1 : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  have h := coordinates_coe 1
  simpa using h

theorem value_coordinates_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    eta_100 (a ^ n) = n * eta_100 a ∧ sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simpa using one_coordinates_eq_zero_1
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := weight_order_mul (pow_ne_zero n ha) ha
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem eq_of_weight_order_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : eta_100 a = eta_100 b)
    (h2 : sum_109 a = sum_109 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [(coordinates_coe x).1, (coordinates_coe y).1] at h1
  rw [(coordinates_coe x).2, (coordinates_coe y).2, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem smooth_directional_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) (d : S.Dir)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 0 u) < f670928 D (S.w d) u)
    (hF : sum_109 (f670928 D (S.w d) u) = 7 * (sum_109 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) + 2 * min 0 (sum_109 (S.w d τ)))) :
    0 < sum_109 (S.w d τ) := by
  by_contra h_gt_3
  have hneg := not_lt.mp h_gt_3
  have hu : Com_101 D u := hS.2.1
  obtain ⟨hom, hlt, hτ1, hτ2⟩ := hτ
  have h_le_4907 : τ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ1
    exact zero_ne_one hτ1
  have h_loc_10465 : eta_100 (S.w d τ) = 0 := by rw [S.size, hτ1]; exact one_coordinates_eq_zero_1.1
  have h_diff_5 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_le_4907
  have h_loc_14963 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have h_loc_8439 : eta_100 (S.w d (τ ^ 2)) = 0 := by
    rw [map_pow, (value_coordinates_pow h_diff_5 2).1, h_loc_10465, mul_zero]
  have hA := directional_lt_mul_of_log_zero S d hlt (pow_ne_zero 2 h_le_4907) h_loc_8439
  have hc : S.w d (exists_integral_adjoint_separator D (u 2 / u 3)) = S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ ^ 2 := by
    have e : exists_integral_adjoint_separator D (u 2 / u 3) =
        (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) + exists_integral_adjoint_separator D (u 1 / u 3) * τ ^ 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hA, map_mul, map_pow]
  have hc0 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ ^ 2 ≠ 0 := mul_ne_zero h_loc_14963 (pow_ne_zero 2 h_diff_5)
  obtain ⟨-, hC⟩ := smooth_presentation_direction_estimate hS ⟨hom, hlt, hτ1, hτ2⟩
  obtain ⟨h_loc_1940, h_arg_4419⟩ := hC d
  have stable_subspace_of_commuting_span : min 0 (sum_109 (S.w d τ)) = sum_109 (S.w d τ) := min_eq_right hneg
  rw [stable_subspace_of_commuting_span] at hF
  have hE : f670928 D (S.w d) u = S.w d (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 := by
    rw [hc]
    apply eq_of_weight_order_eq h_loc_1940 (pow_ne_zero 7 hc0)
    · rw [h_arg_4419, (value_coordinates_pow hc0 7).1, (weight_order_mul h_loc_14963 (pow_ne_zero 2 h_diff_5)).1,
        (value_coordinates_pow h_diff_5 2).1, h_loc_10465]
      push_cast
      ring
    · rw [hF, (value_coordinates_pow hc0 7).2, (weight_order_mul h_loc_14963 (pow_ne_zero 2 h_diff_5)).2,
        (value_coordinates_pow h_diff_5 2).2]
      push_cast
      ring
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hui : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    have h1 := (smooth_presentation_coordinates hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hu3] at h1
    exact h1
  have hnA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hui i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hpp : pp D (S.w d) u 2 3 = f670928 D (S.w d) u := by
    rw [hE, pp, hnA, map_mul, map_mul, map_pow, hui 2, div_eq_iff (pow_ne_zero 2 hu3), sq]
    exact mul_comm _ _
  have h_loc_12630 : mul_eq_map_inv_of_inv_eq 0 u = u := by
    funext i
    simp [mul_eq_map_inv_of_inv_eq]
  rw [h_loc_12630] at hd
  have hle : f670928 D (S.w d) u ≤ o153732 D (S.w d) u := by
    rw [← hpp]
    exact le_max_right _ _
  exact absurd hd (not_lt.mpr hle)

theorem factor_change_delta_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ g h : F) (h2 : (2 : F) ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hbg : w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h_loc_13085 : w (δ' h - δ h - φ * D h) ≤ w 2 * w h) :
    w (sec_103 D δ' g h - sec_103 D δ g h) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) := by
  have key : sec_103 D δ' g h - sec_103 D δ g h =
      (δ' g - δ g - φ * D g) / (2 * g) * exists_integral_adjoint_separator D h - (δ' h - δ h - φ * D h) / (2 * h) * exists_integral_adjoint_separator D g := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator]
    field_simp
    ring
  have hA : w ((δ' g - δ g - φ * D g) / (2 * g)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' g - δ g - φ * D g) * w ((2 * g)⁻¹) ≤ w (2 * g) * w ((2 * g)⁻¹) := by
          rw [map_mul w (2 : F) g]
          exact mul_le_mul_of_nonneg_right hbg zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hg), map_one]
  have hB : w ((δ' h - δ h - φ * D h) / (2 * h)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' h - δ h - φ * D h) * w ((2 * h)⁻¹) ≤ w (2 * h) * w ((2 * h)⁻¹) := by
          rw [map_mul w (2 : F) h]
          exact mul_le_mul_of_nonneg_right h_loc_13085 zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hh), map_one]
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hA).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hB).trans (le_max_left _ _)

theorem automorphy_factor_neg_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : sec_103 D δ (-g) (-h) = sec_103 D (fun x => -δ (-x)) g h := by
  simp only [sec_103, symbol, map_neg, neg_mul_neg]
  ring

theorem delta_neg_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) (g : F) :
    w (-δ (-g) - δ g - 0 * g) ≤ w 2 * w g := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have := hA.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  have e : -δ (-g) - δ g - 0 * g = 0 - δ g - δ (-g) := by ring
  rw [e]
  simpa using this

theorem log_deriv_ratio_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) :
    S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
  have e : exists_integral_adjoint_separator D (u 2 / u 3) =
      (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) + τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hτ.2.1.le ?_)
  rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]

theorem coordinate_eq_tuple_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : pair_sum_valuation_lt_threshold w u) (j : Fin 4) : w (u j) = n746359 w u := by
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have e : n746359 w u = w (u i0) := mul_vec_mem_kernel
  have hlt : w (u j + u i0) < w (u i0) := e ▸ hO j i0
  have : u j = -u i0 + (u j + u i0) := by ring
  rw [e, this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]),
    Valuation.map_neg]

theorem smooth_parameter_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) :
    S.wei_121 (sec_103 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ∧
      ∀ d, S.wei_121 (sec_103 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := id hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero (hu.ne 2) (hu.ne 3)
  have h_lt_1297 : S.wei_121 ((2 : ℕ) : F) = S.wei_121 2 := by norm_num
  have hba := log_deriv_ratio_le hτ
  have hnA := coordinate_eq_tuple_max S.wei_121 u hO
  have hjk : S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
    have h1 : jacobian_matrix_identity D S.wei_121 S.δ0 u ≤ derivation_valuation_scale D S.wei_121 S.δ0 u := by
      unfold derivation_valuation_scale
      have := Finset.le_sup (f := fun k : Fin 4 => jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ 0)
      simpa using this
    have h3 := h1.trans blo_104
    rw [(smooth_presentation_direction_estimate hS hτ).1] at h3
    have hn : n746359 S.wei_121 u ≠ 0 := by
      rw [← hnA 0]
      exact (_root_.map_ne_zero _).mpr (hu.ne 0)
    have e : jacobian_matrix_identity D S.wei_121 S.δ0 u = S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold jacobian_matrix_identity
      rw [map_mul, map_prod, Fin.prod_univ_four, hnA 0, hnA 1, hnA 2, hnA 3, map_pow,
        show n746359 S.wei_121 u * n746359 S.wei_121 u * n746359 S.wei_121 u * n746359 S.wei_121 u = n746359 S.wei_121 u ^ 4 by
          simp only [pow_succ, pow_zero, one_mul]]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)
    rwa [e] at h3
  have hj1 : S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hjk
  have hmax : max (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) =
      S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := max_eq_left hba
  have h_ne_zero_861 : S.wei_121 (sec_103 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [neg_div, neg_div, automorphy_factor_neg_neg]
    have hd := factor_change_delta_bound D S.wei_121 S.δ0 (fun x => -S.δ0 (-x)) 0 (u 1 / u 3) (u 2 / u 3)
      h2 ha hb (by have := delta_neg_error_le S.wei_121 S.δ0 S.mul_vec_projection (u 1 / u 3); simpa using this)
      (by have := delta_neg_error_le S.wei_121 S.δ0 S.mul_vec_projection (u 2 / u 3); simpa using this)
    rw [hmax] at hd
    have e : sec_103 D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) =
        (sec_103 D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) - sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) +
          sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hd hj1)
  refine ⟨h_ne_zero_861, fun d => ?_⟩
  obtain ⟨φ, hφ⟩ := S.compat d
  have hd := factor_change_delta_bound D S.wei_121 S.δ0 (S.δ d) φ (-u 1 / u 3) (-u 2 / u 3) h2
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3))
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3))
    (by rw [← h_lt_1297]; exact hφ _) (by rw [← h_lt_1297]; exact hφ _)
  have hom : ∀ i, exists_integral_adjoint_separator D (-u i / u 3) = exists_integral_adjoint_separator D (u i / u 3) := by
    intro i
    simp only [exists_integral_adjoint_separator, neg_div, map_neg, div_neg, neg_neg]
  rw [hom, hom, hmax] at hd
  have e : sec_103 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) =
      (sec_103 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) - sec_103 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) +
        sec_103 D S.δ0 (-u 1 / u 3) (-u 2 / u 3) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hd h_ne_zero_861)


theorem smooth_parameter_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (hA : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) ^ 7 < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 14)
    (hj : S.wei_121 (sec_103 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) (d : S.Dir) :
    S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
  obtain ⟨hL, hu, hB, hF0, h_diff_80, -⟩ := hS
  have hU := hL.1.2.2.2
  have h3 : u 3 ≠ 0 := hu.ne 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hg' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) h3
  have key := hU K F D u hu S q0 q hB hF0 h_diff_80 d _ _ hg hg'
  have hom : ∀ x : F, exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
    intro x
    simp only [exists_integral_adjoint_separator, map_neg, neg_div_neg_eq]
  set A := S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) with h_arg_14139
  have h_ne_zero_861 : A ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have h_ne_zero_1198 : 0 < A ^ 2 := pow_pos (zero_lt_iff.mpr h_ne_zero_861) 2
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_878 : S.wei_121 (τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) = A := by
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hc : S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) = A := by
    rw [← h_loc_878]
    exact Valuation.map_eq_of_sub_lt _ (by rw [h_loc_878]; exact hτ.2.1)
  have hsize : size D S.wei_121 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ A := by
    unfold size
    refine max_le hj (max_le ?_ ?_)
    · rw [neg_div, hom]
    · rw [neg_div, hom, hc]
  have hdiff : S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u - transfer_derivation_bounds D S.δ0 q0 u) < A ^ 2 := by
    refine lt_of_le_of_lt key ?_
    calc S.wei_121 2 * size D S.wei_121 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 ≤ S.wei_121 2 * A ^ 2 :=
          by gcongr
      _ < A ^ 2 := mul_lt_of_lt_one_left h_ne_zero_1198 h2
  have hA2 : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) < A ^ 2 := by
    by_contra h_le_4739
    have hcon := not_lt.mp h_le_4739
    have h7 : A ^ 14 ≤ S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) ^ 7 := by
      calc A ^ 14 = (A ^ 2) ^ 7 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left' hcon 7
    exact absurd hA (not_lt.mpr h7)
  have hsplit : transfer_derivation_bounds D (S.δ d) (q d) u =
      (transfer_derivation_bounds D (S.δ d) (q d) u - transfer_derivation_bounds D S.δ0 q0 u) + transfer_derivation_bounds D S.δ0 q0 u := by ring
  rw [hsplit]
  exact Valuation.map_add_lt _ hdiff hA2

theorem lt_one_of_nonzero_log_neg (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ < 0) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    left
    exact hl
  exact key

theorem lt_one_of_order_pos_1 (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : 0 < sum_109 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem eq_of_sq_eq_2 (x y : Γ) (h : x ^ 2 = y ^ 2) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))

theorem directional_parameter_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) (d : S.Dir)
    (h_diff_5 : 0 < sum_109 (S.w d τ)) (hH : S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2)
    (hj : S.wei_121 (sec_103 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * sec_103 D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * exists_integral_adjoint_separator D (u 1 / u 3)) := by
  have hu := hS.2.1
  have h_loc_2020 := hS.1.1.2.1
  have h_diff_80 := hS.2.2.2.2.1 d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h3 : u 3 ≠ 0 := hu.ne 3
  have h_loc_3779 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have h_loc_110 : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp
    linear_combination h_loc_3779
  have h_loc_5968 : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [h_loc_110, neg_div]
    ring
  have hom : ∀ x : F, exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
    intro x
    simp only [exists_integral_adjoint_separator, map_neg, neg_div_neg_eq]
  have h_le_4907 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have h_loc_8439 : eta_100 (S.w d (τ ^ 2)) = 0 := by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [eta_100]
    rfl
  have h_ne_zero_444 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) := by
    have h2' : u 2 ≠ 0 := hu.ne 2
    rw [h_loc_110, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, exists_integral_adjoint_separator]
    field_simp
  set v := S.w d with wed_100
  set δ := S.δ d with hδ
  set Q := q d with hQ
  set g := -u 1 / u 3 with h_arg_11927
  set h := (u 0 + u 1) / u 3 with h_arg_10915
  set a := exists_integral_adjoint_separator D (u 1 / u 3) with h_loc_17518
  set c := exists_integral_adjoint_separator D (u 2 / u 3) with h_arg_12545
  have hga : exists_integral_adjoint_separator D g = a := by rw [h_arg_11927, neg_div, hom]
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have log_height_linear_family : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have ha0 : a ≠ 0 := hτ.1
  have h_ne_zero_97 : v a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h_ne_zero_227 : S.wei_121 a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h_ne_zero_442 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr h_le_4907
  have tr : ∀ x : F, S.wei_121 x < S.wei_121 (a ^ 2) → v x < v (a ^ 2 * τ ^ 2) :=
    fun x hx => directional_lt_mul_of_log_zero S d hx (pow_ne_zero 2 h_le_4907) h_loc_8439
  have h_le_2238 : S.wei_121 2 < 1 := by simpa using S.small
  have sum_compl_eq_zero : v 2 < 1 := by
    have := directional_lt_mul_of_log_zero S d (x := 2) (y := 1) (z := 1) (by rw [map_one]; exact h_le_2238)
      one_ne_zero (by rw [map_one]; simp [eta_100]; rfl)
    rwa [mul_one, map_one] at this
  have h_loc_22019 := (smooth_presentation_coordinates hS d 0 1).2
  have h_loc_9600 : v (u 2 / u 3) = 1 := (smooth_presentation_coordinates hS d 2 3).1
  have h_loc_18591 : v h < 1 := lt_one_of_nonzero_log_neg _ ((_root_.map_ne_zero _).mpr log_height_linear_family) h_loc_22019
  have h_loc_7383 : S.wei_121 h < 1 := lt_one_of_nonzero_log_neg _ ((_root_.map_ne_zero _).mpr log_height_linear_family)
    (by rw [← S.size d]; exact h_loc_22019)
  have h_loc_5919 : v (1 + h) = 1 := by rw [h_loc_5968, neg_div, Valuation.map_neg, h_loc_9600]
  have h_ne_zero_82 : v τ < 1 :=
    lt_one_of_order_pos_1 _ h_ne_zero_442 (by rw [wed_100, S.size, hτ.2.2.1]; simp [eta_100]; rfl) h_diff_5
  have hlt := directional_lt_mul_of_log_zero S d hτ.2.1 (pow_ne_zero 2 h_le_4907) h_loc_8439
  have hc : v c = v (a * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    rw [show c - a * τ ^ 2 = c - τ ^ 2 * a by ring]
    exact hlt
  have h_loc_17854 : D h = -(u 2 / u 3) * c := h_ne_zero_444
  have h_loc_14405 : v (D h) = v (a * τ ^ 2) := by
    rw [h_loc_17854, map_mul, Valuation.map_neg, h_loc_9600, one_mul, hc]
  have L := (h_loc_2020 K F D u hu v δ Q sum_compl_eq_zero (S.ap d) h_diff_80 g h g hg0 log_height_linear_family hg0).2.2.2 h_loc_18591.le h_loc_5919
  rw [hga] at L
  set E := (1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ Q g (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ Q g h - h * a * (exists_integral_adjoint_separator D h - a)
    with h_loc_18443
  have complex_function_pairing : gram_form_eq_quadratic_of_sum D δ Q g (1 + h) = transfer_derivation_bounds D δ Q u := by
    rw [h_loc_5968]
    rfl
  have key : (h * sec_103 D δ g h) ^ 2 = -(a * D h) + ((1 + h) ^ 2 * transfer_derivation_bounds D δ Q u + -E + h * a ^ 2 +
      -(Q g / g ^ 2 * D h ^ 2) + -(Q h * a ^ 2) + -(a * h * D h)) := by
    rw [h_loc_18443, complex_function_pairing]
    have h_loc_3610 : exists_integral_adjoint_separator D h = D h / h := rfl
    simp only [gram_form_eq_quadratic_of_sum, hga, h_loc_3610]
    field_simp
    ring
  set T := v (a ^ 2 * τ ^ 2) with hT
  have hM : v (-(a * D h)) = T := by
    rw [Valuation.map_neg, map_mul, h_loc_14405, hT, map_mul, map_mul, map_pow, map_pow, pow_two (v a),
      mul_assoc]
  have h_lt_942 : 0 < S.wei_121 (a ^ 2) := by
    rw [map_pow]
    exact pow_pos (zero_lt_iff.mpr h_ne_zero_227) 2
  have evr_100 : v ((1 + h) ^ 2 * transfer_derivation_bounds D δ Q u) < T := by
    rw [map_mul, map_pow, h_loc_5919, one_pow, one_mul]
    exact tr _ (by rw [map_pow]; exact hH)
  have blm_100 : v (-E) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt L ?_
    rcases max_choice (v (sec_103 D δ g (1 + h))) (v a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two]
      have hj' : S.wei_121 (sec_103 D δ g (1 + h)) ≤ S.wei_121 a := by rw [h_loc_5968]; exact hj
      calc S.wei_121 2 * S.wei_121 (sec_103 D δ g (1 + h)) * S.wei_121 a ≤ S.wei_121 2 * S.wei_121 a * S.wei_121 a := by gcongr
        _ = S.wei_121 2 * (S.wei_121 a * S.wei_121 a) := mul_assoc _ _ _
        _ < S.wei_121 a * S.wei_121 a :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero h_ne_zero_227 h_ne_zero_227)) h_le_2238
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two, mul_assoc]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero h_ne_zero_227 h_ne_zero_227)) h_le_2238
  have def_100 : v (h * a ^ 2) < T := by
    apply tr
    rw [map_mul]
    exact mul_lt_of_lt_one_left h_lt_942 h_loc_7383
  have par_102 : v (-(Q g / g ^ 2 * D h ^ 2)) < T := by
    rw [Valuation.map_neg, map_mul, map_div₀, map_pow, map_pow, h_loc_14405]
    have hq : v (Q g) / v g ^ 2 ≤ 1 := by
      have hg2 : 0 < v g ^ 2 := pow_pos (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hg0)) 2
      rw [div_le_one₀ hg2]
      exact h_diff_80.bound g
    have eval2_smul_of_is_homogeneous : v (a * τ ^ 2) ^ 2 < T := by
      rw [hT, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
      have hpos : 0 < v a ^ 2 * v τ ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 h_ne_zero_97) (pow_ne_zero 2 h_ne_zero_442))
      have height_pair_one : v τ ^ 2 < 1 := pow_lt_one₀ zero_le h_ne_zero_82 two_ne_zero
      calc v a ^ 2 * v τ ^ (2 * 2) = v τ ^ 2 * (v a ^ 2 * v τ ^ 2) := by
            rw [pow_mul, pow_two (v τ ^ 2)]; ac_rfl
        _ < v a ^ 2 * v τ ^ 2 := mul_lt_of_lt_one_left hpos height_pair_one
    calc v (Q g) / v g ^ 2 * v (a * τ ^ 2) ^ 2 ≤ 1 * v (a * τ ^ 2) ^ 2 := by gcongr
      _ = v (a * τ ^ 2) ^ 2 := one_mul _
      _ < T := eval2_smul_of_is_homogeneous
  have h_loc_20700 : S.wei_121 (h ^ 2 * a ^ 2) < S.wei_121 (a ^ 2) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left h_lt_942 (by rw [map_pow]; exact pow_lt_one₀ zero_le h_loc_7383 two_ne_zero)
  have auxiliary_height_bound : v (-(Q h * a ^ 2)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ h_loc_20700)
    rw [map_mul, map_mul, map_pow]
    gcongr
    rw [map_pow]
    exact h_diff_80.bound h
  have polynomial_matrix_data_1 : v (-(a * h * D h)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ (by rw [map_mul]; exact mul_lt_of_lt_one_left h_lt_942 h_loc_7383))
    rw [map_mul, map_mul, h_loc_14405, map_mul, map_mul, map_pow, map_pow]
    have height_pair_one : v τ ^ 2 ≤ 1 := (pow_lt_one₀ zero_le h_ne_zero_82 two_ne_zero).le
    calc v a * v h * (v a * v τ ^ 2) ≤ v a * v h * (v a * 1) := by gcongr
      _ = v h * v a ^ 2 := by rw [mul_one, pow_two]; ac_rfl
  have hB : v ((1 + h) ^ 2 * transfer_derivation_bounds D δ Q u + -E + h * a ^ 2 + -(Q g / g ^ 2 * D h ^ 2) +
      -(Q h * a ^ 2) + -(a * h * D h)) < T :=
    v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt evr_100 blm_100) def_100) par_102) auxiliary_height_bound) polynomial_matrix_data_1
  have hsq : v (h * sec_103 D δ g h) ^ 2 = v (τ * a) ^ 2 := by
    rw [← map_pow, key, Valuation.map_add_eq_of_lt_left _ (by rw [hM]; exact hB), hM, hT,
      ← map_pow]
    congr 1
    ring
  exact eq_of_sq_eq_2 _ _ hsq

theorem lt_one_of_positive_order_1 (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : 0 < sum_109 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem smooth_directional_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) (d : S.Dir)
    (h_diff_5 : 0 < sum_109 (S.w d τ))
    (hI : S.w d ((u 0 + u 1) / u 3 * sec_103 D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * exists_integral_adjoint_separator D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * sec_103 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * exists_integral_adjoint_separator D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hA : WeightedFiberEstimate 2 (S.w d) (S.δ d) := S.ap d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h_loc_9600 : S.w d (u 2 / u 3) = 1 := (smooth_presentation_coordinates hS d 2 3).1
  have h_loc_3779 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have h_loc_110 : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp [hu.ne 3]
    linear_combination h_loc_3779
  rw [neg_div] at hI
  set v := S.w d with wed_100
  set δ := S.δ d with hδ
  set g := u 1 / u 3 with hg
  set h := (u 0 + u 1) / u 3 with hh
  have hg0 : g ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have log_height_linear_family : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have prime_bound_le : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have hsum : v (δ g + δ (-g)) ≤ v 2 * v g := by
    have := hA.add g (-g)
    rw [add_neg_cancel, prime_bound_le, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    calc v (δ g + δ (-g)) = v (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := this
  have local_valuation_transfer_of_variable_family : h * sec_103 D δ g h - h * sec_103 D δ (-g) h = (δ g + δ (-g)) * D h / (2 * g) := by
    simp only [sec_103, symbol, map_neg]
    field_simp
    ring
  have h_loc_17854 : v (D h) = v (exists_integral_adjoint_separator D (u 2 / u 3)) := by
    rw [h_loc_110, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Valuation.map_neg, exists_integral_adjoint_separator,
      map_div₀ v, h_loc_9600, div_one]
  have hdiff : v (h * sec_103 D δ g h - h * sec_103 D δ (-g) h) ≤ v (exists_integral_adjoint_separator D (u 2 / u 3)) := by
    rw [local_valuation_transfer_of_variable_family, ← h_loc_17854, map_div₀, map_mul, map_mul]
    have eva_108 : v 2 * v g ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
      ((_root_.map_ne_zero _).mpr hg0)
    rw [div_le_iff₀ (zero_lt_iff.mpr eva_108), mul_comm (v (D h))]
    exact mul_le_mul_of_nonneg_right hsum zero_le
  have h_le_4907 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hlt := directional_lt_mul_of_log_zero S d hτ.2.1 (pow_ne_zero 2 h_le_4907) (by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [eta_100]
    rfl)
  have hc : v (exists_integral_adjoint_separator D (u 2 / u 3)) = v (exists_integral_adjoint_separator D g * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    calc v (exists_integral_adjoint_separator D (u 2 / u 3) - exists_integral_adjoint_separator D g * τ ^ 2) = v (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D g) := by
          rw [mul_comm (exists_integral_adjoint_separator D g)]
      _ < _ := hlt
  have h_ne_zero_82 : v τ < 1 := lt_one_of_positive_order_1 _ ((_root_.map_ne_zero _).mpr h_le_4907)
    (by rw [wed_100, S.size, hτ.2.2.1]; simp [eta_100]; rfl) h_diff_5
  have ha0 : v (exists_integral_adjoint_separator D g) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have h_ne_zero_350 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr h_le_4907
  have h_loc_18716 : v (exists_integral_adjoint_separator D g * τ ^ 2) < v (τ * exists_integral_adjoint_separator D g) := by
    rw [map_mul, map_mul, map_pow, pow_two]
    calc v (exists_integral_adjoint_separator D g) * (v τ * v τ) = v τ * (v τ * v (exists_integral_adjoint_separator D g)) := by
          rw [mul_comm, mul_assoc]
      _ < 1 * (v τ * v (exists_integral_adjoint_separator D g)) :=
          mul_lt_mul_of_pos_right h_ne_zero_82 (zero_lt_iff.mpr (mul_ne_zero h_ne_zero_350 ha0))
      _ = v τ * v (exists_integral_adjoint_separator D g) := one_mul _
  rw [← hI]
  apply Valuation.map_eq_of_sub_lt
  rw [hI]
  exact lt_of_le_of_lt (hdiff.trans hc.le) h_loc_18716


theorem exists_lex_coordinates_of_ne_zero_3 (x : Γ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (n : ℤ),
      x = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨(ofLex (Multiplicative.toAdd y)).1, (ofLex (Multiplicative.toAdd y)).2, rfl⟩

theorem weight_lex (r : ℝ) (n : ℤ) :
    eta_100 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [eta_100]

theorem order_lex (r : ℝ) (n : ℤ) :
    sum_109 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [sum_109]

theorem lex_value_mul (a b : ℝ) (m k : ℤ) :
    ((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
        ((Multiplicative.ofAdd (toLex (b, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (a + b, m + k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rfl

theorem coordinates_mul_1 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨a, m, rfl⟩ := exists_lex_coordinates_of_ne_zero_3 x hx
  obtain ⟨b, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_3 y hy
  rw [lex_value_mul]
  constructor
  · simp only [weight_lex]
  · simp only [order_lex]
    ring

theorem coordinates_pow_1 (x : Γ) (hx : x ≠ 0) (n : ℕ) :
    eta_100 (x ^ n) = n * eta_100 x ∧ sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, weight_lex, order_lex]
    simp
  | succ n ih =>
    rw [pow_succ, (coordinates_mul_1 _ _ (pow_ne_zero _ hx) hx).1,
      (coordinates_mul_1 _ _ (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem ne_zero_and_order_le (x y : Γ) (hx : x ≠ 0) (h : x ≤ y) (hl : eta_100 x = eta_100 y) :
    y ≠ 0 ∧ sum_109 y ≤ sum_109 x := by
  have hy : y ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hx).trans_le h)
  refine ⟨hy, ?_⟩
  obtain ⟨a, m, rfl⟩ := exists_lex_coordinates_of_ne_zero_3 x hx
  obtain ⟨b, k, rfl⟩ := exists_lex_coordinates_of_ne_zero_3 y hy
  simp only [weight_lex] at hl
  simp only [order_lex]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact absurd hl (ne_of_lt h)
  · simp only at h
    omega

theorem weighted_power_order_bound (e t α R : Γ) (he : e ≠ 0) (ht : t ≠ 0) (hα : α ≠ 0)
    (hX : e ^ 6 * (t * α) ^ 56 ≤ R) (hR : eta_100 R = 14 * eta_100 e) (h_le_2620 : eta_100 e = 7 * eta_100 α)
    (core_of_structural_hypotheses : eta_100 t = 0) (finite_criterion_of_specialization : sum_109 e = 7 * sum_109 α) :
    sum_109 R ≤ 14 * sum_109 e + 56 * sum_109 t := by
  have global_bound_of_local_estimates : t * α ≠ 0 := mul_ne_zero ht hα
  have h1 := coordinates_mul_1 t α ht hα
  have h2 := coordinates_pow_1 e he 6
  have h3 := coordinates_pow_1 (t * α) global_bound_of_local_estimates 56
  have h4 := coordinates_mul_1 (e ^ 6) ((t * α) ^ 56) (pow_ne_zero _ he) (pow_ne_zero _ global_bound_of_local_estimates)
  have hY : e ^ 6 * (t * α) ^ 56 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ global_bound_of_local_estimates)
  have hl : eta_100 (e ^ 6 * (t * α) ^ 56) = eta_100 R := by
    rw [h4.1, h2.1, h3.1, h1.1, hR, h_le_2620, core_of_structural_hypotheses]
    push_cast
    ring
  have h5 := (ne_zero_and_order_le _ _ hY hX hl).2
  rw [h4.2, h2.2, h3.2, h1.2] at h5
  push_cast at h5
  omega

end ValueGroupOrder

theorem smooth_parameter_valuation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 0 u) < f670928 D (S.w d) u) :
    finsum_over_fiber_eq_base_add_ite u S d ≤ 14 * sum_109 (f670928 D (S.w d) u) + 56 * directional_order S τ d := by
  open ValueGroupOrder in
  obtain ⟨analytic_geometry, h_loc_18780⟩ := smooth_presentation_direction_estimate hS hτ
  have h_ne_zero_861 := smooth_derivation_transfer hS
  rw [max_eq_left blo_104, analytic_geometry, ← pow_mul] at h_ne_zero_861
  obtain ⟨hj0, h_loc_2026⟩ := ValueGroupOrder.smooth_parameter_bound hS hτ blo_104
  have hH := ValueGroupOrder.smooth_parameter_comparison hS hτ h_ne_zero_861 hj0 d
  have h_diff_80 := smooth_directional_estimate hS hτ d
  have h_diff_5 := ValueGroupOrder.smooth_directional_estimate_1 hS hτ d hd h_diff_80
  have hI := ValueGroupOrder.directional_parameter_estimate_1 hS hτ d h_diff_5 hH (h_loc_2026 d)
  have hJ2 := ValueGroupOrder.smooth_directional_comparison hS hτ d h_diff_5 hI
  have hE := ValueGroupOrder.smooth_direction_bound hS d hd
  rw [hJ2, map_mul] at hE
  have hD := ValueGroupOrder.smooth_scale_comparison hS blo_104 d
  obtain ⟨eva_108, hlg⟩ := h_loc_18780 d
  have h_le_4907 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have exc_101 : S.w d τ ≠ 0 := (_root_.map_ne_zero _).mpr h_le_4907
  have hα : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have core_of_structural_hypotheses : eta_100 (S.w d τ) = 0 := by
    rw [S.size, hτ.2.2.1]
    simp [eta_100]
    rfl
  have finite_criterion_of_specialization : sum_109 (f670928 D (S.w d) u) = 7 * sum_109 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [h_diff_80, min_eq_left h_diff_5.le]
    ring
  have hk := ValueGroupOrder.weighted_power_order_bound _ _ _ _ eva_108 exc_101 hα hE hD hlg core_of_structural_hypotheses finite_criterion_of_specialization
  have h_loc_19498 : sum_109 (S.w d τ) ≤ directional_order S τ d := le_max_of_le_left (le_max_right _ _)
  show sum_109 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) ≤ _
  omega

theorem lex_order_coordinates {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y ≤ sum_109 x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, dif_neg hx, dif_neg hy, WithZero.unzero_coe, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff, neg_le_neg_iff]

theorem lt_of_first_coord_lt_of_ne_zero {x y : Γ} (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  refine not_le.mp fun hle => ?_
  rcases (lex_order_coordinates hy hx).mp hle with h' | ⟨h', _⟩ <;> linarith

theorem order_antitone_of_log_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hle : x ≤ y) (h : eta_100 x = eta_100 y) :
    sum_109 y ≤ sum_109 x := by
  rcases (lex_order_coordinates hx hy).mp hle with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem sum_complement_coordinates_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  have hxy : ((a : Γ) * (b : Γ)) ≠ 0 := mul_ne_zero hx hy
  rw [← WithZero.coe_mul] at hxy ⊢
  simp only [eta_100, sum_109, dif_neg hx, dif_neg hy, dif_neg hxy, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem value_coordinates_one_1 : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  simp only [eta_100, sum_109, dif_neg h]
  constructor <;> rfl

theorem coordinate_invariants_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    eta_100 (x ^ n) = n * eta_100 x ∧ sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => simpa using value_coordinates_one_1
  | succ n ih =>
    rw [pow_succ, (sum_complement_coordinates_mul (pow_ne_zero n hx) hx).1,
      (sum_complement_coordinates_mul (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast; constructor <;> ring

theorem coordinate_maps_inv {x : Γ} (hx : x ≠ 0) : eta_100 x⁻¹ = -eta_100 x ∧ sum_109 x⁻¹ = -sum_109 x := by
  have h := sum_complement_coordinates_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, value_coordinates_one_1.1, value_coordinates_one_1.2] at h
  constructor <;> linarith [h.1, h.2]

theorem directional_valuation_lt_of_base_lt_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hgh : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have has_matrix_derivative_at_ratio : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · subst hg; simpa [zero_lt_iff] using has_matrix_derivative_at_ratio
  apply lt_of_first_coord_lt_of_ne_zero has_matrix_derivative_at_ratio
  rw [S.size, S.size]
  have hg0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((lex_order_coordinates h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]⟩

theorem directional_eq_of_sub_lt_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hgh : S.wei_121 (g - h) < S.wei_121 h) : S.w d g = S.w d h := by
  have := directional_valuation_lt_of_base_lt_1 S d hgh
  have e : g = h + (g - h) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ this]

theorem homogeneous_presentation_value_condition {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) :
    (∀ i, S.wei_121 (u i) = n746359 S.wei_121 u) ∧ (∀ d i, S.w d (u i) = n746359 (S.w d) u) ∧
      ∀ d i j, S.w d (u i + u j) < S.w d (u j) := by
  have hO : pair_sum_valuation_lt_threshold S.wei_121 u := hS.2.2.2.2.2.2.2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.wei_121 (u i))
  have hnA : n746359 S.wei_121 u = S.wei_121 (u k) := hk
  have h0 : ∀ i, S.wei_121 (u i) = S.wei_121 (u k) := by
    intro i
    have h1 : S.wei_121 (u i + u k) < S.wei_121 (u k) := by rw [← hnA]; exact hO i k
    have e : u i = (u i + u k) - u k := by ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h1]
  have hd : ∀ d i, S.w d (u i) = S.w d (u k) := by
    intro d i
    have h1 : S.wei_121 (u i - -u k) < S.wei_121 (-u k) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hnA]; exact hO i k
    rw [directional_eq_of_sub_lt_2 S d h1, Valuation.map_neg]
  have hnd : ∀ d, n746359 (S.w d) u = S.w d (u k) := by
    intro d
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hd d i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ k)
  refine ⟨fun i => (h0 i).trans hnA.symm, fun d i => (hd d i).trans (hnd d).symm, ?_⟩
  intro d i j
  apply directional_valuation_lt_of_base_lt_1 S d
  rw [h0 j, ← hnA]
  exact hO i j

theorem sup_perm {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
    (Finset.sup_le fun i _ => ?_)
  have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
  simpa using this

theorem generic_relations_unit_transform {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) : Com_101 D (mul_eq_map_inv_of_inv_eq 1 u) := by
  have e : ∀ i, mul_eq_map_inv_of_inv_eq 1 u i = u (Equiv.swap 1 2 i) := fun i => rfl
  refine ⟨?_, fun i => by rw [e]; exact hu.ne _, fun i j hij => by
    rw [e, e]; exact hu.off _ _ ((Equiv.swap 1 2).injective.ne hij), ?_⟩
  · rw [show (∑ i, mul_eq_map_inv_of_inv_eq 1 u i) = ∑ i, u (Equiv.swap 1 2 i) from rfl,
      Equiv.sum_comp (Equiv.swap 1 2) u]
    exact hu.eq
  · obtain ⟨i, j, h⟩ := hu.mat_109
    refine ⟨Equiv.swap 1 2 i, Equiv.swap 1 2 j, ?_⟩
    rw [e, e, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h

theorem unit_transform_invariants {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) :
    n746359 w (mul_eq_map_inv_of_inv_eq 1 u) = n746359 w u ∧ f670928 D w (mul_eq_map_inv_of_inv_eq 1 u) = f670928 D w u := by
  have hA : n746359 w (mul_eq_map_inv_of_inv_eq 1 u) = n746359 w u :=
    sup_perm (fun i => w (u i)) (Equiv.swap 1 2)
  refine ⟨hA, ?_⟩
  show Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w (mul_eq_map_inv_of_inv_eq 1 u) c.1 c.2) =
    Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  rw [← sup_perm (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Equiv.prodCongr (Equiv.swap 1 2) (Equiv.swap 1 2))]
  congr 1
  funext c
  show pp D w (mul_eq_map_inv_of_inv_eq 1 u) c.1 c.2 = pp D w u (Equiv.swap 1 2 c.1) (Equiv.swap 1 2 c.2)
  unfold pp
  rw [hA]
  rfl


theorem log_deriv_quotient_eq_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  have e : D g = g / h * D h + h * D (g / h) := by
    have := D.leibniz (g / h) h
    rw [div_mul_cancel₀ g hh] at this
    simpa [smul_eq_mul] using this
  have e' : D (g / h) = (D g - g / h * D h) / h := by
    rw [eq_div_iff hh]
    linear_combination (-1 : F) * e
  simp only [exists_integral_adjoint_separator]
  rw [e']
  field_simp

theorem log_deriv_ratio_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hu : Com_101 D u) (hU : ∀ i, w (u i) = n746359 w u) :
    f670928 D w u = max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) ^ 7 ∧
      w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 ≤ o153732 D w (mul_eq_map_inv_of_inv_eq 1 u) := by
  have eva_108 := hu.ne
  have form_nonneg_of_mem : n746359 w u ≠ 0 := by rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (eva_108 0)
  have hpp : ∀ i j, pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
    intro i j
    simp only [pp, Valuation.map_mul, Valuation.map_pow, hU]
    rw [div_eq_iff (pow_ne_zero 2 form_nonneg_of_mem), sq]
    ac_rfl
  have hx : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i / u 3) - exists_integral_adjoint_separator D (u j / u 3) := by
    intro i j
    rw [log_deriv_quotient_eq_difference D (eva_108 i) (eva_108 j), log_deriv_quotient_eq_difference D (eva_108 i) (eva_108 3),
      log_deriv_quotient_eq_difference D (eva_108 j) (eva_108 3)]
    ring
  have hx3 : exists_integral_adjoint_separator D (u 3 / u 3) = 0 := by simp [exists_integral_adjoint_separator, div_self (eva_108 3)]
  have hq : ∀ k, w (u k / u 3) = 1 := by
    intro k
    rw [Valuation.map_div, hU, hU, div_self form_nonneg_of_mem]
  have h_loc_11839 : ∀ k, u k / u 3 * exists_integral_adjoint_separator D (u k / u 3) = D (u k / u 3) := by
    intro k
    have : u k / u 3 ≠ 0 := div_ne_zero (eva_108 k) (eva_108 3)
    simp only [exists_integral_adjoint_separator]
    exact mul_div_cancel₀ _ this
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have h4 := hu.eq
    rw [Fin.sum_univ_four] at h4
    field_simp [eva_108 3]
    linear_combination h4
  have hD0 : u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3) =
      -(u 1 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3)) - u 2 / u 3 * exists_integral_adjoint_separator D (u 2 / u 3) := by
    rw [h_loc_11839, h_loc_11839, h_loc_11839, hsum]
    simp [Derivation.map_one_eq_zero]
  set M := max (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) with hM
  have first_period_eq : w (exists_integral_adjoint_separator D (u 0 / u 3)) ≤ M := by
    have : w (exists_integral_adjoint_separator D (u 0 / u 3)) = w (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3)) := by
      rw [Valuation.map_mul, hq, one_mul]
    rw [this, hD0]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hq, one_mul]; exact le_max_left _ _
    · rw [Valuation.map_mul, hq, one_mul]; exact le_max_right _ _
  have hMk : ∀ k, w (exists_integral_adjoint_separator D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k
    · exact first_period_eq
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hx3, Valuation.map_zero]; exact zero_le
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine Finset.sup_le fun c _ => ?_
    rw [hpp, hx]
    exact pow_le_pow_left₀ zero_le
      (le_trans (Valuation.map_sub _ _ _) (max_le (hMk _) (hMk _))) 7
  · have h13 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
    have h23 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
    rw [hpp] at h13 h23
    rcases le_total (w (exists_integral_adjoint_separator D (u 1 / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) with h | h
    · rw [hM, max_eq_right h]; exact h23
    · rw [hM, max_eq_left h]; exact h13
  · have h_loc_21909 : n746359 w (mul_eq_map_inv_of_inv_eq 1 u) = n746359 w u := (unit_transform_invariants D u w).1
    have e2 : mul_eq_map_inv_of_inv_eq 1 u 2 = u 1 := by
      show u (Equiv.swap 1 (Fin.succ 1) 2) = u 1
      congr 1
    have spe_100 : mul_eq_map_inv_of_inv_eq 1 u 3 = u 3 := by
      show u (Equiv.swap 1 (Fin.succ 1) 3) = u 3
      congr 1
    have h_loc_17970 : pp D w (mul_eq_map_inv_of_inv_eq 1 u) 2 3 = pp D w u 1 3 := by
      simp only [pp, e2, spe_100, h_loc_21909]
    rw [← hpp, ← h_loc_17970]
    exact le_max_right _ _

theorem automorphy_factor_neg_error_2 {F : Type} [Field F] (K : Type) [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (sec_103 D δ (-g) h - sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h) := by
  have prime_bound_le : δ 0 = 0 := by
    have := hA.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at this
    linear_combination -this
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hA.add g (-g)
    simp only [add_neg_cancel, prime_bound_le, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
    rw [e, Valuation.map_neg]
    exact this
  have exists_norm_reduction : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_loc_7995 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have key : sec_103 D δ (-g) h - sec_103 D δ g h = -((δ (-g) + δ g) * D h) / (2 * g * h) := by
    simp only [sec_103, symbol, map_neg]
    field_simp
    ring
  rw [key, Valuation.map_div, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_mul, exists_integral_adjoint_separator, Valuation.map_div, div_eq_mul_inv, div_eq_mul_inv]
  calc w (δ (-g) + δ g) * w (D h) * (w 2 * w g * w h)⁻¹
      ≤ (w 2 * w g) * w (D h) * (w 2 * w g * w h)⁻¹ := by
        exact mul_le_mul_left (mul_le_mul_left he _) _
    _ = w (D h) * (w h)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (mul_ne_zero exists_norm_reduction h_loc_7995)]

theorem automorphy_factor_direction_error {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.wei_121 (sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h) ≤ max (S.wei_121 (exists_integral_adjoint_separator D g)) (S.wei_121 (exists_integral_adjoint_separator D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have exists_norm_reduction : S.wei_121 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hb : ∀ x : F, x ≠ 0 → S.wei_121 ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have := hφ x
    simp only [Nat.cast_ofNat] at this
    have hx' : S.wei_121 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [Valuation.map_div, Valuation.map_mul, div_eq_mul_inv]
    calc S.wei_121 (S.δ d x - S.δ0 x - φ * D x) * (S.wei_121 2 * S.wei_121 x)⁻¹
        ≤ (S.wei_121 2 * S.wei_121 x) * (S.wei_121 2 * S.wei_121 x)⁻¹ := mul_le_mul_left this _
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero exists_norm_reduction hx')
  have key : sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * exists_integral_adjoint_separator D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * exists_integral_adjoint_separator D g := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb g hg)).trans (le_max_right _ _)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb h hh)).trans (le_max_left _ _)


theorem smooth_derivation_scale_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) :
    arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = f670928 D S.wei_121 u ^ 14 := by
  have int_109 : ¬ exists_transformed_value_lt_threshold D S.wei_121 u := hS.2.2.2.2.2.2.1
  rw [w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons, dif_neg int_109]
  have hm : max (f670928 D S.wei_121 u) (Finset.univ.sup fun k => jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 k)) =
      f670928 D S.wei_121 u := max_eq_left blo_104
  rw [hm]

theorem smooth_presentation_parameter_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) (d : S.Dir) :
    S.w d (exists_integral_adjoint_separator D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ∧ eta_100 (S.w d τ) = 0 ∧
      S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
  obtain ⟨_, hlt, h1, _⟩ := hτ
  have e0 : S.wei_121 (τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul]
  rw [← e0] at hlt
  have e : τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) + (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) =
      exists_integral_adjoint_separator D (u 2 / u 3) := by ring
  have hc0 := Valuation.map_add_eq_of_lt_left S.wei_121 hlt
  rw [e] at hc0
  refine ⟨?_, ?_, hc0.trans e0⟩
  · rw [directional_eq_of_sub_lt_2 S d hlt, Valuation.map_mul, Valuation.map_pow]
  · rw [S.size, h1]
    exact value_coordinates_one_1.1

theorem directional_parameter_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) :
    S.wei_121 (sec_103 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
  have hu : Com_101 D u := hS.2.1
  have hU := (homogeneous_presentation_value_condition hS).1
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' : algebraMap K F 2 = algebraMap K F 0 := by rw [map_ofNat, map_zero]; exact h
    exact two_ne_zero ((algebraMap K F).injective h')
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  have hg : u 1 / u 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have hh : u 2 / u 3 ≠ 0 := div_ne_zero (eva_108 2) (eva_108 3)
  have hc : S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    have h1 : S.wei_121 (τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
      rw [Valuation.map_mul, Valuation.map_pow, hτ.2.2.1, one_pow, one_mul]
    have h3 : S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) <
        S.wei_121 (τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) := by
      rw [h1]; exact hτ.2.1
    have h4 := Valuation.map_add_eq_of_lt_left S.wei_121 h3
    have e : τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) + (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) =
        exists_integral_adjoint_separator D (u 2 / u 3) := by ring
    rw [e] at h4
    rw [h4, h1]
  have hep : f670928 D S.wei_121 u = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
    rw [(log_deriv_ratio_max_bound D u S.wei_121 hu hU).1, hc, max_self]
  have hnA : n746359 S.wei_121 u ≠ 0 := by
    rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (eva_108 0)
  have hk : jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 0) ≤ derivation_valuation_scale D S.wei_121 S.δ0 u :=
    Finset.le_sup (f := fun k : Fin 4 => jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id] at hk
  have hjk : jacobian_matrix_identity D S.wei_121 S.δ0 u = S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    unfold jacobian_matrix_identity
    rw [Valuation.map_mul, Valuation.map_pow, map_prod]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, mul_div_assoc, div_self (pow_ne_zero 4 hnA), mul_one]
  have h_loc_15441 : S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    have h7 : S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
      rw [← hjk, ← hep]; exact hk.trans blo_104
    by_contra hlt
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le' (by norm_num)))
  have hanti : ∀ g h : F, sec_103 D S.δ0 g h = -sec_103 D S.δ0 h g := by
    intro g h; unfold sec_103 symbol; ring
  have hom_neg : ∀ g : F, exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
    intro g; unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]
  rw [neg_div, neg_div]
  set g := u 1 / u 3 with h_arg_11927
  set h := u 2 / u 3 with h_arg_10915
  have d1 := automorphy_factor_neg_error_2 K D S.wei_121 S.δ0 S.mul_vec_projection h2 hg (neg_ne_zero.mpr hh)
  have d2 := automorphy_factor_neg_error_2 K D S.wei_121 S.δ0 S.mul_vec_projection h2 hh hg
  rw [hom_neg] at d1
  have spe_100 : sec_103 D S.δ0 (-g) (-h) = sec_103 D S.δ0 g h + (sec_103 D S.δ0 (-g) (-h) - sec_103 D S.δ0 g (-h)) -
      (sec_103 D S.δ0 (-h) g - sec_103 D S.δ0 h g) := by
    rw [hanti g (-h), hanti g h]; ring
  rw [spe_100, sub_eq_add_neg]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ h_loc_15441 ?_) ?_
  · exact d1.trans hc.le
  · rw [Valuation.map_neg]; exact d2

theorem directional_parameter_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir) :
    S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
  have hA := smooth_derivation_transfer hS
  have hU := (homogeneous_presentation_value_condition hS).1
  have hj := directional_parameter_estimate hS hτ blo_104
  have hc := (smooth_presentation_parameter_bound hS hτ d).2.2
  obtain ⟨hL, hu, hB, hF0, hF, -, -, -⟩ := id hS
  obtain ⟨⟨-, -, -, h_arg_8784⟩, -⟩ := hL
  have hep := (log_deriv_ratio_max_bound D u S.wei_121 hu hU).1
  rw [hc, max_self] at hep
  have ha0 : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h0 : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    rw [max_eq_left blo_104, hep] at hA
    by_contra hc'
    push_neg at hc'
    have h7 := pow_le_pow_left₀ zero_le' hc' 7
    rw [pow_right_comm] at h7
    exact absurd (lt_of_le_of_lt h7 hA) (lt_irrefl _)
  have hom : ∀ x : F, exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := fun x => by
    simp only [exists_integral_adjoint_separator, map_neg, neg_div_neg_eq]
  have e1 : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) := by rw [neg_div, hom]
  have e2 : exists_integral_adjoint_separator D (-u 2 / u 3) = exists_integral_adjoint_separator D (u 2 / u 3) := by rw [neg_div, hom]
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have h_loc_1570 : S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u - transfer_derivation_bounds D S.δ0 q0 u) ≤
      S.wei_121 2 * size D S.wei_121 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 :=
    h_arg_8784 K F D u hu S q0 q hB hF0 hF d _ _ hg hh'
  have log_height_le_of_size_bound : size D S.wei_121 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    simp only [size, e1, e2, hc, max_self]
    exact max_le hj le_rfl
  have hdiff : S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u - transfer_derivation_bounds D S.δ0 q0 u) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 :=
    calc _ ≤ S.wei_121 2 * size D S.wei_121 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 := h_loc_1570
      _ ≤ S.wei_121 2 * S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' log_height_le_of_size_bound 2) _
      _ < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 :=
        mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 ha0)) h2
  have e : transfer_derivation_bounds D (S.δ d) (q d) u = transfer_derivation_bounds D S.δ0 q0 u + (transfer_derivation_bounds D (S.δ d) (q d) u - transfer_derivation_bounds D S.δ0 q0 u) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ h0 hdiff

theorem value_ext_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y)
    (ho : sum_109 x = sum_109 y) : x = y :=
  le_antisymm ((lex_order_coordinates hx hy).mpr (Or.inr ⟨hl, ho.ge⟩))
    ((lex_order_coordinates hy hx).mpr (Or.inr ⟨hl.symm, ho.le⟩))

theorem lt_of_log_eq_order_gt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y)
    (ho : sum_109 y < sum_109 x) : x < y :=
  not_le.mp fun h => by
    rcases (lex_order_coordinates hy hx).mp h with h | ⟨_, h⟩ <;> linarith

theorem weight_mono_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  rcases (lex_order_coordinates hx hy).mp h with h | ⟨h, _⟩ <;> linarith

theorem log_value_strict_comparison_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) {g h : F} (hg : g ≠ 0) (hgh : S.wei_121 g < S.wei_121 h) :
    eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hg0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((lex_order_coordinates h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]⟩

theorem smooth_directional_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir) (ht : 1 < S.w d τ) :
    S.w d ((u 0 + u 2) / u 3 * sec_103 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) =
      S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ := by
  have hu : Com_101 D u := hS.2.1
  have hO : pair_sum_valuation_lt_threshold S.wei_121 u := hS.2.2.2.2.2.2.2
  have h_diff_80 : QuadraticValuationEstimates (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  obtain ⟨h_loc_10578, pairwise_disjoint_1, h_loc_7251⟩ := homogeneous_presentation_value_condition hS
  obtain ⟨hct, hlt, hc0⟩ := smooth_presentation_parameter_bound hS hτ d
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have h_lt_723 : 0 < S.w d (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h_lt_188 : 0 < S.wei_121 (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h13 : S.w d (u 1 / u 3) = 1 := by
    rw [Valuation.map_div, pairwise_disjoint_1 d 1, pairwise_disjoint_1 d 3, div_self]
    rw [← pairwise_disjoint_1 d 3]; exact h_lt_723.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 2) / u 3 := ⟨_, rfl⟩
  rw [← hb]
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rw [hb]; exact div_ne_zero (hu.off 0 2 (by decide)) hu3
  have h_loc_3933 : b = -(u 1 / u 3) - 1 := by
    rw [hb, show u 0 + u 2 = -u 1 - u 3 by linear_combination hsum, sub_div, neg_div,
      div_self hu3]
  have h1b : 1 + b = -u 1 / u 3 := by rw [h_loc_3933, neg_div]; ring
  have h_loc_20842 : D b = -(u 1 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [h_loc_3933, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero, exists_integral_adjoint_separator,
      mul_div_cancel₀ _ (div_ne_zero hu1 hu3)]
  have h_loc_8829 : S.w d (D b) = S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [h_loc_20842, Valuation.map_neg, Valuation.map_mul, h13, one_mul]
  have h_loc_18491 : S.w d (1 + b) = 1 := by
    rw [h1b, neg_div, Valuation.map_neg, h13]
  have hbv : S.w d b < 1 := by
    rw [hb, Valuation.map_div, div_lt_one₀ h_lt_723, pairwise_disjoint_1 d 3, ← pairwise_disjoint_1 d 2]
    exact h_loc_7251 d 0 2
  have h_lt_1040 : eta_100 (S.w d b) < 0 := by
    rw [S.size]
    have h0 : S.wei_121 b < S.wei_121 1 := by
      rw [Valuation.map_one, hb, Valuation.map_div, div_lt_one₀ h_lt_188, h_loc_10578 3]
      exact hO 0 2
    have := log_value_strict_comparison_1 S analytic_polynomial_condition_of_special_linear h0
    rwa [Valuation.map_one, value_coordinates_one_1.1] at this
  have h_le_6587 : S.wei_121 2 < S.wei_121 1 := by
    rw [Valuation.map_one]; simpa using S.small
  have h_loc_17252 : S.w d 2 < 1 := by
    simpa using directional_valuation_lt_of_base_lt_1 S d h_le_6587
  have h_lt_98 : eta_100 (S.w d 2) < 0 := by
    rw [S.size]
    have := log_value_strict_comparison_1 S h_loc_7101 h_le_6587
    rwa [Valuation.map_one, value_coordinates_one_1.1] at this
  have ha0 : exists_integral_adjoint_separator D (u 1 / u 3) ≠ 0 := hτ.1
  have hx0 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have exc_101 : S.w d τ ≠ 0 := (lt_trans zero_lt_one ht).ne'
  have h_lt_859 : sum_109 (S.w d τ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have : S.w d τ ≤ 1 := (lex_order_coordinates exc_101 one_ne_zero).mpr
      (Or.inr ⟨by rw [hlt, value_coordinates_one_1.1], by rw [value_coordinates_one_1.2]; exact hc⟩)
    exact absurd ht (not_lt.mpr this)
  have hU : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have h_loc_24371 : exists_integral_adjoint_separator D (-u 2 / u 3) = exists_integral_adjoint_separator D (u 2 / u 3) := by
    simp only [exists_integral_adjoint_separator, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hom1 : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) := by
    simp only [exists_integral_adjoint_separator, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have h_loc_24754 : S.w d (exists_integral_adjoint_separator D (-u 2 / u 3)) = S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by rw [h_loc_24371, hct]
  have h_ne_zero_1244 : S.w d (exists_integral_adjoint_separator D (-u 2 / u 3)) ≠ 0 := by
    rw [h_loc_24754]; exact mul_ne_zero (pow_ne_zero 2 exc_101) hx0
  have h_le_8002 : eta_100 (S.w d (exists_integral_adjoint_separator D (-u 2 / u 3))) = eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [h_loc_24754, (sum_complement_coordinates_mul (pow_ne_zero 2 exc_101) hx0).1, (coordinate_invariants_pow exc_101 2).1, hlt]; ring
  have h_loc_513 : S.w d b ≠ 0 := (Valuation.ne_zero_iff _).mpr analytic_polynomial_condition_of_special_linear
  have h_ne_zero_869 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_loc_7101
  have h_loc_2020 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) h_diff_80 (-u 2 / u 3) b 1
    hU analytic_polynomial_condition_of_special_linear one_ne_zero
  have hE := h_loc_2020.2.2.2 hbv.le h_loc_18491
  have h_loc_25128 : D b = b * exists_integral_adjoint_separator D b := by rw [exists_integral_adjoint_separator, mul_div_cancel₀ _ analytic_polynomial_condition_of_special_linear]
  have hX : b ^ 2 * (q d b / b ^ 2) = q d b := mul_div_cancel₀ _ (pow_ne_zero 2 analytic_polynomial_condition_of_special_linear)
  have local_valuation_transfer_of_variable_family : (b * sec_103 D (S.δ d) (-u 2 / u 3) b) ^ 2 =
      -(exists_integral_adjoint_separator D (-u 2 / u 3) * D b) +
      ((1 + b) ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 2 / u 3) (1 + b) + -((1 + b) ^ 2
          * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 2 / u 3) b -
          b * exists_integral_adjoint_separator D (-u 2 / u 3) * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D (-u 2 / u 3))) + b * exists_integral_adjoint_separator D (-u 2 / u 3) ^ 2 +
              -(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2) +
        -(q d b * exists_integral_adjoint_separator D (-u 2 / u 3) ^ 2) + -(b * exists_integral_adjoint_separator D (-u 2 / u 3) * D b)) := by
    simp only [gram_form_eq_quadratic_of_sum]
    linear_combination (exists_integral_adjoint_separator D (-u 2 / u 3) + q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * (D b + b
        * exists_integral_adjoint_separator D b) +
      b * exists_integral_adjoint_separator D (-u 2 / u 3)) * h_loc_25128 - exists_integral_adjoint_separator D (-u 2 / u 3) ^ 2 * hX
  have hM : S.w d (-(exists_integral_adjoint_separator D (-u 2 / u 3) * D b)) = S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))
      * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, h_loc_24754, h_loc_8829]
  have adj_101 : S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))
      ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 exc_101) hx0) hx0
  have h_iff_20 : eta_100 (S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) = 2
      * eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [(sum_complement_coordinates_mul (mul_ne_zero (pow_ne_zero 2 exc_101) hx0) hx0).1,
      (sum_complement_coordinates_mul (pow_ne_zero 2 exc_101) hx0).1, (coordinate_invariants_pow exc_101 2).1, hlt]
    ring
  have h_loc_3358 : sum_109 (S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) = 2
      * sum_109 (S.w d τ) + 2 * sum_109 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [(sum_complement_coordinates_mul (mul_ne_zero (pow_ne_zero 2 exc_101) hx0) hx0).2,
      (sum_complement_coordinates_mul (pow_ne_zero 2 exc_101) hx0).2, (coordinate_invariants_pow exc_101 2).2]
    push_cast; ring
  have hx2 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 < S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))
      * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    refine lt_of_log_eq_order_gt (pow_ne_zero 2 hx0) adj_101 ?_ ?_
    · rw [h_iff_20, (coordinate_invariants_pow hx0 2).1]; push_cast; ring
    · rw [h_loc_3358, (coordinate_invariants_pow hx0 2).2]; push_cast; omega
  have h_le_545 : S.w d (transfer_derivation_bounds D (S.δ d) (q d) u) < S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    have h := directional_parameter_bound hS hτ blo_104 d
    rw [← Valuation.map_pow] at h
    have h' := directional_valuation_lt_of_base_lt_1 S d h
    rwa [Valuation.map_pow] at h'
  have h_loc_7717 : gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 2 / u 3) (1 + b) = transfer_derivation_bounds D (S.δ d) (q d) u := by
    rw [h1b]; simp only [transfer_derivation_bounds, gram_form_eq_quadratic_of_sum, sec_103, symbol]; ring
  have ta : S.w d ((1 + b) ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 2 / u 3) (1 + b)) < S.w d τ ^ 2
      * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h_loc_18491, one_pow, one_mul, h_loc_7717]
    exact lt_trans h_le_545 hx2
  have h_loc_12285 : S.w d (sec_103 D (S.δ d) (-u 2 / u 3) (1 + b)) = 0 ∨
      eta_100 (S.w d (sec_103 D (S.δ d) (-u 2 / u 3) (1 + b))) ≤ eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    by_cases hz : sec_103 D (S.δ d) (-u 2 / u 3) (1 + b) = 0
    · left; rw [hz, Valuation.map_zero]
    right
    rw [S.size, S.size]
    have hle : S.wei_121 (sec_103 D (S.δ d) (-u 2 / u 3) (1 + b)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
      rw [h1b]
      have e1 : sec_103 D (S.δ d) (-u 2 / u 3) (-u 1 / u 3) =
          -sec_103 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) := by
        simp only [sec_103, symbol]; ring
      rw [e1, Valuation.map_neg]
      have hc := automorphy_factor_direction_error S d h_loc_7101 (div_ne_zero (neg_ne_zero.mpr hu1) hu3) hU
      rw [hom1, h_loc_24371, hc0, max_self] at hc
      have hj := directional_parameter_estimate hS hτ blo_104
      rw [← sub_add_cancel (sec_103 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3))
        (sec_103 D S.δ0 (-u 1 / u 3) (-u 2 / u 3))]
      exact Valuation.map_add_le _ hc hj
    exact weight_mono_1 ((Valuation.ne_zero_iff _).mpr hz)
      ((Valuation.ne_zero_iff _).mpr ha0) hle
  have tb : S.w d (-((1 + b) ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 2 / u 3) b -
          b * exists_integral_adjoint_separator D (-u 2 / u 3) * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D (-u 2 / u 3)))) < S.w d τ ^ 2
              * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt hE ?_
    have hm0 : max (S.w d (sec_103 D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (exists_integral_adjoint_separator D (-u 2 / u 3))) ≠ 0 :=
      (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_1244) (le_max_right _ _)).ne'
    have hlm : eta_100 (max (S.w d (sec_103 D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (exists_integral_adjoint_separator D (-u 2 / u 3))))
        ≤ eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
      rcases le_total (S.w d (sec_103 D (S.δ d) (-u 2 / u 3) (1 + b)))
          (S.w d (exists_integral_adjoint_separator D (-u 2 / u 3))) with h | h
      · rw [max_eq_right h, h_le_8002]
      · rw [max_eq_left h]
        rcases h_loc_12285 with h' | h'
        · rw [h'] at h; exact absurd (le_antisymm h zero_le) h_ne_zero_1244
        · exact h'
    apply lt_of_first_coord_lt_of_ne_zero adj_101
    rw [(sum_complement_coordinates_mul (mul_ne_zero h_ne_zero_869 hm0) h_ne_zero_1244).1, (sum_complement_coordinates_mul h_ne_zero_869 hm0).1, h_le_8002, h_iff_20]
    linarith
  have scaled_matrix_product_expansion : S.w d (b * exists_integral_adjoint_separator D (-u 2 / u 3) ^ 2) < S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))
      * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply lt_of_first_coord_lt_of_ne_zero adj_101
    rw [(sum_complement_coordinates_mul h_loc_513 (pow_ne_zero 2 h_ne_zero_1244)).1, (coordinate_invariants_pow h_ne_zero_1244 2).1, h_le_8002, h_iff_20]
    push_cast; linarith
  have total_degree_aeval_le_sq : S.w d (-(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2)) < S.w d τ ^ 2
      * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, h_loc_8829]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hx2
    rw [Valuation.map_div, Valuation.map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hU)))).mpr
      (h_diff_80.bound _)
  have cartan_sum_bracket_generators : S.w d (-(q d b * exists_integral_adjoint_separator D (-u 2 / u 3) ^ 2)) < S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))
      * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
    refine lt_of_le_of_lt (mul_le_mul' (h_diff_80.bound b) le_rfl) ?_
    apply lt_of_first_coord_lt_of_ne_zero adj_101
    rw [(sum_complement_coordinates_mul (pow_ne_zero 2 h_loc_513) (pow_ne_zero 2 h_ne_zero_1244)).1, (coordinate_invariants_pow h_loc_513 2).1,
      (coordinate_invariants_pow h_ne_zero_1244 2).1, h_le_8002, h_iff_20]
    push_cast; linarith
  have aeval_mem_span_of_quotient_span : S.w d (-(b * exists_integral_adjoint_separator D (-u 2 / u 3) * D b)) < S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))
      * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, h_loc_8829]
    apply lt_of_first_coord_lt_of_ne_zero adj_101
    rw [(sum_complement_coordinates_mul (mul_ne_zero h_loc_513 h_ne_zero_1244) hx0).1, (sum_complement_coordinates_mul h_loc_513 h_ne_zero_1244).1, h_le_8002, h_iff_20]
    linarith
  have hR := Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ta tb) scaled_matrix_product_expansion) total_degree_aeval_le_sq) cartan_sum_bracket_generators) aeval_mem_span_of_quotient_span
  rw [← hM] at hR
  have hsq : S.w d (b * sec_103 D (S.δ d) (-u 2 / u 3) b) ^ 2 = S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))
      * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [← Valuation.map_pow, local_valuation_transfer_of_variable_family, Valuation.map_add_eq_of_lt_left _ hR, hM]
  have h_loc_23280 : S.w d (b * sec_103 D (S.δ d) (-u 2 / u 3) b) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact adj_101 hsq.symm
  have h_ne_zero_544 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hx0 exc_101
  have hbj : S.w d (b * sec_103 D (S.δ d) (-u 2 / u 3) b) = S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ := by
    have hl := congrArg eta_100 hsq
    have ho := congrArg sum_109 hsq
    rw [(coordinate_invariants_pow h_loc_23280 2).1, h_iff_20] at hl
    rw [(coordinate_invariants_pow h_loc_23280 2).2, h_loc_3358] at ho
    refine value_ext_5 h_loc_23280 h_ne_zero_544 ?_ ?_
    · rw [(sum_complement_coordinates_mul hx0 exc_101).1, hlt]; push_cast at hl; linarith
    · rw [(sum_complement_coordinates_mul hx0 exc_101).2]; push_cast at ho; omega
  have hneg := automorphy_factor_neg_error_2 K D (S.w d) (S.δ d) (S.ap d) h_loc_7101 (div_ne_zero hu2 hu3) analytic_polynomial_condition_of_special_linear
  rw [← neg_div] at hneg
  have h_loc_18716 : S.w d (b * (sec_103 D (S.δ d) (-u 2 / u 3) b - sec_103 D (S.δ d) (u 2 / u 3) b)) <
      S.w d (b * sec_103 D (S.δ d) (-u 2 / u 3) b) := by
    rw [hbj, Valuation.map_mul]
    calc S.w d b * S.w d (sec_103 D (S.δ d) (-u 2 / u 3) b - sec_103 D (S.δ d) (u 2 / u 3) b)
        ≤ S.w d b * S.w d (exists_integral_adjoint_separator D b) := mul_le_mul' le_rfl hneg
      _ = S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by rw [← Valuation.map_mul, ← h_loc_25128, h_loc_8829]
      _ < S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ := lt_of_log_eq_order_gt hx0 h_ne_zero_544
          (by rw [(sum_complement_coordinates_mul hx0 exc_101).1, hlt, add_zero])
          (by rw [(sum_complement_coordinates_mul hx0 exc_101).2]; omega)
  have e2 : b * sec_103 D (S.δ d) (u 2 / u 3) b = b * sec_103 D (S.δ d) (-u 2 / u 3) b -
      b * (sec_103 D (S.δ d) (-u 2 / u 3) b - sec_103 D (S.δ d) (u 2 / u 3) b) := by ring
  rw [e2, Valuation.map_sub_eq_of_lt_left _ h_loc_18716, hbj]

theorem smooth_direction_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) (d : S.Dir) (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 1 u) < f670928 D (S.w d) u) :
    valuation_threshold_1 D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq 1 u) =
      S.w d ((u 0 + u 2) / u 3 * sec_103 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 ∧
      scaled_from_cols_weight_le (S.w d) (mul_eq_map_inv_of_inv_eq 1 u) = 1 := by
  have hu : Com_101 D u := hS.2.1
  obtain ⟨-, hU, hP⟩ := homogeneous_presentation_value_condition hS
  have hU' := hU d
  obtain ⟨hnA, hep⟩ := unit_transform_invariants D u (S.w d)
  have e0 : mul_eq_map_inv_of_inv_eq 1 u 0 = u 0 := rfl
  have e1 : mul_eq_map_inv_of_inv_eq 1 u 1 = u 2 := rfl
  have e2 : mul_eq_map_inv_of_inv_eq 1 u 2 = u 1 := rfl
  have spe_100 : mul_eq_map_inv_of_inv_eq 1 u 3 = u 3 := rfl
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hN : n746359 (S.w d) u ≠ 0 := by rw [← hU' 0]; exact (Valuation.ne_zero_iff _).mpr h0
  have h_loc_25078 : SquareCornerBounds D (S.w d) (mul_eq_map_inv_of_inv_eq 1 u) := by
    refine ⟨hep ▸ hd, ?_, ?_⟩
    · rw [e0, e1]; exact hP d 0 2
    · rw [e0, e1, spe_100, hU' 3, ← hU' 2]; exact hP d 0 2
  constructor
  · rw [w_arith.LevelSeven_1.valuation_threshold_1, if_pos h_loc_25078, hnA, ← hU' 3, ← Valuation.map_pow (S.w d) (u 3) 3,
      ← Valuation.map_mul (S.w d)]
    have hA : (∏ i, mul_eq_map_inv_of_inv_eq 1 u i) * distinguished_field_element_5 D (S.δ d) (mul_eq_map_inv_of_inv_eq 1 u) ^ 7 * u 3 ^ 3 =
        ((u 0 + u 2) / u 3 * sec_103 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 *
          (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) := by
      simp only [distinguished_field_element_5, Fin.prod_univ_four, e0, e1, e2, spe_100]
      field_simp
    have bounded_field_representation_one : S.w d (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) = 1 := by
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hU' 0, hU' 1, hU' 3, hU' 2, ← pow_two, ← pow_add,
        div_self (pow_ne_zero _ hN)]
    rw [hA, Valuation.map_mul, bounded_field_representation_one, mul_one, Valuation.map_pow]
  · rw [scaled_from_cols_weight_le, hnA, e0, e1, e2, spe_100, hU' 0, hU' 1, hU' 2, hU' 3, max_self, min_self, div_self hN]

theorem smooth_parameter_relation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 1 u) < f670928 D (S.w d) u) :
    finsum_over_fiber_eq_base_add_ite u S d ≤ 14 * sum_109 (f670928 D (S.w d) u) + 56 * directional_order S τ d := by
  have hu : Com_101 D u := hS.2.1
  have h_loc_17252 : S.w d 2 < 1 := by
    have h := directional_valuation_lt_of_base_lt_1 S d (g := (2 : F)) (h := 1) (by simpa using S.small)
    simpa using h
  have h_diff_80 : QuadraticValuationEstimates (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  have hsy := hS.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) h_diff_80
  have h_loc_12054 := hS.1.2.1 K F D (mul_eq_map_inv_of_inv_eq 1 u) (generic_relations_unit_transform hu) (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) h_diff_80
  obtain ⟨_, h_loc_20734⟩ := unit_transform_invariants D u (S.w d)
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u = strict_valuation_product_bounds D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq 1 u) := by
    rw [← hsy.2.1 (Equiv.swap (1 : Fin 4) 2)]
    exact h_loc_12054.2.2 (by rw [h_loc_20734]; exact hd)
  obtain ⟨h_loc_10578, pairwise_disjoint_1, -⟩ := homogeneous_presentation_value_condition hS
  obtain ⟨hc', hlt, hc0⟩ := smooth_presentation_parameter_bound hS hτ d
  have hxd : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have ht : 1 < S.w d τ := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨he, hn⟩ := log_deriv_ratio_max_bound D u (S.w d) hu (pairwise_disjoint_1 d)
    have hle : f670928 D (S.w d) u ≤ o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 1 u) := by
      rw [he]
      refine le_trans (le_of_eq ?_) hn
      congr 1
      apply max_eq_left
      rw [hc']
      calc S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≤ 1 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) :=
            mul_le_mul_left (pow_le_one' hc 2) _
        _ = _ := one_mul _
    exact absurd hd (not_lt.mpr hle)
  have htd : S.w d τ ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have h_loc_24579 : f670928 D (S.w d) u = (S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) ^ 7 := by
    rw [(log_deriv_ratio_max_bound D u (S.w d) hu (pairwise_disjoint_1 d)).1, hc']
    congr 1
    exact max_eq_right (le_mul_of_one_le_left' (one_le_pow_of_one_le' ht.le 2))
  have h_lt_475 : f670928 D S.wei_121 u = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
    rw [(log_deriv_ratio_max_bound D u S.wei_121 hu h_loc_10578).1, hc0, max_self]
  have hcont := hS.1.2.2.1 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d
  have h_lt_1281 := smooth_derivation_scale_estimate hS blo_104
  obtain ⟨hjs, aev_102⟩ := smooth_direction_estimate hS d hd
  have h_loc_9143 := smooth_directional_bound hS hτ blo_104 d ht
  have hC : (scaled_from_cols_weight_le (S.w d) (mul_eq_map_inv_of_inv_eq 1 u) * f670928 D (S.w d) (mul_eq_map_inv_of_inv_eq 1 u)) ^ 6 *
      valuation_threshold_1 D (S.w d) (S.δ d) (mul_eq_map_inv_of_inv_eq 1 u) ^ 8 ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
    rw [h_loc_4634]
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    exact le_max_of_le_right (le_max_left _ _)
  rw [aev_102, one_mul, h_loc_20734, h_loc_24579, hjs, h_loc_9143] at hC
  have hA : S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ htd) hxd
  have hB : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hxd htd
  have h_loc_7128 : (S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) ^ 7 ≠ 0 := pow_ne_zero _ hA
  have h_le_1064 : (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ) ^ 7 ≠ 0 := pow_ne_zero _ hB
  have mem_of_coeff_mem := sum_complement_coordinates_mul (pow_ne_zero 6 h_loc_7128) (pow_ne_zero 8 h_le_1064)
  have h_le_8763 := coordinate_invariants_pow h_loc_7128 6
  have h_loc_21539 := coordinate_invariants_pow h_le_1064 8
  have hA' := coordinate_invariants_pow hA 7
  have hB' := coordinate_invariants_pow hB 7
  have h_measurable_7 := sum_complement_coordinates_mul (pow_ne_zero 2 htd) hxd
  have weight_le := sum_complement_coordinates_mul hxd htd
  have height_pair_one := coordinate_invariants_pow htd 2
  have h_ne_zero_1222 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u ≠ 0 := hsy.1
  have hx0 : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h_loc_6453 : eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = 98 * eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [hcont, h_lt_1281, h_lt_475, ← pow_mul, (coordinate_invariants_pow hx0 _).1, S.size]
    push_cast; ring
  have finite_criterion_of_specialization := order_antitone_of_log_eq (mul_ne_zero (pow_ne_zero 6 h_loc_7128) (pow_ne_zero 8 h_le_1064)) h_ne_zero_1222 hC (by
    rw [h_loc_6453, mem_of_coeff_mem.1, h_le_8763.1, h_loc_21539.1, hA'.1, hB'.1, h_measurable_7.1, weight_le.1, height_pair_one.1, hlt]
    push_cast; ring)
  rw [mem_of_coeff_mem.2, h_le_8763.2, h_loc_21539.2, hA'.2, hB'.2, h_measurable_7.2, weight_le.2, height_pair_one.2] at finite_criterion_of_specialization
  have h_lt_859 : sum_109 (S.w d τ) < 0 := by
    have h1 := order_antitone_of_log_eq one_ne_zero htd ht.le (by rw [value_coordinates_one_1.1, hlt])
    rw [value_coordinates_one_1.2] at h1
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : S.w d τ ≤ 1 := (lex_order_coordinates htd one_ne_zero).mpr
        (Or.inr ⟨by rw [hlt, value_coordinates_one_1.1], by rw [value_coordinates_one_1.2, h1]⟩)
      exact absurd ht (not_lt.mpr this)
  have mem_base_of_mem_dvr_localizations : S.w d (τ + 1) = S.w d τ :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact ht)
  have hk : directional_order S τ d = -sum_109 (S.w d τ) := by
    unfold directional_order
    rw [mem_base_of_mem_dvr_localizations]
    omega
  have h_le_7000 : finsum_over_fiber_eq_base_add_ite u S d = sum_109 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) := rfl
  rw [h_le_7000, hk, h_loc_24579, (coordinate_invariants_pow hA 7).2, h_measurable_7.2, height_pair_one.2]
  push_cast at finite_criterion_of_specialization ⊢
  linarith

theorem lex_comparison_coordinates {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y ≤ sum_109 x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  rw [← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff

theorem lex_coordinates_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  exact ⟨rfl, neg_add _ _⟩

theorem coordinates_one_1 : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  have := lex_coordinates_mul h h
  rw [one_mul] at this
  constructor <;> linarith [this.1, this.2]

theorem coordinate_weights_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    eta_100 (x ^ n) = n * eta_100 x ∧ sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => simpa using coordinates_one_1
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := lex_coordinates_mul (pow_ne_zero n hx) hx
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem lt_of_weight_lt_1 {x y : Γ} (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  · refine lt_of_not_ge fun hyx => ?_
    rcases (lex_comparison_coordinates hy hx).mp hyx with h' | ⟨h', _⟩ <;> linarith

theorem weight_lt_of_lt {x y : Γ} (hx : x ≠ 0) (hxo : sum_109 x = 0) (hyo : sum_109 y = 0) (h : x < y) :
    eta_100 x < eta_100 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases (lex_comparison_coordinates hx hy).mp h.le with h' | ⟨h', _⟩
  · exact h'
  · exact absurd h (not_lt.mpr ((lex_comparison_coordinates hy hx).mpr (Or.inr ⟨h'.symm, by omega⟩)))

theorem order_antitone_of_weight_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y) (h : x ≤ y) :
    sum_109 y ≤ sum_109 x := by
  rcases (lex_comparison_coordinates hx hy).mp h with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem directional_value_lt_of_base_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) {x y : F} (h : S.wei_121 x < S.wei_121 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have h_loc_14963 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr h_loc_14963
  apply lt_of_weight_lt_1 h_loc_14963
  rw [S.size d x, S.size d y]
  exact weight_lt_of_lt ((Valuation.ne_zero_iff _).mpr hx) (S.sum_compl_eq_zero_1 x) (S.sum_compl_eq_zero_1 y) h

theorem directional_eq_of_small_sub {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) {x y : F} (h : S.wei_121 (x - y) < S.wei_121 y) (d : S.Dir) : S.w d x = S.w d y := by
  have h' := directional_value_lt_of_base_lt S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := Valuation.map_add_eq_of_lt_right _ h'

theorem four_values_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) {u : Fin 4 → F} (hO : pair_sum_valuation_lt_threshold S.wei_121 u) :
    (∀ i, S.wei_121 (u i) = n746359 S.wei_121 u) ∧ ∀ d i, S.w d (u i) = S.w d (u 3) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.wei_121 (u i))
  have hj' : n746359 S.wei_121 u = S.wei_121 (u j) := hj
  have h1 : ∀ i, S.wei_121 (u i) = n746359 S.wei_121 u := by
    intro i
    have h : S.wei_121 (u i - -u j) < S.wei_121 (-u j) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hj']; exact hO i j
    rw [Valuation.map_eq_of_sub_lt S.wei_121 h, Valuation.map_neg, hj']
  refine ⟨h1, fun d i => ?_⟩
  have h : S.wei_121 (u i - -u 3) < S.wei_121 (-u 3) := by
    rw [sub_neg_eq_add, Valuation.map_neg, h1 3]; exact hO i 3
  rw [directional_eq_of_small_sub S h d, Valuation.map_neg]

theorem four_max_eq_of_constant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ)
    (h : ∀ i, w (u i) = c) : n746359 w u = c := by
  show Finset.univ.sup (fun i => w (u i)) = c
  rw [show (fun i => w (u i)) = fun _ => c from funext h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem generic_fiber_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem pair_value_eq_seventh_power {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ) (hc : c ≠ 0) (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    LevelSeven_1.pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
  unfold LevelSeven_1.pp
  rw [four_max_eq_of_constant w u c h, map_mul, map_mul, map_pow, h i, h j, ← sq, mul_div_right_comm,
    div_self (pow_ne_zero 2 hc), one_mul]

theorem pair_max_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hn : n746359 w (u ∘ σ) = n746359 w u) :
    LevelSeven_1.f670928 D w (u ∘ σ) = LevelSeven_1.f670928 D w u := by
  have hp : ∀ i j, LevelSeven_1.pp D w (u ∘ σ) i j = LevelSeven_1.pp D w u (σ i) (σ j) := by
    intro i j; unfold LevelSeven_1.pp; rw [hn]; rfl
  unfold LevelSeven_1.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem log_deriv_div_of_ne_zero_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold exists_integral_adjoint_separator
  rw [h]
  field_simp
  ring

theorem maximal_coordinate_directional_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {τ : F} (hu : LevelSeven_1.Com_101 D u)
    (lie_103 : ∀ i, S.wei_121 (u i) = n746359 S.wei_121 u) (hτ : directional_valuation_quadruple_condition u S τ) :
    LevelSeven_1.f670928 D S.wei_121 u = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
  have hnA : n746359 S.wei_121 u ≠ 0 := by rw [← lie_103 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hg : ∀ k, S.wei_121 (u k / u 3) = 1 := fun k => by rw [map_div₀, lie_103 k, lie_103 3, div_self hnA]
  have hom : ∀ k, S.wei_121 (exists_integral_adjoint_separator D (u k / u 3)) = S.wei_121 (D (u k / u 3)) := fun k => by
    unfold exists_integral_adjoint_separator; rw [map_div₀, hg k, div_one]
  have hc : S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    have h := hτ.2.1
    have e : exists_integral_adjoint_separator D (u 2 / u 3) =
        (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) + τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hsum : D (u 0 / u 3) = -(D (u 1 / u 3) + D (u 2 / u 3)) := by
    have h3 := hu.ne 3
    have e : u 0 / u 3 = -1 - u 1 / u 3 - u 2 / u 3 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
    ring
  have hb : ∀ k, S.wei_121 (exists_integral_adjoint_separator D (u k / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · show S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 3)) ≤ _
      rw [hom 0, hsum, Valuation.map_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [← hom 1]
      · rw [← hom 2]; exact hc
    · exact le_rfl
    · exact hc
    · show S.wei_121 (exists_integral_adjoint_separator D (u 3 / u 3)) ≤ _
      rw [div_self (hu.ne 3)]
      unfold exists_integral_adjoint_separator
      rw [Derivation.map_one_eq_zero, zero_div, Valuation.map_zero]
      exact zero_le
  have hle : LevelSeven_1.pp D S.wei_121 u 1 3 ≤ LevelSeven_1.f670928 D S.wei_121 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D S.wei_121 u c.1 c.2) (Finset.mem_univ (1, 3))
  rw [pair_value_eq_seventh_power D S.wei_121 u _ hnA lie_103] at hle
  refine le_antisymm ?_ hle
  unfold LevelSeven_1.f670928
  refine Finset.sup_le fun c _ => ?_
  show LevelSeven_1.pp D S.wei_121 u c.1 c.2 ≤ _
  rw [pair_value_eq_seventh_power D S.wei_121 u _ hnA lie_103]
  refine pow_le_pow_left' ?_ 7
  rw [← div_div_div_cancel_right₀ (hu.ne 3) (u c.1) (u c.2),
    log_deriv_div_of_ne_zero_1 D (div_ne_zero (hu.ne _) (hu.ne 3)) (div_ne_zero (hu.ne _) (hu.ne 3)),
    sub_eq_add_neg]
  exact (Valuation.map_add _ _ _).trans (max_le (hb _) (by rw [Valuation.map_neg]; exact hb _))

namespace smooth_homogeneous_presentation_spec

theorem weight_le_of_le_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  rcases (lex_comparison_coordinates hx hy).mp h with h' | ⟨h', _⟩
  · exact h'.le
  · exact h'.le

theorem uniform_max_direction_criterion {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {τ : F} (hu : LevelSeven_1.Com_101 D u)
    (lie_103 : ∀ i, S.wei_121 (u i) = n746359 S.wei_121 u) (h_loc_1758 : ∀ d i, S.w d (u i) = S.w d (u 3))
    (hτ : directional_valuation_quadruple_condition u S τ) (d : S.Dir) (eva_108 : LevelSeven_1.f670928 D (S.w d) u ≠ 0) :
    eta_100 (LevelSeven_1.f670928 D (S.w d) u) ≤ 7 * eta_100 (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) := by
  have h_ne_zero_219 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hnA : n746359 S.wei_121 u ≠ 0 := by rw [← lie_103 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D (S.w d) u c.1 c.2)
  have he : LevelSeven_1.f670928 D (S.w d) u = S.w d (exists_integral_adjoint_separator D (u c.1 / u c.2)) ^ 7 := by
    rw [← pair_value_eq_seventh_power D (S.w d) u _ h_ne_zero_219 (h_loc_1758 d)]; exact hc
  have hom : exists_integral_adjoint_separator D (u c.1 / u c.2) ≠ 0 := by
    intro h; rw [he, h, Valuation.map_zero, zero_pow (by norm_num)] at eva_108; exact eva_108 rfl
  have hw0 : S.wei_121 (exists_integral_adjoint_separator D (u c.1 / u c.2)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have ha0 : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hle : S.wei_121 (exists_integral_adjoint_separator D (u c.1 / u c.2)) ^ 7 ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 := by
    rw [← pair_value_eq_seventh_power D S.wei_121 u _ hnA lie_103, ← maximal_coordinate_directional_bound hu lie_103 hτ]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D S.wei_121 u c.1 c.2)
      (Finset.mem_univ c)
  have h7 := weight_le_of_le_1 (pow_ne_zero 7 hw0) (pow_ne_zero 7 ha0) hle
  rw [(coordinate_weights_pow hw0 7).1, (coordinate_weights_pow ha0 7).1] at h7
  rw [he, (coordinate_weights_pow ((Valuation.ne_zero_iff _).mpr hom) 7).1, S.size d]
  exact_mod_cast h7

theorem directional_parameter_bound_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) (d : S.Dir)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 2 u) < f670928 D (S.w d) u) :
    S.w d (τ + 1) < 1 ∧
      S.w d (exists_integral_adjoint_separator D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
  obtain ⟨lie_103, h_loc_1758⟩ := four_values_eq S hS.2.2.2.2.2.2.2
  have hu : LevelSeven_1.Com_101 D u := hS.2.1
  have h_ne_zero_219 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_lt_665 : S.wei_121 ((τ - 1) - (τ + 1)) < S.wei_121 (τ + 1) := by
    rw [hτ.2.2.2, show (τ - 1) - (τ + 1) = -(2 : F) by ring, Valuation.map_neg]
    have := S.small
    simpa using this
  have h_le_6863 : S.w d (τ - 1) = S.w d (τ + 1) := directional_eq_of_small_sub S h_lt_665 d
  have hom : exists_integral_adjoint_separator D (u 2 / u 1) =
      (τ + 1) * (τ - 1) * exists_integral_adjoint_separator D (u 1 / u 3) + (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [← div_div_div_cancel_right₀ (hu.ne 3) (u 2) (u 1),
      log_deriv_div_of_ne_zero_1 D (div_ne_zero (hu.ne 2) (hu.ne 3)) (div_ne_zero (hu.ne 1) (hu.ne 3))]
    ring
  have hE : S.w d (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) <
      S.w d ((τ + 1) * (τ - 1) * exists_integral_adjoint_separator D (u 1 / u 3)) := by
    have h0 : S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3) - τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) <
        S.wei_121 ((τ + 1) * (τ - 1) * exists_integral_adjoint_separator D (u 1 / u 3)) := by
      rw [map_mul, map_mul, Valuation.map_eq_of_sub_lt _ h_lt_665, hτ.2.2.2, one_mul, one_mul]
      exact hτ.2.1
    exact directional_value_lt_of_base_lt S h0 d
  have h_loc_2874 : S.w d (exists_integral_adjoint_separator D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [hom, Valuation.map_add_eq_of_lt_left _ hE, map_mul, map_mul, h_le_6863, sq]
  refine ⟨?_, h_loc_2874⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hτ1 : S.w d (τ + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have ha : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h_loc_5526 : eta_100 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ.2.2.2]; exact coordinates_one_1.1
  have h_loc_1724 : sum_109 (S.w d (τ + 1)) ≤ 0 := by
    have := order_antitone_of_weight_eq one_ne_zero hτ1 (by rw [h_loc_5526, coordinates_one_1.1]) hlt
    rwa [coordinates_one_1.2] at this
  have h_le_4558 : sum_109 (S.w d (τ + 1)) ≤ min 0 (sum_109 (S.w d τ)) := by
    refine le_min h_loc_1724 ?_
    by_cases hneg : sum_109 (S.w d τ) < 0
    · have h_le_4907 : S.w d τ ≠ 0 := by intro h; rw [h] at hneg; simp [sum_109] at hneg
      have hgt : S.w d 1 < S.w d τ :=   by
        rw [Valuation.map_one]
        refine lt_of_not_ge fun hle     => ?_
        rcases (lex_comparison_coordinates h_le_4907         one_ne_zero).mp hle with h | ⟨_, h'⟩
        · rw [S.size, hτ.2.2.1, coordinates_one_1.1] at h; exact lt_irrefl _ h
        · rw [coordinates_one_1.2] at h';         omega
      exact (congrArg sum_109 (Valuation.map_add_eq_of_lt_left _ hgt)).le
    · rw [not_lt] at hneg; exact h_loc_1724.trans hneg
  have h_loc_24386 : S.w d (τ + 1) ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ1) ha
  have hnn : (S.w d (τ + 1) ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) ^ 7 ≤
      LevelSeven_1.o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 2 u) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [pair_value_eq_seventh_power D (S.w d) (mul_eq_map_inv_of_inv_eq 2 u) (S.w d (u 3)) h_ne_zero_219 (fun i => h_loc_1758 d _), ← h_loc_2874]
    exact le_of_eq (by simp [mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_def])
  have eva_108 : LevelSeven_1.f670928 D (S.w d) u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have h_loc_13701 := uniform_max_direction_criterion hu lie_103 h_loc_1758 hτ d eva_108
  have h_loc_22180 := smooth_directional_estimate hS hτ d
  obtain ⟨hm1, par_101⟩ := lex_coordinates_mul (pow_ne_zero 2 hτ1) ha
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := coordinate_weights_pow hτ1 2
  obtain ⟨hp1, hp2⟩ := coordinate_weights_pow h_loc_24386 7
  have hla : eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) = eta_100 (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) := S.size d _
  have hep : LevelSeven_1.f670928 D (S.w d) u ≤ (S.w d (τ + 1) ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) ^ 7 := by
    rw [lex_comparison_coordinates eva_108 (pow_ne_zero 7 h_loc_24386), hp1, hp2, hm1, par_101, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, h_loc_5526]
    push_cast at h_loc_13701 h_loc_22180 ⊢
    rcases lt_or_eq_of_le h_loc_13701 with h | h
    · left; linarith
    · right; constructor
      · linarith
      · rw [h_loc_22180]; nlinarith [h_le_4558]
  exact absurd (lt_of_lt_of_le hd (hep.trans hnn)) (lt_irrefl _)

theorem symbol_mul_left_defect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (log_height_linear_family : h ≠ 0) :
    symbol D δ (g * g') h - symbol D δ g h - symbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * exists_integral_adjoint_separator D h := by
  unfold symbol exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem symbol_neg_one_left {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {h : F} (log_height_linear_family : h ≠ 0) :
    symbol D δ (-1) h = -δ (-1) * exists_integral_adjoint_separator D h := by
  unfold symbol exists_integral_adjoint_separator
  rw [map_neg, Derivation.map_one_eq_zero]
  field_simp
  ring

theorem delta_neg_one_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := hA.mul 0 0
  have h1 := hA.mul 1 1
  have hs := hA.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, sub_zero, Valuation.map_zero,
    Valuation.map_one, mul_one, one_mul, add_neg_cancel, Valuation.map_neg, max_self] at h0 h1 hs
  have has_matrix_derivative_at_ratio : δ 0 = 0 := by simpa using h0
  rw [has_matrix_derivative_at_ratio, zero_sub] at hs
  have h_loc_21736 : w (δ 1) ≤ w 2 := by
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]; exact h1
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h_loc_21736)
  rw [Valuation.map_neg]; exact hs

theorem valuation_mul_div_two_le_1 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a x : F) (ha : w a ≤ w 2) : w (a * x / 2) ≤ w x := by
  have ht : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm (w x)]
  gcongr

theorem bracket_mul_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (log_height_linear_family : h ≠ 0) :
    w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h) ∧
      w (sec_103 D δ (-1) h) ≤ w (exists_integral_adjoint_separator D h) := by
  by_cases h2 : (2 : F) = 0
  · simp [sec_103, h2]
  have e1 : sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * exists_integral_adjoint_separator D h / 2 := by
    rw [← symbol_mul_left_defect D δ hg hg' log_height_linear_family]; unfold sec_103; ring
  have e2 : sec_103 D δ (-1) h = -δ (-1) * exists_integral_adjoint_separator D h / 2 := by
    unfold sec_103; rw [symbol_neg_one_left D δ log_height_linear_family]
  rw [e1, e2]
  refine ⟨valuation_mul_div_two_le_1 w h2 _ _ ?_, valuation_mul_div_two_le_1 w h2 _ _ ?_⟩
  · have hm := hA.mul g g'
    rw [Nat.cast_ofNat] at hm
    have hgg : w (g * g') ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hg hg')
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgg), map_mul w g g']
    exact hm
  · rw [Valuation.map_neg]; exact delta_neg_one_bound w δ hA

theorem base_automorphy_factor_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (log_height_linear_family : h ≠ 0) :
    S.wei_121 (sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h) ≤ max (S.wei_121 (exists_integral_adjoint_separator D g)) (S.wei_121 (exists_integral_adjoint_separator D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_lt_1297 : ((2 : ℕ) : F) = 2 := by norm_num
  simp only [h_lt_1297] at hφ
  have hsym : symbol D (S.δ d) g h - symbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * exists_integral_adjoint_separator D h - (S.δ d h - S.δ0 h - φ * D h) / h * exists_integral_adjoint_separator D g := by
    simp only [symbol, exists_integral_adjoint_separator]
    field_simp
    ring
  have hlo_102 : sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h =
      ((S.δ d g - S.δ0 g - φ * D g) / g * exists_integral_adjoint_separator D h -
        (S.δ d h - S.δ0 h - φ * D h) / h * exists_integral_adjoint_separator D g) / 2 := by
    simp only [sec_103]
    rw [← sub_div, hsym]
  rw [hlo_102]
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, Valuation.map_zero]
    exact zero_le
  have exists_norm_reduction : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hq : ∀ x : F, x ≠ 0 → S.wei_121 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.wei_121 2 := by
    intro x hx
    have hwx : S.wei_121 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hwx)]
    exact hφ x
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) (hq h log_height_linear_family)

theorem le_of_seventh_pow_le_3 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem log_deriv_const_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {s : F} (hs : s ^ 2 = 1) (x : F) : exists_integral_adjoint_separator D (s * x) = exists_integral_adjoint_separator D x := by
  have h : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, one_mul]
  · rw [eq_neg_of_add_eq_zero_left h]
    unfold exists_integral_adjoint_separator
    rw [neg_one_mul, map_neg, neg_div_neg_eq]

theorem automorphy_factor_antisymm_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  simp only [sec_103, symbol]
  ring

theorem automorphy_factor_self {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : sec_103 D δ g g = 0 := by
  simp only [sec_103, symbol, sub_self, zero_div]

theorem automorphy_factor_one_le_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) {h : F}
    (log_height_linear_family : h ≠ 0) : w (sec_103 D δ 1 h) ≤ w (exists_integral_adjoint_separator D h) := by
  have e := (bracket_mul_error_bound D w δ hA one_ne_zero one_ne_zero log_height_linear_family).1
  rwa [one_mul, show sec_103 D δ 1 h - sec_103 D δ 1 h - sec_103 D δ 1 h = -sec_103 D δ 1 h by ring,
    Valuation.map_neg] at e

theorem log_deriv_factor_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (log_height_linear_family : h ≠ 0) {A : Γ} (hom : w (exists_integral_adjoint_separator D h) ≤ A)
    (h1 : w (sec_103 D δ g h) ≤ A) (h2 : w (sec_103 D δ g' h) ≤ A) : w (sec_103 D δ (g * g') h) ≤ A := by
  have e := (bracket_mul_error_bound D w δ hA hg hg' log_height_linear_family).1
  rw [show sec_103 D δ (g * g') h =
      (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) + sec_103 D δ g h + sec_103 D δ g' h by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le (e.trans hom) h1)) h2)

theorem automorphy_factor_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) {g h : F}
    (hg : g ≠ 0) (log_height_linear_family : h ≠ 0) {A : Γ} (hom : w (exists_integral_adjoint_separator D h) ≤ A) (h1 : w (sec_103 D δ g h) ≤ A) :
    w (sec_103 D δ g⁻¹ h) ≤ A := by
  have e := (bracket_mul_error_bound D w δ hA hg (inv_ne_zero hg) log_height_linear_family).1
  rw [mul_inv_cancel₀ hg] at e
  have e1 := automorphy_factor_one_le_log_deriv D w δ hA log_height_linear_family
  rw [show sec_103 D δ g⁻¹ h =
      sec_103 D δ 1 h - (sec_103 D δ 1 h - sec_103 D δ g h - sec_103 D δ g⁻¹ h) - sec_103 D δ g h by ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le (e1.trans hom) (e.trans hom))) h1)

theorem automorphy_factor_le_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) {s h : F}
    (hs : s ^ 2 = 1) (log_height_linear_family : h ≠ 0) : w (sec_103 D δ s h) ≤ w (exists_integral_adjoint_separator D h) := by
  have h' : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h' with h' | h'
  · rw [sub_eq_zero.mp h']
    exact automorphy_factor_one_le_log_deriv D w δ hA log_height_linear_family
  · rw [eq_neg_of_add_eq_zero_left h']
    exact (bracket_mul_error_bound D w δ hA one_ne_zero one_ne_zero log_height_linear_family).2

theorem unit_factor_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) {s a b h : F}
    (hs : s ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (log_height_linear_family : h ≠ 0) {A : Γ} (hom : w (exists_integral_adjoint_separator D h) ≤ A)
    (h1 : w (sec_103 D δ a h) ≤ A) (h2 : w (sec_103 D δ b h) ≤ A) : w (sec_103 D δ (s * (a / b)) h) ≤ A := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [div_eq_mul_inv]
  refine log_deriv_factor_estimate D w δ hA hs0 (mul_ne_zero ha (inv_ne_zero hb)) log_height_linear_family hom
    ((automorphy_factor_le_log_deriv D w δ hA hs log_height_linear_family).trans hom) ?_
  exact log_deriv_factor_estimate D w δ hA ha (inv_ne_zero hb) log_height_linear_family hom h1
    (automorphy_factor_bound D w δ hA hb log_height_linear_family hom h2)

theorem jacobian_eq_ratio_symbol_value {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (c : Γ) (hc : c ≠ 0)
    (h : ∀ i, w (v i) = c) : LevelSeven_1.jacobian_matrix_identity D w δ v = w (sec_103 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  unfold LevelSeven_1.jacobian_matrix_identity
  rw [four_max_eq_of_constant w v c h, map_mul, map_pow, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hc)

theorem smooth_presentation_local_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) :
    (∀ i j, S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) ∧
      ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
        S.wei_121 (sec_103 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ∧
          ∀ d, S.wei_121 (sec_103 D (S.δ d) (s * (u i / u j)) (t * (u k / u l))) ≤
            S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
  have hu : LevelSeven_1.Com_101 D u := hS.2.1
  obtain ⟨lie_103, -⟩ := four_values_eq S hS.2.2.2.2.2.2.2
  have hnA : n746359 S.wei_121 u ≠ 0 := by rw [← lie_103 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hep := maximal_coordinate_directional_bound hu lie_103 hτ
  have hom : ∀ i j, S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    intro i j
    have hle : LevelSeven_1.pp D S.wei_121 u i j ≤ LevelSeven_1.f670928 D S.wei_121 u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D S.wei_121 u c.1 c.2)
        (Finset.mem_univ (i, j))
    rw [pair_value_eq_seventh_power D S.wei_121 u _ hnA lie_103, hep] at hle
    exact le_of_seventh_pow_le_3 hle
  have hk : ∀ k : Fin 4, S.wei_121 (sec_103 D S.δ0 ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    intro k
    have h1 : LevelSeven_1.jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 k) ≤ derivation_valuation_scale D S.wei_121 S.δ0 u :=
      Finset.le_sup (f := fun k : Fin 4 => LevelSeven_1.jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ k)
    rw [jacobian_eq_ratio_symbol_value D S.wei_121 S.δ0 (u ∘ Equiv.swap 0 k) _ hnA (fun i => lie_103 _)] at h1
    exact le_of_seventh_pow_le_3 ((h1.trans blo_104).trans_eq hep)
  have tendsto_inv_pow_at_top_zero : S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    simpa using hk 0
  have r1 : S.wei_121 (sec_103 D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 1
  have r2 : S.wei_121 (sec_103 D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 2
  have hr : ∀ a, u a / u 3 ≠ 0 := fun a => div_ne_zero (hu.ne a) (hu.ne 3)
  have ope_100 : ∀ g h : F, S.wei_121 (sec_103 D S.δ0 g h) = S.wei_121 (sec_103 D S.δ0 h g) := fun g h => by
    rw [automorphy_factor_antisymm_2, Valuation.map_neg]
  have base : ∀ a b : Fin 4, S.wei_121 (sec_103 D S.δ0 (u a / u 3) (u b / u 3)) ≤
      S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    have h_loc_14523 : u 3 / u 3 = 1 := div_self (hu.ne 3)
    have zero : ∀ g, S.wei_121 (sec_103 D S.δ0 g g) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := fun g => by
      rw [automorphy_factor_self, Valuation.map_zero]; exact zero_le
    have one : ∀ b, S.wei_121 (sec_103 D S.δ0 (u 3 / u 3) (u b / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) :=
      fun b => by
        rw [h_loc_14523]; exact (automorphy_factor_one_le_log_deriv D S.wei_121 S.δ0 S.mul_vec_projection (hr b)).trans (hom b 3)
    have one' : ∀ a, S.wei_121 (sec_103 D S.δ0 (u a / u 3) (u 3 / u 3)) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) :=
      fun a => (ope_100 _ _).trans_le (one a)
    intro a b
    match a, b with
    | 0, 0 => exact zero _
    | 0, 1 => exact (ope_100 _ _).trans_le r2
    | 0, 2 => exact r1
    | 0, 3 => exact one' _
    | 1, 0 => exact r2
    | 1, 1 => exact zero _
    | 1, 2 => exact tendsto_inv_pow_at_top_zero
    | 1, 3 => exact one' _
    | 2, 0 => exact (ope_100 _ _).trans_le r1
    | 2, 1 => exact (ope_100 _ _).trans_le tendsto_inv_pow_at_top_zero
    | 2, 2 => exact zero _
    | 2, 3 => exact one' _
    | 3, 0 => exact one _
    | 3, 1 => exact one _
    | 3, 2 => exact one _
    | 3, 3 => exact zero _
  have gen : ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
      S.wei_121 (sec_103 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    intro s t hs ht i j k l
    have q : ∀ a b, u a / u b = (u a / u 3) / (u b / u 3) := fun a b =>
      (div_div_div_cancel_right₀ (hu.ne 3) _ _).symm
    have exc_101 : t ≠ 0 := by rintro rfl; norm_num at ht
    have hh : t * (u k / u l) ≠ 0 := mul_ne_zero exc_101 (div_ne_zero (hu.ne k) (hu.ne l))
    have h_loc_3610 : S.wei_121 (exists_integral_adjoint_separator D (t * (u k / u l))) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
      rw [log_deriv_const_mul D ht]; exact hom k l
    have reduce_to_relatively_closed_field : ∀ a, S.wei_121 (sec_103 D S.δ0 (u a / u 3) (t * (u k / u l))) ≤
        S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
      intro a
      rw [ope_100, q k l]
      exact unit_factor_estimate D S.wei_121 S.δ0 S.mul_vec_projection ht (hr k) (hr l) (hr a) (hom a 3)
        (base k a) (base l a)
    rw [q i j]
    exact unit_factor_estimate D S.wei_121 S.δ0 S.mul_vec_projection hs (hr i) (hr j) hh h_loc_3610 (reduce_to_relatively_closed_field i) (reduce_to_relatively_closed_field j)
  refine ⟨hom, fun s t hs ht i j k l => ⟨gen s t hs ht i j k l, fun d => ?_⟩⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have exc_101 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hC := base_automorphy_factor_comparison S d (mul_ne_zero hs0 (div_ne_zero (hu.ne i) (hu.ne j)))
    (mul_ne_zero exc_101 (div_ne_zero (hu.ne k) (hu.ne l)))
  rw [log_deriv_const_mul D hs, log_deriv_const_mul D ht] at hC
  rw [show sec_103 D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) =
      (sec_103 D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) -
        sec_103 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) +
        sec_103 D S.δ0 (s * (u i / u j)) (t * (u k / u l)) by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le (hC.trans (max_le (hom i j) (hom k l))) (gen s t hs ht i j k l))

theorem smooth_directional_parameter_relation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir) :
    S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
  have hu : LevelSeven_1.Com_101 D u := hS.2.1
  have lie_103 := (four_values_eq S hS.2.2.2.2.2.2.2).1
  have hep := maximal_coordinate_directional_bound (S := S) hu lie_103 hτ
  have ha0 : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h0 : S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    have hA := smooth_derivation_transfer hS
    rw [max_eq_left blo_104, hep, ← pow_mul, mul_comm 7 2, pow_mul] at hA
    exact lt_of_pow_lt_pow_left' 7 hA
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hU := hS.1.1.2.2.2 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d _ _ hg hh'
  obtain ⟨hD1, analytic_norm_bound_eq⟩ := smooth_presentation_local_estimate hS hτ blo_104
  have hneg : ∀ x : F, -x = (-1) * x := fun x => by ring
  have hom : ∀ x : F, exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
    intro x; unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]
  have hs : size D S.wei_121 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    unfold size
    refine max_le ?_ (max_le ?_ ?_)
    · rw [neg_div (u 3) (u 1), neg_div (u 3) (u 2), hneg (u 1 / u 3), hneg (u 2 / u 3)]
      exact (analytic_norm_bound_eq (-1) (-1) (by norm_num) (by norm_num) 1 3 2 3).1
    · rw [neg_div, hom]
    · rw [neg_div, hom]; exact hD1 2 3
  have h2 : S.wei_121 2 < 1 := by have := S.small; simpa using this
  have hpos : 0 < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 ha0)
  have hdiff : S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u - transfer_derivation_bounds D S.δ0 q0 u) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    refine lt_of_le_of_lt hU ?_
    calc S.wei_121 2 * size D S.wei_121 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2
        ≤ S.wei_121 2 * S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _
      _ < 1 * S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := mul_lt_mul_of_pos_right h2 hpos
      _ = S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := one_mul _
  calc S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u)
      = S.wei_121 ((transfer_derivation_bounds D (S.δ d) (q d) u - transfer_derivation_bounds D S.δ0 q0 u) + transfer_derivation_bounds D S.δ0 q0 u) := by rw [sub_add_cancel]
    _ ≤ max (S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) u - transfer_derivation_bounds D S.δ0 q0 u)) (S.wei_121 (transfer_derivation_bounds D S.δ0 q0 u)) :=
        Valuation.map_add _ _ _
    _ < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := max_lt hdiff h0

theorem valuation_lt_sq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {a : Γ} (ha : a ≠ 0) {z m : F}
    (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2) (hm : S.wei_121 m ≤ a) : S.wei_121 z < a ^ 2 := by
  by_cases h_loc_8439 : z = 0
  · subst h_loc_8439; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (pow_ne_zero 2 ha)
  have hwz : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr h_loc_8439
  have hR : S.w d 2 * S.w d m ^ 2 ≠ 0 := fun h => hwz (le_antisymm (h ▸ hz) zero_le)
  have h2 : S.w d 2 ≠ 0 := left_ne_zero_of_mul hR
  have hm0 : S.w d m ≠ 0 := fun h => hR (by rw [h]; simp)
  have hmm : m ≠ 0 := fun h => hm0 (by rw [h, Valuation.map_zero])
  have h_le_6587 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, Valuation.map_zero])
  have h_ne_zero_1060 : S.wei_121 m ≠ 0 := (Valuation.ne_zero_iff _).mpr hmm
  have level_ne_one : eta_100 (S.w d z) ≤ eta_100 (S.w d 2 * S.w d m ^ 2) := by
    rcases (lex_comparison_coordinates hwz hR).mp hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hmul := lex_coordinates_mul h2 (pow_ne_zero 2 hm0)
  have ten_101 := coordinate_weights_pow hm0 2
  have hs : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have h_lt_933 : eta_100 (S.wei_121 2) < 0 := by
    have := weight_lt_of_lt ((Valuation.ne_zero_iff _).mpr h_le_6587) (S.sum_compl_eq_zero_1 2)
      (by rw [← Valuation.map_one S.wei_121]; exact S.sum_compl_eq_zero_1 1) hs
    rwa [coordinates_one_1.1] at this
  have hlm : eta_100 (S.wei_121 m) ≤ eta_100 a := by
    rcases (lex_comparison_coordinates h_ne_zero_1060 ha).mp hm with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hpa := coordinate_weights_pow ha 2
  apply lt_of_weight_lt_1 (pow_ne_zero 2 ha)
  rw [hmul.1, ten_101.1, S.size d 2, S.size d m, S.size d z] at level_ne_one
  rw [hpa.1]
  push_cast at level_ne_one ⊢
  linarith

theorem exists_max_directional_value {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {a M N : Γ} (hM : ∃ m, M = S.w d m ∧ S.wei_121 m ≤ a)
    (hN : ∃ m, N = S.w d m ∧ S.wei_121 m ≤ a) : ∃ m, max M N = S.w d m ∧ S.wei_121 m ≤ a := by
  rcases max_choice M N with e | e <;> rw [e]
  · exact hM
  · exact hN

theorem directional_symbol_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {a : Γ} {g h : F} (hj : S.wei_121 (sec_103 D (S.δ d) g h) ≤ a)
    (hg : S.wei_121 (exists_integral_adjoint_separator D g) ≤ a) (log_height_linear_family : S.wei_121 (exists_integral_adjoint_separator D h) ≤ a) :
    ∃ m, size D (S.w d) (S.δ d) g h = S.w d m ∧ S.wei_121 m ≤ a :=
  exists_max_directional_value S d ⟨_, rfl, hj⟩ (exists_max_directional_value S d ⟨_, rfl, hg⟩ ⟨_, rfl, log_height_linear_family⟩)

theorem gram_form_comm_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  simp only [gram_form_eq_quadratic_of_sum, sec_103, symbol]
  ring

theorem log_deriv_neg_invariant_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem smooth_parameter_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir) :
    S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) (mul_eq_map_inv_of_inv_eq 2 u) + transfer_derivation_bounds D (S.δ d) (q d) u) <
      S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
  have hu : LevelSeven_1.Com_101 D u := hS.2.1
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h_loc_17252 : S.w d 2 < 1 := by
    have h : S.wei_121 (2 : F) < S.wei_121 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using directional_value_lt_of_base_lt S h d
  have h_loc_19450 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hS.2.2.2.2.1 d)
  have h_loc_5792 := smooth_presentation_local_estimate hS hτ blo_104
  have ha : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hR : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      z ≠ 0 ∧ S.wei_121 (exists_integral_adjoint_separator D z) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ∧
        S.wei_121 (sec_103 D (S.δ d) z z') ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rintro z z' ⟨s, i, j, hs, rfl⟩ ⟨t, k, l, ht, rfl⟩
    have det_eq_weight_two_minor : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have height_pair_one : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ((h_loc_5792.2 s t det_eq_weight_two_minor height_pair_one i j k l).2 d)⟩
    · refine mul_ne_zero ?_ (div_ne_zero (hu.ne i) (hu.ne j))
      rcases hs with rfl | rfl <;> norm_num
    · rcases hs with rfl | rfl
      · rw [one_mul]; exact h_loc_5792.1 i j
      · rw [neg_one_mul, log_deriv_neg_invariant_2]; exact h_loc_5792.1 i j
  have log_height_le_of_size_bound : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      ∃ m, size D (S.w d) (S.δ d) z z' = S.w d m ∧ S.wei_121 m ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) :=
    fun z z' hz hz' => directional_symbol_bound S d (hR z z' hz hz').2.2 (hR z z' hz hz').2.1
      (hR z' z hz' hz).2.1
  have Rx : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 1 / u 3 = s * (u i / u j) :=
    ⟨-1, 1, 3, Or.inr rfl, by ring⟩
  have derivation_place_bound_1 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 2 / u 3 = s * (u i / u j) :=
    ⟨-1, 2, 3, Or.inr rfl, by ring⟩
  have BoundedProductRing : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 3 / u 1 = s * (u i / u j) :=
    ⟨-1, 3, 1, Or.inr rfl, by ring⟩
  have valuation_range : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -(-u 3 / u 1) = s * (u i / u j) :=
    ⟨1, 3, 1, Or.inl rfl, by ring⟩
  have ThetaAdditionLaw : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ (-1 : F) = s * (u i / u j) :=
    ⟨-1, 1, 1, Or.inr rfl, by rw [div_self h1]; ring⟩
  obtain ⟨x, hx⟩ : ∃ x : F, x = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : F, y = -u 2 / u 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : F, g = -u 3 / u 1 := ⟨_, rfl⟩
  rw [← hx] at Rx
  rw [← hy] at derivation_place_bound_1
  rw [← hg] at BoundedProductRing valuation_range
  have hx0 := (hR x x Rx Rx).1
  have hy0 := (hR y y derivation_place_bound_1 derivation_place_bound_1).1
  have hg0 := (hR g g BoundedProductRing BoundedProductRing).1
  have h_loc_21323 := (hR _ _ valuation_range valuation_range).1
  have hm0 := (hR _ _ ThetaAdditionLaw ThetaAdditionLaw).1
  have hxg : x * g = (-1) * (-1) := by rw [hx, hg]; field_simp
  set Q := q d with hQ
  set δ := S.δ d with hδ
  have det_102 : transfer_derivation_bounds D δ Q (mul_eq_map_inv_of_inv_eq 2 u) = gram_form_eq_quadratic_of_sum D δ Q (y * -g) g := by
    rw [gram_form_comm_2]
    show gram_form_eq_quadratic_of_sum D δ Q (-u 3 / u 1) (-u 2 / u 1) = _
    congr 1
    · exact hg.symm
    · rw [hy, hg]; field_simp
  have dominates_ackermann_of_graded_generators : transfer_derivation_bounds D δ Q u = gram_form_eq_quadratic_of_sum D δ Q x y := by rw [hx, hy]; rfl
  have s1 : gram_form_eq_quadratic_of_sum D δ Q ((-1) * g) g = gram_form_eq_quadratic_of_sum D δ Q (-g) g := by rw [neg_one_mul]
  have s2 : gram_form_eq_quadratic_of_sum D δ Q (x * g) y = gram_form_eq_quadratic_of_sum D δ Q ((-1) * (-1)) y := by rw [hxg]
  have determinant_product_equations_of_pos : gram_form_eq_quadratic_of_sum D δ Q y g = gram_form_eq_quadratic_of_sum D δ Q g y := gram_form_comm_2 D δ Q y g
  have key : transfer_derivation_bounds D δ Q (mul_eq_map_inv_of_inv_eq 2 u) + transfer_derivation_bounds D δ Q u =
      (gram_form_eq_quadratic_of_sum D δ Q (y * -g) g - gram_form_eq_quadratic_of_sum D δ Q y g - gram_form_eq_quadratic_of_sum D δ Q (-g) g) +
      (gram_form_eq_quadratic_of_sum D δ Q ((-1) * g) g - gram_form_eq_quadratic_of_sum D δ Q (-1) g - gram_form_eq_quadratic_of_sum D δ Q g g) +
      (gram_form_eq_quadratic_of_sum D δ Q (-1) g - exists_integral_adjoint_separator D g ^ 2) + (gram_form_eq_quadratic_of_sum D δ Q g g - exists_integral_adjoint_separator D g ^ 2) +
      -(gram_form_eq_quadratic_of_sum D δ Q (x * g) y - gram_form_eq_quadratic_of_sum D δ Q x y - gram_form_eq_quadratic_of_sum D δ Q g y) +
      (gram_form_eq_quadratic_of_sum D δ Q ((-1) * (-1)) y - gram_form_eq_quadratic_of_sum D δ Q (-1) y - gram_form_eq_quadratic_of_sum D δ Q (-1) y) +
      (gram_form_eq_quadratic_of_sum D δ Q (-1) y - exists_integral_adjoint_separator D y ^ 2) + (gram_form_eq_quadratic_of_sum D δ Q (-1) y - exists_integral_adjoint_separator D y ^ 2) +
      2 * exists_integral_adjoint_separator D g ^ 2 + 2 * exists_integral_adjoint_separator D y ^ 2 := by
    linear_combination det_102 + dominates_ackermann_of_graded_generators + determinant_product_equations_of_pos - s1 + s2
  rw [key]
  have tr := fun {z m : F} (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2)
    (hm : S.wei_121 m ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) => valuation_lt_sq S d ha hz hm
  have h_loc_11696 : ∀ {z : F} {M : Γ}, S.w d z ≤ S.w d 2 * M ^ 2 →
      (∃ m, M = S.w d m ∧ S.wei_121 m ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) →
      S.wei_121 z < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    rintro z M hz ⟨m, rfl, hm⟩
    exact tr hz hm
  have norm_sub_sq_le : ∀ z : F, S.wei_121 (exists_integral_adjoint_separator D z) ≤ S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) →
      S.wei_121 (2 * exists_integral_adjoint_separator D z ^ 2) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 := by
    intro z hz
    exact tr (by rw [map_mul, map_pow]) hz
  have exists_commuting_adjoint_operator := (hR g g BoundedProductRing BoundedProductRing).2.1
  have h_loc_9885 := (hR y y derivation_place_bound_1 derivation_place_bound_1).2.1
  have decode_assignment := h_loc_11696 (h_loc_19450 y g (-g) hy0 hg0 h_loc_21323).1
    (exists_max_directional_value S d (log_height_le_of_size_bound y g derivation_place_bound_1 BoundedProductRing) (log_height_le_of_size_bound _ g valuation_range BoundedProductRing))
  have E2 := h_loc_11696 (h_loc_19450 (-1) g g hm0 hg0 hg0).1
    (exists_max_directional_value S d (log_height_le_of_size_bound _ g ThetaAdditionLaw BoundedProductRing) (log_height_le_of_size_bound g g BoundedProductRing BoundedProductRing))
  have indexed_polynomial_row := tr (h_loc_19450 g g g hg0 hg0 hg0).2.1 exists_commuting_adjoint_operator
  have finitary_prime_condition := tr (h_loc_19450 g g g hg0 hg0 hg0).2.2.1 exists_commuting_adjoint_operator
  have integral_polynomial_hypothesis := h_loc_11696 (h_loc_19450 x y g hx0 hy0 hg0).1
    (exists_max_directional_value S d (log_height_le_of_size_bound x y Rx derivation_place_bound_1) (log_height_le_of_size_bound g y BoundedProductRing derivation_place_bound_1))
  rw [← Valuation.map_neg] at integral_polynomial_hypothesis
  have E6 := h_loc_11696 (h_loc_19450 (-1) y (-1) hm0 hy0 hm0).1
    (exists_max_directional_value S d (log_height_le_of_size_bound _ y ThetaAdditionLaw derivation_place_bound_1) (log_height_le_of_size_bound _ y ThetaAdditionLaw derivation_place_bound_1))
  have E7 := tr (h_loc_19450 y y y hy0 hy0 hy0).2.1 h_loc_9885
  have E8 := norm_sub_sq_le g exists_commuting_adjoint_operator
  have type_a_root_number_field_polynomial_condition := norm_sub_sq_le y h_loc_9885
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ decode_assignment E2) indexed_polynomial_row) finitary_prime_condition) integral_polynomial_hypothesis) E6)
    E7) E7) E8) type_a_root_number_field_polynomial_condition

theorem gram_eq_symbol_sq_add {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) {g h : F} (hg : g ≠ 0) (log_height_linear_family : h ≠ 0) :
    h ^ 2 * gram_form_eq_quadratic_of_sum D δ q g h =
      (h * sec_103 D δ g h) ^ 2 + q g / g ^ 2 * D h ^ 2 + q h * exists_integral_adjoint_separator D g ^ 2 + h * exists_integral_adjoint_separator D g * D h := by
  unfold gram_form_eq_quadratic_of_sum
  simp only [exists_integral_adjoint_separator]
  field_simp

theorem directional_value_lt_product {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y z : F} (hz : S.wei_121 z = 1) (hy : y ≠ 0)
    (h : S.wei_121 x < S.wei_121 y) : S.w d x < S.w d y * S.w d z := by
  have h_loc_8439 : z ≠ 0 := by rintro rfl; simp at hz
  have h_loc_14963 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have h_diff_64 : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr h_loc_8439
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (mul_ne_zero h_loc_14963 h_diff_64)
  apply lt_of_weight_lt_1 (mul_ne_zero h_loc_14963 h_diff_64)
  rw [(lex_coordinates_mul h_loc_14963 h_diff_64).1, S.size d x, S.size d y, S.size d z, hz, coordinates_one_1.1,
    add_zero]
  exact weight_lt_of_lt ((Valuation.ne_zero_iff _).mpr hx) (S.sum_compl_eq_zero_1 x) (S.sum_compl_eq_zero_1 y) h

theorem valuation_two_mul_lt_sq {F : Type} [Field F] (w : Valuation F Γ) {m a : F} (h2 : w 2 < 1)
    (ha : a ≠ 0) (hm : w m ≤ w a) : w (2 * m * a) < w (a ^ 2) := by
  have hwa : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_mul, map_mul, map_pow, sq, mul_assoc]
  calc w 2 * (w m * w a) ≤ w 2 * (w a * w a) := by gcongr
    _ < 1 * (w a * w a) := mul_lt_mul_of_pos_right h2 (mul_pos hwa hwa)
    _ = w a * w a := one_mul _

theorem smooth_directional_valuation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 2 u) < f670928 D (S.w d) u) :
    S.w d (((u 0 + u 3) / u 1 * sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2 -
        exists_integral_adjoint_separator D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) <
      (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
  have hu : LevelSeven_1.Com_101 D u := hS.2.1
  obtain ⟨lie_103, h_loc_1758⟩ := four_values_eq S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h_loc_5483 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  obtain ⟨hτ1, h_arg_1902⟩ := directional_parameter_bound_1 hS hτ d hd
  have h_diff_80 := hS.2.2.2.2.1 d
  have h_loc_19450 := hS.1.1.2.1
  obtain ⟨-, h_loc_5792⟩ := smooth_presentation_local_estimate hS hτ blo_104
  have h_loc_1940 := smooth_directional_parameter_relation hS hτ blo_104 d
  have hF0 := smooth_parameter_estimate hS hτ blo_104 d
  have ha0 : exists_integral_adjoint_separator D (u 1 / u 3) ≠ 0 := hτ.1
  have h_le_4907 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have h_loc_10587 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have h_loc_685 : S.w d (2 : F) < 1 := by
    have := directional_value_lt_of_base_lt S (x := (2 : F)) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have analytic_polynomial_condition_of_special_linear : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero h_loc_5483 h1
  have hnA : 0 < n746359 S.wei_121 u := by
    rw [← lie_103 1]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h1)
  have h_lt_661 : S.wei_121 ((u 0 + u 3) / u 1) < 1 := by
    rw [map_div₀, lie_103 1, div_lt_one₀ hnA]
    exact hS.2.2.2.2.2.2.2 0 3
  have h_lt_637 : S.w d ((u 0 + u 3) / u 1) < 1 := by
    have := directional_value_lt_of_base_lt S (x := (u 0 + u 3) / u 1) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb1 : 1 + (u 0 + u 3) / u 1 = -u 2 / u 1 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    field_simp
    linear_combination this
  have h_loc_7133 : S.w d (1 + (u 0 + u 3) / u 1) = 1 := by
    rw [hb1, map_div₀, Valuation.map_neg, h_loc_1758 d 2, h_loc_1758 d 1,
      div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hg0 : -u 3 / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3) h1
  have h_loc_7995 : S.w d (-u 3 / u 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, h_loc_1758 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_ne_zero_940 : exists_integral_adjoint_separator D (-u 3 / u 1) = -exists_integral_adjoint_separator D (u 1 / u 3) := by
    rw [log_deriv_div_of_ne_zero_1 D (neg_ne_zero.mpr h3) h1, log_deriv_div_of_ne_zero_1 D h1 h3]
    unfold exists_integral_adjoint_separator
    rw [map_neg, neg_div_neg_eq]
    ring
  have h_loc_20842 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * exists_integral_adjoint_separator D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold exists_integral_adjoint_separator
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have h_loc_12990 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, h_loc_1758 d 2, h_loc_1758 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_loc_8829 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [h_loc_20842, Valuation.map_neg, map_mul, h_loc_12990, one_mul, h_arg_1902]
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hσ2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  have h_mem_1640 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have h_loc_12741 : transfer_derivation_bounds D (S.δ d) (q d) (mul_eq_map_inv_of_inv_eq 2 u) =
      gram_form_eq_quadratic_of_sum D (S.δ d) (q d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1) := by
    rw [hb1, show mul_eq_map_inv_of_inv_eq 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [transfer_derivation_bounds, Function.comp_apply, hσ1, hσ2, h_mem_1640]
  have h_lt_19 : S.wei_121 (transfer_derivation_bounds D (S.δ d) (q d) (mul_eq_map_inv_of_inv_eq 2 u)) < S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3) ^ 2) := by
    rw [map_pow]
    have e : transfer_derivation_bounds D (S.δ d) (q d) (mul_eq_map_inv_of_inv_eq 2 u) =
        (transfer_derivation_bounds D (S.δ d) (q d) (mul_eq_map_inv_of_inv_eq 2 u) + transfer_derivation_bounds D (S.δ d) (q d) u) - transfer_derivation_bounds D (S.δ d) (q d) u := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF0 h_loc_1940)
  have h_loc_15441 : S.wei_121 (sec_103 D (S.δ d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1)) ≤
      S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    have := (h_loc_5792 (-1) (-1) (by norm_num) (by norm_num) 3 1 2 1).2 d
    rwa [neg_one_mul, neg_one_mul, ← neg_div, ← neg_div, ← hb1] at this
  have exponential_coordinates := (h_loc_19450 K F D u hu (S.w d) (S.δ d) (q d) h_loc_685 (S.ap d) h_diff_80 (-u 3 / u 1)
    ((u 0 + u 3) / u 1) 1 hg0 analytic_polynomial_condition_of_special_linear one_ne_zero).2.2.2 h_lt_637.le h_loc_7133
  have h_le_5336 := gram_eq_symbol_sq_add D (S.δ d) (q d) hg0 analytic_polynomial_condition_of_special_linear
  have h_loc_25128 : (u 0 + u 3) / u 1 * exists_integral_adjoint_separator D ((u 0 + u 3) / u 1) = D ((u 0 + u 3) / u 1) := by
    unfold exists_integral_adjoint_separator; field_simp
  rw [h_ne_zero_940] at exponential_coordinates h_le_5336
  set b := (u 0 + u 3) / u 1 with h_arg_12842
  set g := -u 3 / u 1 with h_arg_11927
  set a := exists_integral_adjoint_separator D (u 1 / u 3) with h_loc_17518
  set E := (1 + b) ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) g (1 + b) - b ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) g b -
    b * -a * (exists_integral_adjoint_separator D b - -a) with h_loc_18443
  have key : (b * sec_103 D (S.δ d) g b) ^ 2 - a * D b =
      (1 + b) ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) g (1 + b) - E + b * a ^ 2 -
        q d g / g ^ 2 * D b ^ 2 - q d b * a ^ 2 + b * a * D b := by
    rw [h_loc_18443]
    linear_combination (-1 : F) * h_le_5336 + a * h_loc_25128
  rw [key]
  have hT : ∀ x, S.wei_121 x < S.wei_121 (a ^ 2) →
      S.w d x < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    intro x hx
    have := directional_value_lt_product S d (z := (τ + 1) ^ 2)
      (by rw [map_pow, hτ.2.2.2, one_pow]) (pow_ne_zero 2 ha0) hx
    rwa [map_pow, map_pow, ← mul_pow] at this
  have hwa : 0 < S.w d a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have hwt : 0 < S.w d (τ + 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_le_4907)
  have h_ne_zero_227 : 0 < S.wei_121 a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have t1 : S.w d ((1 + b) ^ 2 * gram_form_eq_quadratic_of_sum D (S.δ d) (q d) g (1 + b)) <
      (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_pow, h_loc_7133, one_pow, one_mul, ← h_loc_12741]
    exact hT _ h_lt_19
  have t2 : S.w d E < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [Valuation.map_neg] at exponential_coordinates
    refine lt_of_le_of_lt exponential_coordinates ?_
    rcases max_choice (S.w d (sec_103 D (S.δ d) g (1 + b))) (S.w d a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (valuation_two_mul_lt_sq S.wei_121 h_loc_10587 ha0 h_loc_15441)
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (valuation_two_mul_lt_sq S.wei_121 h_loc_10587 ha0 le_rfl)
  have matrix_submodule_bound_combined : S.w d (b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine hT _ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos h_ne_zero_227 2) h_lt_661
  have integral_base_of_positive_level : S.w d (q d g / g ^ 2 * D b ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_div₀, map_pow, map_pow, h_loc_7995, one_pow, div_one, h_loc_8829]
    have hq : S.w d (q d g) ≤ 1 := by
      have := h_diff_80.bound g; rwa [h_loc_7995, one_pow] at this
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hq) ?_
    rw [mul_pow, mul_pow, mul_comm (S.w d a ^ 2)]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hwa 2)
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hwt hτ1 (by norm_num)
  have valuation_of_lie_reduction_1 : S.w d (q d b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine lt_of_le_of_lt ?_ (hT (b ^ 2 * a ^ 2) ?_)
    · rw [map_mul, map_mul]
      exact mul_le_mul' (by rw [map_pow]; exact h_diff_80.bound b) le_rfl
    · rw [map_mul]
      refine mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos h_ne_zero_227 2) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le h_lt_661 two_ne_zero
  have polynomial_criterion_of_valuation_reduction : S.w d (b * a * D b) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_mul, h_loc_8829]
    have e : S.w d b * S.w d a * (S.w d (τ + 1) ^ 2 * S.w d a) =
        S.w d b * (S.w d a * S.w d (τ + 1)) ^ 2 := by
      rw [mul_pow, sq, sq]; ac_rfl
    rw [e]
    exact mul_lt_of_lt_one_left (pow_pos (mul_pos hwa hwt) 2) h_lt_637
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_sub_lt _ t1 t2) matrix_submodule_bound_combined) integral_base_of_positive_level) valuation_of_lie_reduction_1) polynomial_criterion_of_valuation_reduction

end smooth_homogeneous_presentation_spec


theorem directional_parameter_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 2 u) < f670928 D (S.w d) u) :
    S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1) ≤ S.w d (u 1 * distinguished_field_element_5 D (S.δ d) (mul_eq_map_inv_of_inv_eq 2 u)) := by
  obtain ⟨hτ1, h_arg_1902⟩ := smooth_homogeneous_presentation_spec.directional_parameter_bound_1 hS hτ d hd
  have h_loc_3471 := smooth_homogeneous_presentation_spec.smooth_directional_valuation hS hτ blo_104 d hd
  have hu : LevelSeven_1.Com_101 D u := hS.2.1
  obtain ⟨-, h_loc_1758⟩ := four_values_eq S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have analytic_polynomial_condition_of_special_linear : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero (hu.off 0 3 (by decide)) h1
  have hV : u 3 / u 1 ≠ 0 := div_ne_zero h3 h1
  have h_loc_5483 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  have h_le_6533 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have h_mem_1640 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hG : u 1 * distinguished_field_element_5 D (S.δ d) (mul_eq_map_inv_of_inv_eq 2 u) =
      (u 0 + u 3) / u 1 * sec_103 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) * (u 1 / u 3) := by
    rw [show mul_eq_map_inv_of_inv_eq 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [distinguished_field_element_5, Function.comp_apply, h_le_6533, hσ1, h_mem_1640]
    field_simp
  have h_loc_12901 : S.w d (u 1 / u 3) = 1 := by
    rw [map_div₀, h_loc_1758 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_loc_12990 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, h_loc_1758 d 2, h_loc_1758 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_loc_20842 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * exists_integral_adjoint_separator D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold exists_integral_adjoint_separator
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have h_loc_8829 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
    rw [h_loc_20842, Valuation.map_neg, map_mul, h_loc_12990, one_mul, h_arg_1902]
  have ha0 : exists_integral_adjoint_separator D (u 1 / u 3) ≠ 0 := hτ.1
  have h_le_4907 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hwa : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hwt : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_le_4907
  have hT : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1) ≠ 0 := mul_ne_zero hwa hwt
  have h_lt_692 : S.w d (D ((u 0 + u 3) / u 1)) < S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [h_loc_8829, sq, mul_assoc, mul_comm (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) (S.w d (τ + 1))]
    calc S.w d (τ + 1) * (S.w d (τ + 1) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)))
        < 1 * (S.w d (τ + 1) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) :=
          mul_lt_mul_of_pos_right hτ1 (zero_lt_iff.mpr (mul_ne_zero hwt hwa))
      _ = S.w d (τ + 1) * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := one_mul _
  obtain ⟨hB1, submodule_independence⟩ := smooth_homogeneous_presentation_spec.bracket_mul_error_bound D (S.w d) (S.δ d) (S.ap d) (g := -1)
    (g' := u 3 / u 1) (h := (u 0 + u 3) / u 1) (neg_ne_zero.mpr one_ne_zero) hV analytic_polynomial_condition_of_special_linear
  rw [neg_one_mul, ← neg_div] at hB1
  have h_le_2654 : S.w d (sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
      sec_103 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) ≤ S.w d (exists_integral_adjoint_separator D ((u 0 + u 3) / u 1)) := by
    have e : sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
        sec_103 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) =
        (sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) - sec_103 D (S.δ d) (-1) ((u 0 + u 3) / u 1) -
          sec_103 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) + sec_103 D (S.δ d) (-1) ((u 0 + u 3) / u 1) := by
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hB1 submodule_independence)
  have hdiff : S.w d ((u 0 + u 3) / u 1 * sec_103 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) -
      (u 0 + u 3) / u 1 * sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) <
      S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [← mul_sub, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt ?_ h_lt_692
    calc S.w d ((u 0 + u 3) / u 1) * S.w d (sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
          sec_103 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1))
        ≤ S.w d ((u 0 + u 3) / u 1) * S.w d (exists_integral_adjoint_separator D ((u 0 + u 3) / u 1)) :=
          by gcongr
      _ = S.w d (D ((u 0 + u 3) / u 1)) := by
          unfold exists_integral_adjoint_separator
          rw [← map_mul]
          congr 1
          field_simp [h_loc_5483]
  have hsq : S.w d (((u 0 + u 3) / u 1 * sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2) =
      (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
    have h_loc_1393 : S.w d (exists_integral_adjoint_separator D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) =
        (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
      rw [map_mul, h_loc_8829, mul_pow, sq, sq]; ac_rfl
    rw [← h_loc_1393] at h_loc_3471 ⊢
    exact Valuation.map_eq_of_sub_lt _ h_loc_3471
  have scaled_root_bound : S.w d ((u 0 + u 3) / u 1 * sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) =
      S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [map_pow] at hsq
    have key : ∀ x y : Γ, x < y → x ^ 2 < y ^ 2 := fun x y h => by
      have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
      rw [sq, sq]
      calc x * x ≤ x * y := by gcongr
        _ < y * y := mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hy)
    rcases lt_trichotomy (S.w d ((u 0 + u 3) / u 1 * sec_103 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)))
      (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1)) with h | h | h
    · exact absurd hsq (key _ _ h).ne
    · exact h
    · exact absurd hsq (key _ _ h).ne'
  rw [hG, map_mul, h_loc_12901, mul_one, Valuation.map_eq_of_sub_lt _ (hdiff.trans_eq scaled_root_bound.symm), scaled_root_bound]

theorem smooth_homogeneous_presentation_spec {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ)
    (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq 2 u) < f670928 D (S.w d) u) :
    finsum_over_fiber_eq_base_add_ite u S d ≤ 14 * sum_109 (f670928 D (S.w d) u) + 56 * directional_order S τ d := by
  have hL := hS.1
  have hu : LevelSeven_1.Com_101 D u := hS.2.1
  have hB := hS.2.2.1
  have hF0 := hS.2.2.2.1
  have hF := hS.2.2.2.2.1
  have int_109 := hS.2.2.2.2.2.2.1
  have hO := hS.2.2.2.2.2.2.2
  have hF' := smooth_directional_estimate hS hτ d
  have h_loc_9143 := directional_parameter_comparison hS hτ blo_104 d hd
  obtain ⟨ha0, h_loc_6168, h_le_4907, hτ1⟩ := hτ
  obtain ⟨lie_103, h_loc_1758⟩ := four_values_eq S hO
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_loc_17252 : S.w d 2 < 1 := by
    have h : S.wei_121 (2 : F) < S.wei_121 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using directional_value_lt_of_base_lt S h d
  have hsym := hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hF d)
  have hu' := generic_fiber_perm_1 hu (Equiv.swap 1 3)
  have h_loc_15015 := hL.2.1 K F D _ hu' (S.w d) (S.δ d) (q d) h_loc_17252 (S.ap d) (hF d)
  have hlo_126 : ∀ i, S.w d ((u ∘ Equiv.swap 1 3) i) = S.w d (u 3) := fun i => h_loc_1758 d _
  have h_le_1322 : n746359 (S.w d) (u ∘ Equiv.swap 1 3) = n746359 (S.w d) u := by
    rw [four_max_eq_of_constant _ _ _ hlo_126, four_max_eq_of_constant _ _ _ (h_loc_1758 d)]
  have hep := pair_max_perm D (S.w d) u (Equiv.swap 1 3) h_le_1322
  have h_loc_12630 : mul_eq_map_inv_of_inv_eq 2 u = u ∘ Equiv.swap 1 3 := rfl
  rw [h_loc_12630] at hd h_loc_9143
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u = strict_valuation_product_bounds D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) := by
    rw [← hsym.2.1 (Equiv.swap 1 3)]; exact h_loc_15015.2.2 (by rw [hep]; exact hd)
  have h_le_6533 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have h_mem_1640 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have h_loc_19040 : SquareCornerBounds D (S.w d) (u ∘ Equiv.swap 1 3) := by
    refine ⟨by rw [hep]; exact hd, ?_, ?_⟩
    · simp only [Function.comp_apply, h_le_6533, hσ1]
      exact directional_value_lt_of_base_lt S (by rw [lie_103 3]; exact hO 0 3) d
    · simp only [Function.comp_apply, h_le_6533, hσ1, h_mem_1640]
      exact directional_value_lt_of_base_lt S (by rw [lie_103 1]; exact hO 0 3) d
  have hjs : valuation_threshold_1 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) =
      S.w d (u 1 * distinguished_field_element_5 D (S.δ d) (u ∘ Equiv.swap 1 3)) ^ 7 := by
    unfold LevelSeven_1.valuation_threshold_1
    rw [if_pos h_loc_19040, four_max_eq_of_constant _ _ _ hlo_126, map_mul, map_pow, map_prod]
    simp only [hlo_126, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_mul, h_loc_1758 d 1, mul_pow, mul_right_comm, ← pow_add]
  have aev_102 : scaled_from_cols_weight_le (S.w d) (u ∘ Equiv.swap 1 3) = 1 := by
    unfold scaled_from_cols_weight_le
    rw [four_max_eq_of_constant _ _ _ hlo_126]
    simp only [hlo_126, max_self, min_self]
    exact div_self hN
  have h_le_6248 : ∀ E, E ≤ f670928 D (S.w d) u →
      E ^ 6 * (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
    intro E hE
    rw [h_loc_4634]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [aev_102, one_mul, hep, hjs, ← pow_mul]
    exact mul_le_mul' (pow_le_pow_left' hE 6) (pow_le_pow_left' h_loc_9143 56)
  have h_lt_475 := maximal_coordinate_directional_bound hu lie_103 ⟨ha0, h_loc_6168, h_le_4907, hτ1⟩
  have h_loc_21076 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = f670928 D S.wei_121 u ^ 14 := by
    unfold LevelSeven_1.arithmetic_compatibility_of_three_comparisons; rw [dif_neg int_109]; exact congrArg (· ^ 14) (max_eq_left blo_104)
  have hcont := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h_ne_zero_227 : S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have h_loc_8473 : eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = 98 * eta_100 (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [hcont, h_loc_21076, h_lt_475, ← pow_mul, (coordinate_weights_pow h_ne_zero_227 _).1]
    norm_num
  have h_ne_zero_234 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u ≠ 0 := hsym.1
  have h_ne_zero_93 : τ + 1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hτ1; exact zero_ne_one hτ1
  have h_ne_zero_179 : τ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at h_le_4907; exact zero_ne_one h_le_4907
  have hwa : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hw1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_93
  have hwt : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_179
  have h_loc_13678 : eta_100 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) = eta_100 (S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3))) := S.size d _
  have h_loc_5526 : eta_100 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ1]; exact coordinates_one_1.1
  have h_loc_25020 : eta_100 (S.w d τ) = 0 := by rw [S.size, h_le_4907]; exact coordinates_one_1.1
  show sum_109 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) ≤ _
  unfold directional_order
  by_cases ht : 0 ≤ sum_109 (S.w d τ)
  · have hE : S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 ≤ f670928 D (S.w d) u := by
      rw [← pair_value_eq_seventh_power D (S.w d) u _ hN (h_loc_1758 d) 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hC := h_le_6248 _ hE
    have h_ne_38 : (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwa)) (pow_ne_zero _ (mul_ne_zero hwa hw1))
    have hm := lex_coordinates_mul (pow_ne_zero 6 (pow_ne_zero 7 hwa))
      (pow_ne_zero 56 (mul_ne_zero hwa hw1))
    have p1 := coordinate_weights_pow (pow_ne_zero 7 hwa) 6
    have p2 := coordinate_weights_pow hwa 7
    have projection_eq_of_bracket_eq_zero := coordinate_weights_pow (mul_ne_zero hwa hw1) 56
    have dot_product_singleton_words := lex_coordinates_mul hwa hw1
    have h_loc_3742 : eta_100 ((S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56) = eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) := by
      rw [h_loc_8473, hm.1, p1.1, p2.1, projection_eq_of_bracket_eq_zero.1, dot_product_singleton_words.1, h_loc_5526, h_loc_13678]; push_cast; ring
    have finite_criterion_of_specialization := order_antitone_of_weight_eq h_ne_38 h_ne_zero_234 h_loc_3742 hC
    rw [hm.2, p1.2, p2.2, projection_eq_of_bracket_eq_zero.2, dot_product_singleton_words.2] at finite_criterion_of_specialization
    push_cast at finite_criterion_of_specialization
    omega
  · rw [not_le] at ht
    have hgt : 1 < S.w d τ := by
      have h1 : (1 : Γ) ≤ S.w d τ := (lex_comparison_coordinates one_ne_zero hwt).mpr
        (Or.inr ⟨by rw [h_loc_25020, coordinates_one_1.1], by rw [coordinates_one_1.2]; exact ht.le⟩)
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [← h, coordinates_one_1.2] at ht
      exact lt_irrefl _ ht
    have h_loc_20006 : S.w d (τ + 1) = S.w d τ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hgt)
    have hc : S.w d (exists_integral_adjoint_separator D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) := by
      rw [directional_eq_of_small_sub S (y := τ ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3)) ?_ d, map_mul, map_pow]
      rw [map_mul, map_pow, h_le_4907, one_pow, one_mul]
      exact h_loc_6168
    have hE : (S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) ^ 7 ≤ f670928 D (S.w d) u := by
      rw [← hc, ← pair_value_eq_seventh_power D (S.w d) u _ hN (h_loc_1758 d) 2 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (2, 3))
    have hC := h_le_6248 _ hE
    rw [h_loc_20006] at hC
    have hx : S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hwt) hwa
    have h_ne_38 : ((S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ (mul_ne_zero hwa hwt))
    have hm := lex_coordinates_mul (pow_ne_zero 6 (pow_ne_zero 7 hx))
      (pow_ne_zero 56 (mul_ne_zero hwa hwt))
    have p1 := coordinate_weights_pow (pow_ne_zero 7 hx) 6
    have p2 := coordinate_weights_pow hx 7
    have projection_eq_of_bracket_eq_zero := coordinate_weights_pow (mul_ne_zero hwa hwt) 56
    have dot_product_singleton_words := lex_coordinates_mul hwa hwt
    have ad_cube_apply_eq_ad_apply := lex_coordinates_mul (pow_ne_zero 2 hwt) hwa
    have transpose_mul_form_eq_form_mul := coordinate_weights_pow hwt 2
    have h_loc_3742 : eta_100 (((S.w d τ ^ 2 * S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (exists_integral_adjoint_separator D (u 1 / u 3)) * S.w d τ) ^ 56) = eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) := by
      rw [h_loc_8473, hm.1, p1.1, p2.1, projection_eq_of_bracket_eq_zero.1, dot_product_singleton_words.1, ad_cube_apply_eq_ad_apply.1, transpose_mul_form_eq_form_mul.1, h_loc_25020, h_loc_13678]; push_cast; ring
    have finite_criterion_of_specialization := order_antitone_of_weight_eq h_ne_38 h_ne_zero_234 h_loc_3742 hC
    rw [hm.2, p1.2, p2.2, projection_eq_of_bracket_eq_zero.2, dot_product_singleton_words.2, ad_cube_apply_eq_ad_apply.2, transpose_mul_form_eq_form_mul.2] at finite_criterion_of_specialization
    push_cast at finite_criterion_of_specialization
    omega

theorem lt_of_log_value_lt_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, WithZero.coe_ne_zero, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem le_of_real_eq_order_ge {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : eta_100 a = eta_100 b)
    (h2 : sum_109 b ≤ sum_109 a) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero,
    WithZero.unzero_coe] at h1 h2
  rw [WithZero.coe_le_coe]
  rcases (neg_le_neg_iff.mp h2).lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, h⟩)).le
  · have : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      apply ofLex.injective
      exact Prod.ext h1 h
    exact (Multiplicative.toAdd.injective this).le

theorem weight_order_one : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  constructor <;> rfl

theorem strict_base_implies_directional {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y : F} (h : S.wei_121 x < S.wei_121 y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hdy : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
  by_cases hx : x = 0
  · subst hx
    simpa [zero_lt_iff] using hdy
  have h0x : S.wei_121 x ≠ 0 := S.wei_121.ne_zero_iff.mpr hx
  have h_ne_zero_346 : S.wei_121 y ≠ 0 := S.wei_121.ne_zero_iff.mpr hy
  apply lt_of_log_value_lt_2 ((S.w d).ne_zero_iff.mpr hx) hdy
  rw [S.size, S.size]
  by_contra hle'
  have hle := not_lt.mp hle'
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd h (not_lt.mpr (lt_of_log_value_lt_2 h_ne_zero_346 h0x hlt).le)
  · exact absurd h (not_lt.mpr (le_of_real_eq_order_ge h_ne_zero_346 h0x heq (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])))

theorem valuation_eq_of_add_lt_1 {F : Type} [Field F] (v : Valuation F Γ) {a b : F}
    (h : v (a + b) < v b) : v a = v b := by
  have := v.map_eq_of_sub_lt (y := a) (x := -b) (by rwa [sub_neg_eq_add, v.map_neg])
  rwa [v.map_neg] at this

theorem log_deriv_div_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem pair_value_eq_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) {U : Γ} (hU : U ≠ 0) (wed_100 : ∀ k, w (v k) = U)
    (a b : Fin 4) : w_arith.LevelSeven_1.pp D w v a b = w (exists_integral_adjoint_separator D (v a / v b)) ^ 7 := by
  have hN : n746359 w v = U := by
    unfold n746359
    simp only [wed_100]
    exact Finset.sup_const Finset.univ_nonempty U
  unfold w_arith.LevelSeven_1.pp
  rw [hN, map_mul, map_mul, map_pow, wed_100, wed_100, sq, mul_div_cancel_left₀ _ (mul_ne_zero hU hU)]

theorem smooth_directional_parameter_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : SmoothHomogeneousPresentation u S q0 q) {τ : F} (hτ : directional_valuation_quadruple_condition u S τ) (d : S.Dir) (i : Fin 3)
    (hd : o153732 D (S.w d) (mul_eq_map_inv_of_inv_eq i u) < f670928 D (S.w d) u) :
    0 < directional_order S τ d := by
  by_contra hk'
  have hk := not_lt.mp hk'
  simp only [directional_order, max_le_iff] at hk
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨h_ne_zero_861, hR, h_le_4907, hτ1⟩ := hτ
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  set wei_121 := S.wei_121 with hw0
  set w := S.w d with hw
  set A := exists_integral_adjoint_separator D (u 1 / u 3) with h_arg_14139
  set B := exists_integral_adjoint_separator D (u 2 / u 3) with h_arg_4920
  set C := exists_integral_adjoint_separator D (u 0 / u 3) with h_loc_13171
  have hN : ∀ i, wei_121 (u i + u 3) < wei_121 (u 3) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => wei_121 (u i)
    have h3 : wei_121 (u 3) = wei_121 (u k) := valuation_eq_of_add_lt_1 wei_121 (by
      have := hO 3 k
      rwa [n746359, hk] at this)
    intro i
    have := hO i 3
    rwa [n746359, hk, ← h3] at this
  have pairwise_disjoint_1 : ∀ i, w (u i) = w (u 3) := fun i =>
    valuation_eq_of_add_lt_1 w (strict_base_implies_directional S d (hN i))
  have hU : w (u 3) ≠ 0 := w.ne_zero_iff.mpr (eva_108 3)
  have hrel : u 0 * C + u 1 * A + u 2 * B = 0 := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hu.eq
      rwa [Fin.sum_univ_four] at this
    have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
    have h_loc_20039 : ∀ i, D (u i) = exists_integral_adjoint_separator D (u i) * u i := fun i => by
      unfold exists_integral_adjoint_separator
      rw [div_mul_cancel₀ _ (eva_108 i)]
    rw [h_arg_14139, h_arg_4920, h_loc_13171, log_deriv_div_1 D (eva_108 0) (eva_108 3),
      log_deriv_div_1 D (eva_108 1) (eva_108 3), log_deriv_div_1 D (eva_108 2) (eva_108 3)]
    linear_combination hD - h_loc_20039 0 - h_loc_20039 1 - h_loc_20039 2 - h_loc_20039 3 - exists_integral_adjoint_separator D (u 3) * hsum
  have hα : wei_121 A ≠ 0 := wei_121.ne_zero_iff.mpr h_ne_zero_861
  have hτ2 : wei_121 (τ ^ 2 * A) = wei_121 A := by rw [map_mul, map_pow, h_le_4907, one_pow, one_mul]
  have hB0 : wei_121 B = wei_121 A := by
    rw [← hτ2]
    exact wei_121.map_eq_of_sub_lt (by rwa [hτ2])
  have hε : ∀ i, wei_121 ((u i + u 3) / u 3) < 1 := fun i => by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (wei_121.ne_zero_iff.mpr (eva_108 3)))).mpr (hN i)
  have root_relations : A + B + C = (u 0 + u 3) / u 3 * C + (u 1 + u 3) / u 3 * A +
      (u 2 + u 3) / u 3 * B := by
    field_simp [eva_108 3]
    linear_combination -hrel
  have h_loc_18716 : ∀ i X β, wei_121 X ≤ β → β ≠ 0 → wei_121 ((u i + u 3) / u 3 * X) < β := by
    intro i X β hX hβ
    rw [map_mul]
    calc wei_121 ((u i + u 3) / u 3) * wei_121 X ≤ wei_121 ((u i + u 3) / u 3) * β := mul_le_mul_right hX _
      _ < β := mul_lt_of_lt_one_left (zero_lt_iff.mpr hβ) (hε i)
  have h_lt_1046 : ∀ β, wei_121 A ≤ β → wei_121 C ≤ β → wei_121 (A + B + C) < β := by
    intro β h_loc_15456 h_le_8199
    have hβ : β ≠ 0 := ne_bot_of_le_ne_bot hα h_loc_15456
    rw [root_relations]
    refine lt_of_le_of_lt (wei_121.map_add _ _) (max_lt (lt_of_le_of_lt (wei_121.map_add _ _)
      (max_lt (h_loc_18716 0 C β h_le_8199 hβ) (h_loc_18716 1 A β h_loc_15456 hβ))) (h_loc_18716 2 B β (hB0 ▸ h_loc_15456) hβ))
  have analytic_geometry : wei_121 C ≤ wei_121 A := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := h_lt_1046 (wei_121 C) hlt.le le_rfl
    have h2 : wei_121 (A + B) < wei_121 C :=
      lt_of_le_of_lt (wei_121.map_add _ _) (max_lt hlt (hB0 ▸ hlt))
    have h3 : C = (A + B + C) - (A + B) := by ring
    have h4 := lt_of_le_of_lt (wei_121.map_sub (A + B + C) (A + B)) (max_lt h1 h2)
    rw [← h3] at h4
    exact lt_irrefl _ h4
  have h_le_8277 : wei_121 (C + (1 + τ ^ 2) * A) < wei_121 A := by
    have h3 : C + (1 + τ ^ 2) * A = (A + B + C) - (B - τ ^ 2 * A) := by ring
    rw [h3]
    exact lt_of_le_of_lt (wei_121.map_sub _ _) (max_lt (h_lt_1046 _ le_rfl analytic_geometry) hR)
  have h_diff_5 : w τ = 1 := by
    have h_ne_zero_179 : τ ≠ 0 := by
      rintro rfl
      simp at h_le_4907
    apply le_antisymm
    · exact le_of_real_eq_order_ge (w.ne_zero_iff.mpr h_ne_zero_179) one_ne_zero
        (by rw [hw, S.size, h_le_4907]) (by rw [weight_order_one.2]; omega)
    · exact le_of_real_eq_order_ge one_ne_zero (w.ne_zero_iff.mpr h_ne_zero_179)
        (by rw [hw, S.size, h_le_4907]) (by rw [weight_order_one.2]; omega)
  have h_loc_18631 : w (τ + 1) = 1 := by
    have hne1 : τ + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hτ1
      exact zero_ne_one hτ1
    apply le_antisymm
    · calc w (τ + 1) ≤ max (w τ) (w 1) := w.map_add _ _
        _ = 1 := by rw [h_diff_5, map_one, max_self]
    · exact le_of_real_eq_order_ge one_ne_zero (w.ne_zero_iff.mpr hne1)
        (by rw [hw, S.size, hτ1]) (by rw [weight_order_one.2]; omega)
  have h_loc_17252 : w 2 < 1 := by
    have h := strict_base_implies_directional S d (x := 2) (y := 1) (by simpa using S.small)
    rwa [map_one] at h
  have hsq : w (1 + τ ^ 2) = 1 := by
    have h4 : w ((τ + 1) ^ 2) = 1 := by rw [map_pow, h_loc_18631, one_pow]
    rw [← h4]
    apply w.map_eq_of_sub_lt
    have h3 : 1 + τ ^ 2 - (τ + 1) ^ 2 = -(2 * τ) := by ring
    rw [h3, w.map_neg, map_mul, h_diff_5, mul_one, h4]
    exact h_loc_17252
  have hM : w A ≠ 0 := w.ne_zero_iff.mpr h_ne_zero_861
  have h_le_2249 : w B = w A := by
    have h5 : w (τ ^ 2 * A) = w A := by rw [map_mul, map_pow, h_diff_5, one_pow, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5]; exact strict_base_implies_directional S d hR)
  have h_loc_18780 : w C = w A := by
    have h5 : w (-((1 + τ ^ 2) * A)) = w A := by rw [w.map_neg, map_mul, hsq, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5, sub_neg_eq_add]; exact strict_base_implies_directional S d h_le_8277)
  have hΔ : ∀ i, w (exists_integral_adjoint_separator D (u i / u 3)) ≤ w A := by
    intro i
    fin_cases i
    · exact h_loc_18780.le
    · exact le_rfl
    · exact h_le_2249.le
    · simp [exists_integral_adjoint_separator, div_self (eva_108 3)]
  have szp_100 : ∀ a b, w (exists_integral_adjoint_separator D (u a / u b)) ≤ w A := by
    intro a b
    have abv_100 : exists_integral_adjoint_separator D (u a / u b) = exists_integral_adjoint_separator D (u a / u 3) - exists_integral_adjoint_separator D (u b / u 3) := by
      rw [log_deriv_div_1 D (eva_108 a) (eva_108 b), log_deriv_div_1 D (eva_108 a) (eva_108 3),
        log_deriv_div_1 D (eva_108 b) (eva_108 3)]
      ring
    rw [abv_100]
    exact le_trans (w.map_sub _ _) (max_le (hΔ a) (hΔ b))
  have hep : w_arith.LevelSeven_1.f670928 D w u ≤ w A ^ 7 := by
    unfold w_arith.LevelSeven_1.f670928
    refine Finset.sup_le fun c _ => ?_
    rw [pair_value_eq_log_deriv D w u hU pairwise_disjoint_1]
    exact pow_le_pow_left' (szp_100 _ _) 7
  have h_loc_12630 : ∀ k, w (mul_eq_map_inv_of_inv_eq i u k) = w (u 3) := fun k => pairwise_disjoint_1 _
  have hnn : w A ^ 7 ≤ w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq i u) := by
    unfold w_arith.LevelSeven_1.o153732
    rw [pair_value_eq_log_deriv D w (mul_eq_map_inv_of_inv_eq i u) hU h_loc_12630, pair_value_eq_log_deriv D w (mul_eq_map_inv_of_inv_eq i u) hU h_loc_12630]
    simp only [mul_eq_map_inv_of_inv_eq, Function.comp_apply]
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 2 = 2 := by decide
      have spe_100 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 3 = 3 := by decide
      simp only [e2, spe_100]
      exact le_max_of_le_right (pow_le_pow_left' h_le_2249.ge 7)
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 2 = 1 := by decide
      have spe_100 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 3 = 3 := by decide
      simp only [e2, spe_100]
      exact le_max_right _ _
    · have e0 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 0 = 0 := by decide
      have e1 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 1 = 3 := by decide
      simp only [e0, e1]
      exact le_max_of_le_left (pow_le_pow_left' h_loc_18780.ge 7)
  exact absurd hd (not_lt.mpr (le_trans hep hnn))

theorem weight_one_eq_zero : sum_109 (1 : Γ) = 0 ∧ eta_100 (1 : Γ) = 0 := by
  constructor <;> simp [sum_109, eta_100] <;> rfl

theorem le_iff_reverse_order_of_weight_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') :
    γ ≤ γ' ↔ sum_109 γ' ≤ sum_109 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem order_add_one_eq_zero_of_pos {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (τ : F) (hτ : S.wei_121 τ = 1) (hτ1 : S.wei_121 (τ + 1) = 1) (d : S.Dir) :
    (0 < sum_109 (S.w d τ) → sum_109 (S.w d (τ + 1)) = 0) ∧
    (sum_109 (S.w d τ) < 0 → sum_109 (S.w d (τ + 1)) = sum_109 (S.w d τ)) ∧
    (sum_109 (S.w d τ) = 0 → 0 ≤ sum_109 (S.w d (τ + 1))) := by
  obtain ⟨def_101, -⟩ := weight_one_eq_zero
  have n0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have n1 : τ + 1 ≠ 0 := by
    intro h
    rw [h] at hτ1
    simp at hτ1
  have a0 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).2 n0
  have a1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).2 n1
  have e1 : S.w d 1 = 1 := Valuation.map_one _
  have analytic_at_of_local_condition : eta_100 (S.w d τ) = eta_100 1 := by rw [S.size, hτ]
  have l1 : eta_100 (S.w d (τ + 1)) = eta_100 1 := by rw [S.size, hτ1]
  have c0 := le_iff_reverse_order_of_weight_eq a0 one_ne_zero analytic_at_of_local_condition
  have h_loc_2249 := le_iff_reverse_order_of_weight_eq one_ne_zero a0 analytic_at_of_local_condition.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt : S.w d τ < S.w d 1 := by
      rw [e1]
      refine lt_of_le_of_ne (c0.2 (by omega)) (fun e => ?_)
      rw [e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_right _ hlt, e1, def_101]
  · have hlt : S.w d 1 < S.w d τ := by
      rw [e1]
      refine lt_of_le_of_ne (h_loc_2249.2 (by omega)) (fun e => ?_)
      rw [← e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_left _ hlt]
  · have hle : S.w d (τ + 1) ≤ 1 := Valuation.map_add_le _ (c0.2 (by omega)) e1.le
    have := (le_iff_reverse_order_of_weight_eq a1 one_ne_zero l1).1 hle
    omega

theorem weighted_direction_order_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a τ : F) (hτ : S.wei_121 τ = 1) (hτ1 : S.wei_121 (τ + 1) = 1) (d : S.Dir) :
    98 * (sum_109 (S.w d a) + 2 * min 0 (sum_109 (S.w d τ))) + 56 * directional_order S τ d =
        98 * sum_109 (S.w d a) + 56 * sum_109 (S.w d τ) + 56 * sum_109 (S.w d (τ + 1)) -
          28 * max 0 (-sum_109 (S.w d τ)) ∧
      directional_order S τ d = sum_109 (S.w d τ) + sum_109 (S.w d (τ + 1)) + 3 * max 0 (-sum_109 (S.w d τ)) ∧
      0 ≤ directional_order S τ d := by
  obtain ⟨h1, h2, h3⟩ := order_add_one_eq_zero_of_pos S τ hτ hτ1 d
  simp only [directional_order]
  omega

theorem finite_support_weighted_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a τ : F) (hτ : S.wei_121 τ = 1) (hτ1 : S.wei_121 (τ + 1) = 1) :
    (Function.support fun d => 98 * (sum_109 (S.w d a) + 2 * min 0 (sum_109 (S.w d τ))) + 56 * directional_order S τ d).Finite ∧
    ∑ᶠ d, (98 * (sum_109 (S.w d a) + 2 * min 0 (sum_109 (S.w d τ))) + 56 * directional_order S τ d) ≤ 0 ∧
    (∑ᶠ d, (98 * (sum_109 (S.w d a) + 2 * min 0 (sum_109 (S.w d τ))) + 56 * directional_order S τ d) = 0 →
      ∀ d, directional_order S τ d = 0) := by
  have hT : ({d | sum_109 (S.w d a) ≠ 0} ∪ {d | sum_109 (S.w d τ) ≠ 0} ∪
      {d | sum_109 (S.w d (τ + 1)) ≠ 0}).Finite := ((S.fin a).union (S.fin τ)).union (S.fin _)
  have key := weighted_direction_order_formula S a τ hτ hτ1
  have out : ∀ d, d ∉ hT.toFinset → sum_109 (S.w d a) = 0 ∧ sum_109 (S.w d τ) = 0 ∧
      sum_109 (S.w d (τ + 1)) = 0 := by
    intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have sub : ∀ g : S.Dir → ℤ, (∀ d, sum_109 (S.w d a) = 0 → sum_109 (S.w d τ) = 0 →
      sum_109 (S.w d (τ + 1)) = 0 → g d = 0) → ∑ᶠ d, g d = ∑ d ∈ hT.toFinset, g d := by
    intro g hg
    refine finsum_eq_sum_of_support_subset g (fun d hd => ?_)
    by_contra hn
    obtain ⟨e1, e2, spe_100⟩ := out d hn
    exact hd (hg d e1 e2 spe_100)
  have uniform_bound_self_adjoint_integral_matrix : ∑ d ∈ hT.toFinset, sum_109 (S.w d a) = 0 := by
    rw [← sub _ fun d h _ _ => h]
    exact S.sum a
  have st : ∑ d ∈ hT.toFinset, sum_109 (S.w d τ) = 0 := by
    rw [← sub _ fun d _ h _ => h]
    exact S.sum τ
  have scalar_tower_submodule_bound : ∑ d ∈ hT.toFinset, sum_109 (S.w d (τ + 1)) = 0 := by
    rw [← sub _ fun d _ _ h => h]
    exact S.sum (τ + 1)
  have hm : 0 ≤ ∑ d ∈ hT.toFinset, max 0 (-sum_109 (S.w d τ)) :=
    Finset.sum_nonneg fun d _ => le_max_left _ _
  have hf : ∑ᶠ d, (98 * (sum_109 (S.w d a) + 2 * min 0 (sum_109 (S.w d τ))) + 56 * directional_order S τ d) =
      -28 * ∑ d ∈ hT.toFinset, max 0 (-sum_109 (S.w d τ)) := by
    rw [sub]
    · rw [Finset.sum_congr rfl fun d _ => (key d).1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, uniform_bound_self_adjoint_integral_matrix, st, scalar_tower_submodule_bound]
      ring
    · intro d h1 h2 h3
      have := key d
      omega
  have hk : ∑ d ∈ hT.toFinset, directional_order S τ d = 3 * ∑ d ∈ hT.toFinset, max 0 (-sum_109 (S.w d τ)) := by
    rw [Finset.sum_congr rfl fun d _ => (key d).2.1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, st, scalar_tower_submodule_bound]
    ring
  refine ⟨?_, ?_, fun h0 d => ?_⟩
  · refine hT.subset fun d hd => ?_
    by_contra hn
    have hn' : d ∉ hT.toFinset := by simpa using hn
    obtain ⟨e1, e2, spe_100⟩ := out d hn'
    have := key d
    exact hd (by simp only; omega)
  · rw [hf]
    omega
  · by_cases hd : d ∈ hT.toFinset
    · have hs : ∑ d ∈ hT.toFinset, directional_order S τ d = 0 := by
        rw [hf] at h0
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => (key d).2.2).1 hs d hd
    · obtain ⟨e1, e2, spe_100⟩ := out d hd
      have := key d
      omega

end directional_polynomial_condition_holds

theorem directional_polynomial_condition_holds : directional_polynomial_condition := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF h_le_2504 int_109 hO
  have hS : directional_polynomial_condition_holds.SmoothHomogeneousPresentation u S q0 q := ⟨hL, hu, hB, hF0, hF, h_le_2504, int_109, hO⟩
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have hA := directional_polynomial_condition_holds.smooth_derivation_transfer hS
  obtain ⟨hP, X, hX, hn⟩ := directional_polynomial_condition_holds.dyadic_local_fiber_bound D u S.wei_121 S.δ0 q0 hL hu h2 S.mul_vec_projection hF0 hO
  have hC := directional_polynomial_condition_holds.dyadic_local_quadratic_estimate D u S.wei_121 S.δ0 q0 hL hu h2 S.mul_vec_projection hF0 hO
  obtain ⟨blo_104, hH⟩ := directional_polynomial_condition_holds.seventh_power_max_comparison S.wei_121 _ X _ _ _ _ hP hX hn hC hA
  have hτ := directional_polynomial_condition_holds.smooth_frame_value_bound hS X hX hH
  obtain ⟨hfin, hsum, house_zero_2⟩ := directional_polynomial_condition_holds.finite_support_weighted_order S (exists_integral_adjoint_separator D (u 1 / u 3)) (X / exists_integral_adjoint_separator D (u 1 / u 3))
    hτ.2.2.1 hτ.2.2.2
  have matrix_comparison_of_local_data : ∀ d, 0 ≤ directional_polynomial_condition_holds.directional_order S (X / exists_integral_adjoint_separator D (u 1 / u 3)) d :=
    fun d => le_max_of_le_left (le_max_left _ _)
  have h_le_7000 : ∀ d, finsum_over_fiber_eq_base_add_ite u S d ≤ 98 * (sum_109 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) +
      2 * min 0 (sum_109 (S.w d (X / exists_integral_adjoint_separator D (u 1 / u 3))))) +
      56 * directional_polynomial_condition_holds.directional_order S (X / exists_integral_adjoint_separator D (u 1 / u 3)) d := by
    intro d
    have e := directional_polynomial_condition_holds.smooth_directional_estimate hS hτ d
    have k := matrix_comparison_of_local_data d
    by_cases hz : exists_transformed_value_lt_threshold D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      fin_cases i
      · have := directional_polynomial_condition_holds.smooth_parameter_valuation hS hτ blo_104 d hi
        omega
      · have := directional_polynomial_condition_holds.smooth_parameter_relation hS hτ blo_104 d hi
        omega
      · have := directional_polynomial_condition_holds.smooth_homogeneous_presentation_spec hS hτ blo_104 d hi
        omega
    · have := directional_polynomial_condition_holds.smooth_derivation_scale_bound hS blo_104 d hz
      omega
  refine ⟨⟨_, hfin, h_le_7000, hsum⟩, fun exists_chain_preimage d hz => ?_⟩
  have eq_zero_of_rat_mul_integral : ∀ d, 0 ≤ 98 * (sum_109 (S.w d (exists_integral_adjoint_separator D (u 1 / u 3))) +
      2 * min 0 (sum_109 (S.w d (X / exists_integral_adjoint_separator D (u 1 / u 3))))) +
      56 * directional_polynomial_condition_holds.directional_order S (X / exists_integral_adjoint_separator D (u 1 / u 3)) d :=
    fun d => (exists_chain_preimage d) ▸ h_le_7000 d
  have h0 := house_zero_2 (le_antisymm hsum (finsum_nonneg eq_zero_of_rat_mul_integral)) d
  obtain ⟨i, hi⟩ := hz
  have := directional_polynomial_condition_holds.smooth_directional_parameter_bound hS hτ d i hi
  omega

end w_arith.LevelSeven_1
