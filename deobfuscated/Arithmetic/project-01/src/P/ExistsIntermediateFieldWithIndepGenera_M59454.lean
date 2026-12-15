import P.WeightedIrreducibilityBounds_M10298
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.AbsoluteValueRestriction
open Matrix
variable {ι κ : Type} {v : TorsionActionCompatibility} {k F : LevelFieldConditions} {s : Q ≃+* Q} {ρ : ℝ}
theorem valuation_le_factorial_exp_bound [Finite ι] (x : ι → Q) (i : ι) : v (x i) ≤ sum_sq_norm_inner_matrix_mul_vec_eq v x := le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i
theorem exists_intermediate_field_with_indep_generators {G : ι → Q} (h : LocalAutomorphismCompatibility k G) (i j : ι) : G i / G j ∈ k := by
  obtain ⟨y, m, c, c0, rfl⟩ := h
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ c0]
  exact div_mem (m i) (m j)
theorem derivation_height_estimate {G : Fin 2 → Q} (h : LocalAutomorphismCompatibility k G) {u : Q} (p : HomogeneousEliminationData G ![1, u]) : u ∈ k := by
  obtain ⟨c, c0, rfl⟩ := p
  simpa [c0] using exists_intermediate_field_with_indep_generators h 1 0
theorem uniform_polynomial_criterion_add {G μ : ι → Q} (m : GeneratedFunctionAlgebra k μ) : LocalAutomorphismCompatibility k G → LocalAutomorphismCompatibility k (μ * G) := fun ⟨y, h, c, c0, e⟩ => ⟨μ * y, fun i => mul_mem (m i) (h i), c, c0, by rw [e, mul_smul_comm]⟩
theorem zero_free_polydisc_mul {G : Fin 2 → Q} {u : Q} (μ : Q) : HomogeneousEliminationData G ![1, u] → HomogeneousEliminationData (![1, μ] * G) ![1, u * μ] := fun ⟨c, c0, e⟩ =>
  ⟨c, c0, by rw [e]; exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp; ring⟩)⟩
theorem specialization_of_eventually_local (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) ≤ ρ) (family_projection_1 : 0 ≤ ρ) {G : Fin 2 → Q} (h : LocalAutomorphismCompatibility k G) {i j : Fin 2} (le : v (G j) ≤ v (G i)) :
    v (G i * s (G j) - G j * s (G i)) ≤ ρ * (sum_sq_norm_inner_matrix_mul_vec_eq v G * sum_sq_norm_inner_matrix_mul_vec_eq v (s ∘ G)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul (valuation_le_factorial_exp_bound G i) (valuation_le_factorial_exp_bound (s ∘ G) i) (v.nonneg _) ((v.nonneg _).trans (valuation_le_factorial_exp_bound G i))) family_projection_1)
  by_cases z : G i = 0
  · simp [z]
  have e : G i * s (G j) - G j * s (G i) = (s (G j / G i) - G j / G i) * (G i * s (G i)) := by
    have := (map_ne_zero s).2 z
    rw [map_div₀]
    field_simp
  rw [e, map_mul, map_mul]
  exact mul_le_mul_of_nonneg_right (hs _ (exists_intermediate_field_with_indep_generators h j i) (by rw [map_div₀]; exact div_le_one_of_le₀ le (v.nonneg _))) (mul_nonneg (v.nonneg _) (v.nonneg _))
theorem nonproportional_of_distinct_unit_residues (nonarchimedean_sum_le_one_mul : IsNonarchimedean v) (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) < 1) {G G' : Fin 2 → Q} {u ζ : Q} (h : HomogeneousEliminationData G ![1, u]) (h' : HomogeneousEliminationData G' ![1, ζ * u])
    (m : ζ * u ∈ k) (u1 : v u = 1) (map_zeta_ratio_inv_action : v ζ = 1) (determinant_product_equations_of_fintype : 1 ≤ v (ζ - 1)) : G ≠ 0 ∧ s ∘ G' ≠ 0 ∧ ¬ congruent_at_prime v G (s ∘ G') := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := h'
  have tez_100 : v (ζ * u) = 1 := by rw [map_mul, u1, map_zeta_ratio_inv_action, mul_one]
  have a := hs _ m tez_100.le
  have a1 : v (s (ζ * u)) ≤ 1 := by
    have := nonarchimedean_sum_le_one_mul (s (ζ * u) - ζ * u) (ζ * u)
    rw [sub_add_cancel] at this
    exact this.trans (max_le a.le tez_100.le)
  have a2 : 1 ≤ v (s (ζ * u) - u) := not_lt.1 fun q => by
    have := nonarchimedean_sum_le_one_mul (s (ζ * u) - u) (-(s (ζ * u) - ζ * u))
    rw [v.map_neg, show s (ζ * u) - u + -(s (ζ * u) - ζ * u) = (ζ - 1) * u by ring, map_mul, u1, mul_one] at this
    exact (determinant_product_equations_of_fintype.trans this).not_gt (max_lt q a)
  refine ⟨fun z => c0 (by simpa using congrFun z 0), fun z => d0 (by simpa using congrFun z 0), fun q => (q 0 1).not_ge ?_⟩
  have n1 : sum_sq_norm_inner_matrix_mul_vec_eq v (c • ![1, u]) ≤ v c := ciSup_le (Fin.forall_fin_two.2 ⟨by simp, by simp [u1]⟩)
  have power_growth_estimate_of_le_pow : sum_sq_norm_inner_matrix_mul_vec_eq v (s ∘ (d • ![1, ζ * u])) ≤ v (s d) := ciSup_le (Fin.forall_fin_two.2 ⟨by simp, show v (s (d * (ζ * u))) ≤ _ by
    rw [map_mul s d, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) a1⟩)
  refine (mul_le_mul n1 power_growth_estimate_of_le_pow ((v.nonneg _).trans (valuation_le_factorial_exp_bound _ 0)) (v.nonneg _)).trans ?_
  show _ ≤ v (c * 1 * s (d * (ζ * u)) - c * u * s (d * 1))
  rw [show c * 1 * s (d * (ζ * u)) - c * u * s (d * 1) = c * s d * (s (ζ * u) - u) by rw [map_mul s d, mul_one d]; ring, map_mul, map_mul]
  exact le_mul_of_one_le_right (mul_nonneg (v.nonneg _) (v.nonneg _)) a2
theorem exists_adjoin_coeffs_of_valuation_cover (nonarchimedean_sum_le_one_mul : IsNonarchimedean v) {p l : ℕ} (pp : p.Prime) (pl : l.Prime) (ne : p ≠ l) (vp : v p < 1) {ζ : Q} (h : IsPrimitiveRoot ζ l) : v ζ = 1 ∧ 1 ≤ v (ζ - 1) := by
  have map_zeta_ratio_inv_action : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) pl.ne_zero).1 (by rw [← map_pow, h.pow_eq_one, map_one])
  refine ⟨map_zeta_ratio_inv_action, not_lt.1 fun q => ?_⟩
  have ad : ∀ a b c, v a < 1 → v b < 1 → c = a + b → v c < 1 := fun a b c x y e => e ▸ (nonarchimedean_sum_le_one_mul a b).trans_lt (max_lt x y)
  have h1 : ∀ n : ℕ, v (ζ ^ n - 1) < 1 ∧ v (∑ i ∈ Finset.range n, ζ ^ i - n) < 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact ⟨ad (ζ * (ζ ^ n - 1)) _ _ (by rw [map_mul, map_zeta_ratio_inv_action, one_mul]; exact ih.1) q (by ring), ad _ _ _ ih.2 ih.1 (by rw [Finset.sum_range_succ]; push_cast; ring)⟩
  have h2 := (h1 l).2
  rw [h.geom_sum_eq_zero pl.one_lt, zero_sub, v.map_neg] at h2
  have i : ∀ y, v y < 1 → ∀ a : ℤ, v (a * y) < 1 := fun y h a => by
    induction a using Int.induction_on with
    | zero => simp
    | succ n ih => exact ad _ _ _ ih h (by push_cast; ring)
    | pred n ih => exact ad _ (-y) _ ih (by rwa [v.map_neg]) (by push_cast; ring)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pp pl).2 ne)
  exact (ad _ _ 1 (i _ vp a) (i _ h2 b) (by exact_mod_cast e.symm)).ne (map_one v)
theorem exists_fiber_sum_ge_div {r n M N : ℕ} (tendsto_inv_pow_at_top_zero : 0 < r) (hN : n * (2 * M + 1) ≤ N) (j : Fin r → Fin n) (m : Fin r → ℤ) :
    r ≤ 2 * (Finset.univ.filter fun i => (M : ℤ) < |m i|).card ∨ ∃ (j₀ : Fin n) (m₀ : ℤ) (I : Finset (Fin r)), (∀ i ∈ I, j i = j₀ ∧ m i = m₀) ∧ r ≤ 2 * N * I.card := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.Icc (-M : ℤ) M) (fun b => ((Finset.univ.filter fun i => ¬ (M : ℤ) < |m i|).filter fun i => (j i, m i) = b).card)
    ⟨(j ⟨0, tendsto_inv_pow_at_top_zero⟩, 0), by simp⟩
  have h1 := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ.filter fun i => ¬ (M : ℤ) < |m i|) (f := fun i => (j i, m i)) (fun i h => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_Icc.2 (abs_le.1 (not_lt.1 (Finset.mem_filter.1 h).2))⟩) _ hb
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => (M : ℤ) < |m i|
  rw [Finset.card_product, Int.card_Icc, show ((M : ℤ) + 1 - -M).toNat = 2 * M + 1 by omega, Finset.card_fin] at h1
  rw [Finset.card_fin] at h2
  have h3 := h1.trans (Nat.mul_le_mul_left _ hN)
  refine (le_or_gt _ _).imp_right fun h => ⟨b.1, b.2, _, fun i h => Prod.ext_iff.1 (Finset.mem_filter.1 h).2, le_trans ?_ ((Nat.mul_le_mul_left 2 h3).trans_eq (by ring))⟩
  omega
theorem exists_column_choice_for_det_product {p l n r r' a M N D : ℕ} {Δ : ℝ} (pp : p.Prime) (pl : l.Prime) (ne : p ≠ l) (nonarchimedean_sum_le_one_mul : IsNonarchimedean v) (vp : v p = (p : ℝ)⁻¹)
    (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) < 1) (hF : ∀ z ∈ k, z ∈ F ∧ s z ∈ F) (d : ∀ z ∈ F, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹)
    (h_loc_6929 : ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) (mat_105 : ∃ π ∈ F, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ F, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n)
    (α β γ : Fin n → Fin r → Fin 2 → Q) (oβ : ∀ j i, LocalAutomorphismCompatibility k (β j i)) (h_arg_11932 : ∀ j i, LocalAutomorphismCompatibility k (γ j i)) {j : Fin r → Fin n} {c ζ : Fin r → Q}
    (hc : ∀ i, c i ∈ k ∧ c i ≠ 0 ∧ IsPrimitiveRoot (ζ i) l ∧ HomogeneousEliminationData (α (j i) i) ![1, c i] ∧ HomogeneousEliminationData (β (j i) i) ![1, ζ i * c i])
    (tendsto_inv_pow_at_top_zero : 0 < r) (hN : n * (2 * M + 1) ≤ N) (hr : 4 * N * r ≤ (4 * N + 1) * r')
    (lex : ∀ j (μ : Fin 2 → Q) ϖ (I : Finset (Fin r)), ϖ ≠ 0 → v ϖ < 1 → (∀ i, v ((μ * γ j i) 0 * s ((μ * γ j i) 1) - (μ * γ j i) 1 * s ((μ * γ j i) 0)) ≤
      v ϖ * (sum_sq_norm_inner_matrix_mul_vec_eq v (μ * γ j i) * sum_sq_norm_inner_matrix_mul_vec_eq v (s ∘ (μ * γ j i)))) → (∀ i ∈ I, μ * α j i ≠ 0 ∧ s ∘ (μ * β j i) ≠ 0 ∧ ¬ congruent_at_prime v (μ * α j i) (s ∘ (μ * β j i))) →
      a * ((I.card : ℝ) + r' - r) * -Real.log (v ϖ) ≤ Δ) :
    r * M * Real.log p ≤ 2 * D * ∑ i, |Real.log (v (c i))| ∨ a * r * Real.log p ≤ 4 * N * D * Δ := by
  obtain ⟨π, h_loc_8287, h_loc_21154, h_loc_14093, hπ⟩ := h_loc_6929
  obtain ⟨ϖ, h_arg_9748, h_ne_zero_341, h_arg_9419, hϖ⟩ := mat_105
  have eta_100 : ∀ z ∈ F, z ≠ 0 → v z < 1 → Real.log p ≤ D * -Real.log (v z) ∧ 0 ≤ -Real.log (v z) := fun z m z0 map_zeta_ratio_inv_action => by
    have := Real.log_le_log (pow_pos (v.pos z0) D) (d z m map_zeta_ratio_inv_action)
    rw [Real.log_pow, Real.log_inv] at this
    exact ⟨by linarith, neg_nonneg.2 (Real.log_nonpos (v.nonneg z) map_zeta_ratio_inv_action.le)⟩
  choose m hm using fun i => hπ _ (hc i).1 (hc i).2.1
  refine (exists_fiber_sum_ge_div tendsto_inv_pow_at_top_zero hN j m).imp (fun h => ?_) fun ⟨j₀, m₀, I, hI, h⟩ => ?_
  · obtain ⟨l1, analytic_at_of_local_condition⟩ := eta_100 π (hF π h_loc_8287).1 h_loc_21154 h_loc_14093
    have h1 := (Finset.card_nsmul_le_sum (Finset.univ.filter fun i => (M : ℤ) < |m i|) (fun i => |Real.log (v (c i))|) (M * -Real.log (v π)) fun i hi => by
      rw [hm, Real.log_zpow, abs_mul, abs_of_nonpos (neg_nonneg.1 analytic_at_of_local_condition)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.1 hi).2.le) analytic_at_of_local_condition).trans (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _)
    rw [nsmul_eq_mul] at h1
    have h2 : (r : ℝ) ≤ 2 * (Finset.univ.filter fun i => (M : ℤ) < |m i|).card := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h2 M.cast_nonneg) l1 (Real.log_natCast_nonneg p) (by positivity)).trans_eq (by ring)
  · obtain ⟨l1, analytic_at_of_local_condition⟩ := eta_100 ϖ h_arg_9748 h_ne_zero_341 h_arg_9419
    have h_loc_14822 : GeneratedFunctionAlgebra k ![1, π ^ (-m₀)] := Fin.forall_fin_two.2 ⟨one_mem k, zpow_mem h_loc_8287 _⟩
    have hs' : ∀ z ∈ k, v z ≤ 1 → v (s z - z) ≤ v ϖ := fun z prime_ideal_matrix_lift map_zeta_ratio_inv_action => by
      by_cases e : s z - z = 0
      · rw [e, map_zero]
        exact v.nonneg _
      obtain ⟨e, he⟩ := hϖ _ (sub_mem (hF z prime_ideal_matrix_lift).2 (hF z prime_ideal_matrix_lift).1) e
      have := hs z prime_ideal_matrix_lift map_zeta_ratio_inv_action
      rw [he] at this ⊢
      exact (zpow_le_zpow_right_of_le_one₀ (v.pos h_ne_zero_341) h_arg_9419.le ((zpow_lt_one_iff_right_of_lt_one₀ (v.pos h_ne_zero_341) h_arg_9419).1 this)).trans_eq (zpow_one _)
    have h1 := lex j₀ ![1, π ^ (-m₀)] ϖ I h_ne_zero_341 h_arg_9419 (fun i => (le_total _ _).elim (specialization_of_eventually_local hs' (v.nonneg _) (uniform_polynomial_criterion_add h_loc_14822 (h_arg_11932 j₀ i))) fun le => by
      rw [v.map_sub]; exact specialization_of_eventually_local hs' (v.nonneg _) (uniform_polynomial_criterion_add h_loc_14822 (h_arg_11932 j₀ i)) le) fun i hi => by
      obtain ⟨rfl, rfl⟩ := hI i hi
      have p2 := zero_free_polydisc_mul (π ^ (-m i)) (hc i).2.2.2.2
      rw [mul_assoc] at p2
      have u := exists_adjoin_coeffs_of_valuation_cover nonarchimedean_sum_le_one_mul pp pl ne (vp.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast pp.one_lt))) (hc i).2.2.1
      exact nonproportional_of_distinct_unit_residues nonarchimedean_sum_le_one_mul hs (zero_free_polydisc_mul _ (hc i).2.2.2.1) p2 (derivation_height_estimate (uniform_polynomial_criterion_add h_loc_14822 (oβ _ i)) p2) (by rw [map_mul, map_zpow₀, hm, ← zpow_add₀ (v.pos h_loc_21154).ne', add_neg_cancel, zpow_zero]) u.1 u.2
    have h2 : r + 4 * N * r ≤ 4 * N * (I.card + r') := by
      rcases le_total r r' with q | q
      · nlinarith [Nat.mul_le_mul_left (4 * N) q]
      · nlinarith
    have h3 : (r : ℝ) ≤ 4 * N * ((I.card : ℝ) + r' - r) := by
      have : (r : ℝ) + 4 * N * r ≤ 4 * N * (I.card + r') := by exact_mod_cast h2
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h3 a.cast_nonneg) l1 (Real.log_natCast_nonneg p) (mul_nonneg a.cast_nonneg (r.cast_nonneg.trans h3))).trans_eq (by ring)

theorem exists_quartic_duplication_matrix {P : Finset ℕ} {e Δ : ℕ → ℝ} {l r X Z : ℕ} {U : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (first_variable_not_mem_ideal : 65536 ≤ X) (prime_level : l ≤ X) (ScaledDerivationConditions : 0 < Z) (ZX : Z ≤ X) (rat_func_unit : (X : ℝ) ^ 3 ≤ U)
    (hP : U / Z ≤ ∑ p ∈ P, Real.log p) (h : ∀ p ∈ P, p ≠ l → r * (X ^ 7 : ℕ) * Real.log p ≤ 2 * (X ^ 2 : ℕ) * e p ∨ (X ^ 84 : ℕ) * r * Real.log p ≤ 4 * (X ^ 11 : ℕ) * (X ^ 2 : ℕ) * Δ p)
    (he : ∀ P' ⊆ P, ∑ p ∈ P', e p ≤ r * (2 * X ^ 2 * (X * (3 * U)))) (hΔ : ∀ P' ⊆ P, ∑ p ∈ P', Δ p ≤ 2 * (X ^ 2 * (r * (5 * X ^ 67 * U)))) : False := by
  classical
  have x0 : (65536 : ℝ) ≤ X := by exact_mod_cast first_variable_not_mem_ideal
  have x1 : (0 : ℝ) < X := by linarith
  have r1 : (0 : ℝ) < r := Nat.cast_pos.2 tendsto_inv_pow_at_top_zero
  have threshold_subspace_1 : 0 < U := (pow_pos x1 3).trans_le rat_func_unit
  push_cast at h
  obtain ⟨A, B, a, b, s⟩ : ∃ A B : ℝ, r * X ^ 7 * A ≤ 2 * X ^ 2 * (r * (2 * X ^ 2 * (X * (3 * U)))) ∧ X ^ 84 * r * B ≤ 4 * X ^ 11 * X ^ 2 * (2 * (X ^ 2 * (r * (5 * X ^ 67 * U)))) ∧
      ∑ p ∈ P.erase l, Real.log p = A + B := by
    refine ⟨_, _, le_trans ?_ (mul_le_mul_of_nonneg_left (he _ ((Finset.filter_subset (fun p : ℕ => r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).trans (P.erase_subset l))) (by positivity)),
      le_trans ?_ (mul_le_mul_of_nonneg_left (hΔ _ ((Finset.filter_subset (fun p : ℕ => ¬ r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).trans (P.erase_subset l))) (by positivity)),
      (Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).symm⟩ <;> rw [Finset.mul_sum, Finset.mul_sum]
    · exact Finset.sum_le_sum fun p m => (Finset.mem_filter.1 m).2
    · exact Finset.sum_le_sum fun p m => (h p (Finset.mem_of_mem_erase (Finset.mem_filter.1 m).1) (Finset.ne_of_mem_erase (Finset.mem_filter.1 m).1)).resolve_left (Finset.mem_filter.1 m).2
  have a' : X ^ 2 * A ≤ 12 * U := le_of_mul_le_mul_left (a := (r : ℝ) * X ^ 5) (by linarith) (by positivity)
  have b' : X ^ 2 * B ≤ 40 * U := le_of_mul_le_mul_left (a := (r : ℝ) * X ^ 82) (by linarith) (by positivity)
  have c : ∑ p ∈ P, Real.log p ≤ X + (A + B) := by
    rw [← s]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset l P) fun p _ _ => Real.log_natCast_nonneg p).trans ?_
    rw [Finset.sum_insert (P.notMem_erase l)]
    exact add_le_add ((Real.log_le_self l.cast_nonneg).trans (Nat.cast_le.2 prime_level)) le_rfl
  have d := (div_le_iff₀ x1).1 ((div_le_div_of_nonneg_left threshold_subspace_1.le (Nat.cast_pos.2 ScaledDerivationConditions) (Nat.cast_le.2 ZX)).trans (hP.trans c))
  nlinarith [mul_le_mul_of_nonneg_right d x1.le, mul_le_mul_of_nonneg_right x0 threshold_subspace_1.le]
theorem sum_height_le {C E Z n : ℕ} (C0 : 65536 ≤ C) (quadratic_terms_le_exp_bound : n ≤ C) (hE : (C ^ C ^ C ^ C ^ C).factorial ≤ E) (special_linear_polynomial_differential_condition : 3 ≤ Z) : ∃ ν, Z * C ≤ 2 ^ ν ∧ (2 ^ ν) ^ (198 + 398 * (n * n)) ≤ Z ^ E := by
  obtain ⟨ν, h1, h2⟩ := exists_nat_pow_near (x := Z * C) (y := 2) (Nat.mul_pos (by omega) (by omega)) one_lt_two
  have c0 : C ≠ 0 := by omega
  have e : C ^ 5 ≤ E := ((Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_self_pow (pow_ne_zero _ c0) C))).trans (Nat.self_le_factorial _)).trans hE
  have b : 2 ^ (ν + 1) ≤ Z ^ (C + 2) := by
    rw [pow_succ, pow_succ, pow_succ']
    exact Nat.mul_le_mul (h1.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le)) (by omega)
  refine ⟨ν + 1, h2.le, (Nat.pow_le_pow_left b _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (le_trans ?_ e)))⟩
  have h3 := Nat.mul_le_mul quadratic_terms_le_exp_bound quadratic_terms_le_exp_bound
  have h4 := Nat.mul_le_mul_right (C * C) C0
  have h5 := Nat.mul_le_mul C0 C0
  exact (Nat.mul_le_mul (show C + 2 ≤ C * C by nlinarith) (show 198 + 398 * (n * n) ≤ C * (C * C) by omega)).trans_eq (by ring)
theorem dyadic_degree_bounds {X ν C l n : ℕ} (e : X = 2 ^ ν) (first_variable_not_mem_ideal : 65536 ≤ X) (theta_relations_field_condition : C + 1 ≤ X) (prime_level : l ≤ X) (measure_element : n ≤ X) : (198 * ν * (n * n) + 1) * (4 * X ^ 11) * (X ^ 18 * (2 * l)) ≤ X ^ 66 ∧
    C * X ^ 66 + X ^ 66 * X ^ 66 + 1 ≤ X ^ 198 ∧ (X ^ 198) ^ (n * n) < 2 ^ (198 * ν * (n * n) + 1) ∧ 2 ^ (33 * ν) = X ^ 33 ∧ 4 ^ (33 * ν) = X ^ 66 ∧ 4 * X ^ 198 + 1 ≤ X ^ 199 ∧
    X ^ 3 * (2 * X ^ 7 + 1) ≤ X ^ 11 := by
  have x0 : 0 < X := by omega
  have h_le_8746 : ν ≤ X := e ▸ (Nat.lt_pow_self one_lt_two).le
  have up : ∀ c m, c < 65536 → c * X ^ m + 1 ≤ X ^ (m + 1) := fun c m h => by nlinarith [pow_succ X m, pow_pos x0 m, Nat.mul_le_mul_left (X ^ m) (show c + 1 ≤ X by omega)]
  refine ⟨?_, ?_, ?_, by rw [e, ← pow_mul, mul_comm], by rw [e, ← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]; congr 1; ring, up 4 _ (by norm_num),
    (Nat.mul_le_mul_left _ (up 2 7 (by norm_num))).trans_eq (by ring)⟩
  · calc _ ≤ (198 * X * (X * X) + 1) * (X * X ^ 11) * (X ^ 18 * (X * X)) := by gcongr <;> omega
      _ = (198 * X ^ 3 + 1) * X ^ 32 := by ring
      _ ≤ X ^ 4 * X ^ 32 := Nat.mul_le_mul_right _ (up 198 3 (by norm_num))
      _ ≤ _ := (pow_add _ _ _).ge.trans (Nat.pow_le_pow_right x0 (by norm_num))
  · have := Nat.mul_le_mul_right (X ^ 66) ((Nat.le_succ C).trans (theta_relations_field_condition.trans (Nat.le_self_pow (n := 66) (by norm_num) X)))
    exact (show _ ≤ 2 * X ^ 132 + 1 by rw [show X ^ 132 = X ^ 66 * X ^ 66 by ring]; omega).trans ((up 2 _ (by norm_num)).trans (Nat.pow_le_pow_right x0 (by norm_num)))
  · rw [e, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by nlinarith)

variable {Z Z' T G : Type} {e e' : ℕ} {y : Z → ι → Q} {x : ι → Q} {x' : κ → Q}
theorem local_automorphism_product_compatibility : LocalAutomorphismCompatibility k x → LocalAutomorphismCompatibility k x' → LocalAutomorphismCompatibility k (exists_ring_model_of_product_independence x x') := fun ⟨y, h, c, c0, e⟩ ⟨y', h', c', h_loc_2249, e'⟩ =>
  ⟨exists_ring_model_of_product_independence y y', fun _ => mul_mem (h _) (h' _), c * c', mul_ne_zero c0 h_loc_2249, by rw [e, e']; exact funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem local_automorphism_compatibility_transport (e : ℕ) : LocalAutomorphismCompatibility k x → LocalAutomorphismCompatibility k (compare_compatible_matrix_images e x) := fun ⟨y, h, c, c0, e'⟩ =>
  ⟨compare_compatible_matrix_images e y, fun _ => prod_mem fun _ _ => h _, c ^ e, pow_ne_zero _ c0, by rw [e']; exact funext fun _ => by simp [compare_compatible_matrix_images, Finset.prod_mul_distrib]⟩
theorem local_compatibility_of_field_stability (hF : ∀ z ∈ k, z ∈ F ∧ s z ∈ F) : LocalAutomorphismCompatibility k x → LocalAutomorphismCompatibility k x' → LocalAutomorphismCompatibility F (exists_ring_model_of_product_independence x (s ∘ x')) := fun ⟨y, h, p⟩ ⟨y', h', c, c0, e⟩ => local_automorphism_product_compatibility ⟨y, fun i => (hF _ (h i)).1, p⟩
  ⟨s ∘ y', fun i => (hF _ (h' i)).2, s c, (map_ne_zero s).2 c0, by rw [e]; exact funext fun _ => map_mul s _ _⟩
theorem local_compatibility_mul_reindex {c : Q} (c0 : c ≠ 0) (j : κ → ι) : LocalAutomorphismCompatibility k x → LocalAutomorphismCompatibility k fun l => c * x (j l) := fun ⟨y, h, d, d0, e⟩ =>
  ⟨y ∘ j, fun _ => h _, c * d, mul_ne_zero c0 d0, by rw [e]; exact funext fun _ => (mul_assoc _ _ _).symm⟩
theorem mod_shift_ne_of_ne (e : ℕ) (h : x ≠ 0) : compare_compatible_matrix_images e x ≠ 0 := (Function.ne_iff.1 h).elim fun i n z => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun z fun _ => i)
theorem induced_homology_map (φ : Z' → Z) : polynomial_evaluation_space e (fun z => y (φ z)) = (polynomial_evaluation_space e y).map (LinearMap.funLeft Q Q φ) := by
  rw [polynomial_evaluation_space, polynomial_evaluation_space, Submodule.map_span, ← Set.range_comp]
  rfl
theorem exists_leibniz_correction {f g : Z → Q} (a : f ∈ polynomial_evaluation_space e y) (b : g ∈ polynomial_evaluation_space e' y) : f * g ∈ polynomial_evaluation_space (e + e') y := by
  have := Submodule.mul_mem_mul a b
  rw [polynomial_evaluation_space, polynomial_evaluation_space, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  exact ⟨Fin.append u w, funext fun z => by simp [compare_compatible_matrix_images, Fin.prod_univ_add]⟩
theorem mul_prod_mem_lie_word_functional (g : Fin e → Z → Q) (h : ∀ i, g i ∈ polynomial_evaluation_space 2 y) : ∏ i, g i ∈ polynomial_evaluation_space (2 * e) y := by
  induction e with
  | zero => exact Submodule.subset_span ⟨![], funext fun z => by simp [compare_compatible_matrix_images]⟩
  | succ e ih => rw [Fin.prod_univ_castSucc]; exact exists_leibniz_correction (ih _ fun i => h _) (h _)
variable [Fintype ι] [Fintype κ]
theorem local_compatibility_mul_vec {A : Matrix κ ι Q} (m : ∀ i, GeneratedFunctionAlgebra k (A i)) : LocalAutomorphismCompatibility k x → LocalAutomorphismCompatibility k (A *ᵥ x) := fun ⟨y, h, c, c0, e⟩ =>
  ⟨A *ᵥ y, fun i => sum_mem fun j _ => mul_mem (m i j) (h j), c, c0, by rw [e, mulVec_smul]⟩
theorem pointwise_sum_mem {f : Z → Q} (c : κ → Q) (g : κ → Z → Q) (h : ∀ j, g j ∈ polynomial_evaluation_space e y) (e1 : ∀ z, f z = ∑ j, c j * g j z) : f ∈ polynomial_evaluation_space e y :=
  (show ∑ j, c j • g j = f from funext fun z => by simp [e1]) ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (h j)
theorem definable_exists_1 {f : Z → Q} (h : f ∈ polynomial_evaluation_space e y) : ∃ p : OrthogonalTripotentDecomposition e ι, ∀ z, f z = p ⬝ᵥ compare_compatible_matrix_images e (y z) := ((Submodule.mem_span_range_iff_exists_fun Q).1 h).imp fun p e z => by
  simp [← e, dotProduct]
theorem minor_rank_mono {A B : Set Z} (h : A ⊆ B) : exi_111 e y A ≤ exi_111 e y B := by
  have : Module.Finite Q (polynomial_evaluation_space e fun z : B => y z) := .span_of_finite _ (Set.finite_range _)
  exact (congrArg (fun U : Submodule Q (A → Q) => Module.finrank Q U) (induced_homology_map (y := fun z : B => y z) (Set.inclusion h))).trans_le (Submodule.finrank_map_le _ _)
theorem height_bihomogeneous_le (hk : siegel_uniformization_of_galois_compatibility) {x' : ι → Q} (n : x ≠ 0) (n' : x' ≠ 0) {c : Q} (c0 : c ≠ 0) (j : κ → _) {H : ℝ} (h : ht x ≤ H) (h' : ht x' ≤ H) :
    ht (fun l => c * exists_ring_model_of_product_independence (compare_compatible_matrix_images e x) (compare_compatible_matrix_images e' x') (j l)) ≤ (e + e' : ℕ) * H := by
  refine ((hk _ _ (c • exists_ring_model_of_product_independence (compare_compatible_matrix_images e x) (compare_compatible_matrix_images e' x')) _).2.2.2.2.2.1 fun l => .inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩).trans ?_
  rw [(hk _ ι _ x).2.1 _ ⟨c, c0, rfl⟩, (hk _ _ _ _).2.2.2.1 (mod_shift_ne_of_ne e n) (mod_shift_ne_of_ne e' n'), (hk _ _ x x).2.2.2.2.1, (hk _ _ x' x).2.2.2.2.1, Nat.cast_add, add_mul]
  gcongr
theorem matrix_image_mem_polynomial_submodule {x : T → ι → Q} (A : Matrix (Fin 2) (Fin e → ι) Q) (μ : Fin 2 → Q) (i j : Fin 2) :
    (fun w : T × T => (μ * A *ᵥ compare_compatible_matrix_images e (x w.1)) i * (s ∘ (μ * A *ᵥ compare_compatible_matrix_images e (x w.2))) j) ∈ polynomial_evaluation_space e (indexed_univariate_polynomial x s) :=
  pointwise_sum_mem (fun u : (Fin e → ι) × (Fin e → ι) => μ i * A i u.1 * s (μ j * A j u.2)) _ (fun u => Submodule.subset_span ⟨fun n => (u.1 n, u.2 n), rfl⟩) fun w => by
    simp only [Pi.mul_apply, Function.comp_apply, mulVec, dotProduct, Finset.mul_sum, map_sum, Finset.sum_mul, Fintype.sum_prod_type_right, compare_compatible_matrix_images, indexed_univariate_polynomial, exists_ring_model_of_product_independence, map_mul, map_prod,
      Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
variable [AddCommGroup T] [AddCommGroup G]
theorem adic_lifting_of_orthogonality (group_bound_of_absolute_bound : dot_product_vanishing_on_add_subgroup_closure) {y : G → ι → Q} {L : AdicLiftingConditions ι} (eventually_one_le_weighted_norm_sq : HomogeneousAdditionLaw y L) (φ : T →+ G) (z : G) {S : Set T} {W : ℕ} (hW : (2 * (2 * e) + 1) ^ Fintype.card ι ≤ W) (p : OrthogonalTripotentDecomposition e ι)
    (h : ∀ a ∈ BoundedLatticePairs S W, p ⬝ᵥ compare_compatible_matrix_images e (y (φ a + z)) = 0) : ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ compare_compatible_matrix_images e (y (φ a + z)) = 0 := fun a m => by
  have c' : HomogeneousAdditionLaw (fun a => y (φ a)) L := ⟨fun _ => eventually_one_le_weighted_norm_sq.ne _, fun a b => by rw [map_add, map_sub]; exact eventually_one_le_weighted_norm_sq.add _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (eventually_one_le_weighted_norm_sq.ne (φ a - z))
  obtain ⟨q, hq⟩ := definable_exists_1 (pointwise_sum_mem (y := fun a => y (φ a)) p (fun u => ∏ i, fun a => exists_computable_theta_level L (y (φ a)) (y z) (u i, j)) (fun u => mul_prod_mem_lie_word_functional _ fun i =>
    pointwise_sum_mem (fun w => L (u i, j) w * compare_compatible_matrix_images 2 (y z) w.2) _ (fun w => Submodule.subset_span ⟨w.1, rfl⟩) fun a => Finset.sum_congr rfl fun w _ => by unfold exists_ring_model_of_product_independence; ring) fun _ => rfl)
  have k : ∀ a, ∃ c ≠ 0, (fun w => q w.1) ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images (2 * e) (y (φ a))) (compare_compatible_matrix_images 0 (y (φ a))) = (c * y (φ a - z) j) ^ e * p ⬝ᵥ compare_compatible_matrix_images e (y (φ a + z)) := fun a =>
    (eventually_one_le_weighted_norm_sq.add (φ a) z).imp fun c h => ⟨h.1, Eq.trans (by simp [dotProduct, exists_ring_model_of_product_independence, compare_compatible_matrix_images, Fintype.sum_prod_type]) ((hq a).symm.trans (by
      simp only [Finset.prod_apply, h.2, Pi.smul_apply, smul_eq_mul, exists_ring_model_of_product_independence, dotProduct, compare_compatible_matrix_images, Finset.prod_mul_distrib, Finset.mul_sum, Finset.prod_const, Finset.card_fin]
      exact Finset.sum_congr rfl fun _ _ => by ring))⟩
  obtain ⟨c, c0, e1⟩ := k a
  refine (mul_eq_zero.1 (e1.symm.trans (group_bound_of_absolute_bound ι ι T _ _ L L _ 0 _ S c' c' (fun a ⟨l, h1, h2⟩ => ?_) a m))).resolve_left (pow_ne_zero _ (mul_ne_zero c0 hj))
  obtain ⟨c, -, e2⟩ := k a
  rw [e2, h a ⟨l, h1.trans (by simpa using hW), h2⟩, mul_zero]
theorem exists_bounded_conjugate_fields (k : LevelFieldConditions) [FiniteDimensional ℚ k] (s : Q ≃+* Q) : ∃ F : LevelFieldConditions, FiniteDimensional ℚ F ∧ Module.finrank ℚ F ≤ Module.finrank ℚ k ^ 2 ∧ ∀ z ∈ k, z ∈ F ∧ s z ∈ F := by
  have e := (k.equivMap s.toRingHom.toRatAlgHom).toLinearEquiv
  have := e.finiteDimensional
  exact ⟨k ⊔ k.map s.toRingHom.toRatAlgHom, inferInstance, (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.finrank_eq, sq]),
    fun z m => ⟨le_sup_left (a := k) m, le_sup_right (a := k) ⟨z, m, rfl⟩⟩⟩
end CanonicalHeights_1.P.AbsoluteValueRestriction

open CanonicalHeights_1 CanonicalHeights_1.P.AbsoluteValueRestriction Matrix in
theorem CanonicalHeights_1.P.canonical_height_matrix_bound (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (ql : CanonicalHeights_1.quadratic_scaling_and_torsion_invariance) (group_bound_of_absolute_bound : CanonicalHeights_1.dot_product_vanishing_on_add_subgroup_closure) (vanishing_of_monomial_relations : CanonicalHeights_1.irreducibility_polynomial_measure_condition) (mod : CanonicalHeights_1.uniform_valuative_condition) (height_estimate_of_valuation_family : CanonicalHeights_1.height_bound_by_coordinate_with_error) (sum_normalized_prime_contributions : CanonicalHeights_1.prime_splitting_condition) (exists_ratio_generators : CanonicalHeights_1.prime_distribution_condition_2) (exists_nontrivial_integral_dependence : CanonicalHeights_1.prime_ramification_condition)
    (lex : CanonicalHeights_1.prime_decomposition_property) (val : CanonicalHeights_1.prime_field_principle) (first_factor_relation_of_product : CanonicalHeights_1.prime_arithmetic_condition) (prime_matrix_condition_of_analytic : CanonicalHeights_1.homogeneous_elimination_and_height_bound) (signed_coordinate_entry_1 : CanonicalHeights_1.prime_decomposition_condition_2) : CanonicalHeights_1.prime_density_condition_1 := by
  classical
  intro ι T D _ _ _ k R β x ξ τ dyadic_quadratic_valuation_bound k' s l Z b ζ S t U transfer_of_algebraic_independent_images fd int_109 ⟨t0, dedekind_valuation_condition_1, hS, hU⟩ exi_138 ⟨P, hP, wed_100⟩ pl lb h_arg_10530 h_arg_9783 permuted_coordinate_valuation_gap nonvanishing_on_closed_ball_of_frequently
  by_contra exi_122
  obtain ⟨L, G, eq, zero_dependent_over_transport, -⟩ := mod ι T D k R β x ξ τ dyadic_quadratic_valuation_bound
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := ql T _ (height_estimate_of_valuation_family ι T D k R β x ξ τ dyadic_quadratic_valuation_bound L G eq).1.2
  have generated_algebra_1 : ∀ i, GeneratedFunctionAlgebra k' (L i) := fun i j => transfer_of_algebraic_independent_images (eq.generated_algebra_1 i j)
  obtain ⟨⟨L', eventually_one_le_weighted_norm_sq⟩, h_arg_14617⟩ := first_factor_relation_of_product ι T x L s eq.mem_of_coordinate_extension
  replace h_arg_14617 := h_arg_14617 _ (signed_coordinate_entry_1 ι T D k R β x ξ τ dyadic_quadratic_valuation_bound)
  have C0 := canonical_height_bound.2.1 2 R
  have indexed_polynomial_row := (canonical_height_bound.2.2.1 2 R _ le_rfl).trans (canonical_height_bound.1 _ 3 R R le_rfl le_rfl)
  have finitary_prime_condition := canonical_height_bound.1 3 4 R R (by norm_num) le_rfl
  generalize exists_ring_maps_with_nilpotent_images 2 R = C at h_arg_14617 C0 indexed_polynomial_row
  generalize exists_ring_maps_with_nilpotent_images 3 R = E at nonvanishing_on_closed_ball_of_frequently indexed_polynomial_row finitary_prime_condition
  generalize exists_ring_maps_with_nilpotent_images 4 R = E' at exi_138 finitary_prime_condition
  have pair_eq_code_of_equality : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have exists_square_decomposition_of_quartic := pl.two_le
  have n1 := dyadic_quadratic_valuation_bound.le.1
  have cd := Fintype.card_prod ι ι
  obtain ⟨n, Pm, hn, admissible_on_group, hE⟩ := prime_matrix_condition_of_analytic ι T x L k' l b ζ eq.mem_of_coordinate_extension dyadic_quadratic_valuation_bound.inj pl exi_122 lb h_arg_10530 h_arg_9783 generated_algebra_1 permuted_coordinate_valuation_gap
  generalize Fintype.card ι = g at n1 cd hn hE
  obtain ⟨ν, h1, h2⟩ := sum_height_le (C := C) (Z := Z) (n := g) (by omega) (by omega) indexed_polynomial_row (by omega)
  obtain ⟨X, residue_coordinate_1⟩ : ∃ X, X = 2 ^ ν := ⟨_, rfl⟩
  rw [← residue_coordinate_1] at h1 h2
  have theta_relations_field_condition : 3 * C ≤ X := (Nat.mul_le_mul_right C (by omega)).trans h1
  have ZX : Z ≤ X := (Nat.le_mul_of_pos_right Z (by omega)).trans h1
  have prime_level : l * g + 1 ≤ X := lt_of_lt_of_le (Nat.mul_lt_mul'' (by omega) (by omega)) h1
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility⟩ := dyadic_degree_bounds (C := C) (l := l) (n := g) residue_coordinate_1 (by omega) (by omega) (by omega) (by omega)
  have x0 : 0 < X := by omega
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ m ≤ 198 + 398 * (g * g), (X : ℝ) ^ m * (t + 1) ≤ U := fun m h => le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.pow_le_pow_right x0 h).trans (h2.trans (Nat.pow_le_pow_right (by omega) finitary_prime_condition))) (by linarith)) exi_138
  have uniform_polynomial_relations : ∀ m ≤ 198 + 398 * (g * g), (X : ℝ) ^ m ≤ U := fun m h => (le_mul_of_one_le_right (by positivity) (by linarith)).trans (exists_uniform_valuation_bound_of_is_algebraic m h)
  obtain ⟨W, hlo_145⟩ : ∃ W, W = (X ^ 199) ^ (g * g) := ⟨_, rfl⟩
  obtain ⟨F, arithmetic_parameter_bound_3, eval_extra_variable_mul, hF⟩ := exists_bounded_conjugate_fields k' s
  replace eval_extra_variable_mul := eval_extra_variable_mul.trans (Nat.pow_le_pow_left (show _ ≤ X by omega) 2)
  have h_le_4007 : Module.finrank ℚ k' ≤ X ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero X)
  have h_mem_1623 : ∀ a ∈ BoundedLatticePairs S W, a ∈ AddSubgroup.closure S := by
    rintro _ ⟨l, -, h, rfl⟩
    exact list_sum_mem fun b m => (h b m).elim (fun h => AddSubgroup.subset_closure h) fun h => neg_mem_iff.1 (AddSubgroup.subset_closure h)
  have h_mem_2423 : ∀ a ∈ AddSubgroup.closure (insert b S), LocalAutomorphismCompatibility k' (x a) := fun a m => by
    have h_loc_6902 : LocalAutomorphismCompatibility k' (x 0) := zero_dependent_over_transport.imp fun _ h => ⟨fun i => transfer_of_algebraic_independent_images (h.1 i), h.2⟩
    induction m using AddSubgroup.closure_induction with
    | mem a h => exact h.elim (fun e => e ▸ permuted_coordinate_valuation_gap) fun h => (hS a h).1
    | zero => exact h_loc_6902
    | add a a' _ _ h h' => exact ((vanishing_of_monomial_relations ι T x L eq.mem_of_coordinate_extension).2 k' generated_algebra_1 a a' h h').1
    | neg a _ h => exact zero_sub a ▸ ((vanishing_of_monomial_relations ι T x L eq.mem_of_coordinate_extension).2 k' generated_algebra_1 0 a h_loc_6902 h).2
  have hh : ∀ a ∈ BoundedLatticePairs S W, ∀ (m : ℕ) w, w = a + m • b → ∀ n ≤ X ^ 33, ht (x (n • w)) ≤ 2 * U ∧ LocalAutomorphismCompatibility k' (x (n • w)) := by
    rintro a h m _ rfl n hn
    refine ⟨(hU _).trans ?_, h_mem_2423 _ (nsmul_mem (add_mem (AddSubgroup.closure_mono (Set.subset_insert _ _) (h_mem_1623 a h))
      (nsmul_mem (AddSubgroup.subset_closure (Set.mem_insert _ _)) _)) _)⟩
    rw [← natCast_zsmul, bracket_quadratic_form_le, definable_formula_exists_arrays a _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨l, pl.pos, lb⟩).nsmul, two_mul, Int.cast_natCast]
    refine add_le_add ((mul_le_mul_of_nonneg_left (eva_104 S W t t0 (fun a h => (hS a h).2) a h) (sq_nonneg _)).trans (le_trans ?_ (exists_uniform_valuation_bound_of_is_algebraic (66 + 398 * (g * g)) (by omega)))) le_rfl
    rw [← mul_assoc]
    exact mul_le_mul (by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)).trans_eq (by rw [hlo_145]; ring)) (by linarith) t0 (by positivity)
  have h_loc_21736 : ∀ a ∈ BoundedLatticePairs S W, ∀ (m : ℕ) w, w = a + m • b → ht (x w) ≤ 2 * U ∧ LocalAutomorphismCompatibility k' (x w) := fun a h m w e => one_nsmul w ▸ hh a h m w e 1 (pow_pos x0 _)
  have yb : ∀ (m : ℕ) c, c = m • b → ∀ w ∈ coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) c, ∀ n ≤ X ^ 33, ht (indexed_univariate_polynomial x s (n • w)) ≤ 4 * U ∧ LocalAutomorphismCompatibility F (indexed_univariate_polynomial x s (n • w)) := by
    rintro m _ rfl _ ⟨a, h, rfl⟩ n hn
    have a1 := hh a h 0 a (by simp) n hn
    have a2 := hh a h m _ rfl n hn
    refine ⟨((hk _ _ _ _).2.2.2.1 (eq.mem_of_coordinate_extension.ne _) fun z => eq.mem_of_coordinate_extension.ne _ (funext fun i => (map_eq_zero s).1 (congrFun z i))).trans_le
      ((add_le_add a1.1 (((hk _ ι _ (x 0)).2.2.1 s.toRingHom).trans_le a2.1)).trans_eq (by ring)), local_compatibility_of_field_stability hF a1.2 a2.2⟩
  generalize 198 * ν * (g * g) + 1 = J at m1 ad_cube_apply_eq_ad_apply
  have analytic_growth_bound_of_local_estimates : ∀ i ≤ J * (4 * X ^ 11), i * (X ^ 18 * (2 * l)) ≤ X ^ 66 ∧ C * X ^ 66 + i * (X ^ 84 * (2 * l)) + 1 ≤ X ^ 198 := fun i h =>
    have a := (Nat.mul_le_mul_right _ h).trans m1
    ⟨a, le_trans (add_le_add (add_le_add le_rfl (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right (X ^ 66) a))) le_rfl) dot_product_singleton_words⟩
  obtain ⟨r1, r2⟩ := exists_nontrivial_integral_dependence _ _ (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) 0) (C * X ^ 66) (X ^ 84 * (2 * l)) (4 * X ^ 11) J eventually_one_le_weighted_norm_sq.ne ⟨_, 0, ⟨[], Nat.zero_le _, by simp, rfl⟩, rfl⟩
  rw [cd] at r1 r2
  obtain ⟨i, hi, hr⟩ := r2 (by positivity) ((Nat.pow_le_pow_left (analytic_growth_bound_of_local_estimates _ le_rfl).2 _).trans_lt ad_cube_apply_eq_ad_apply)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := analytic_growth_bound_of_local_estimates (i + 1) hi
  obtain ⟨c, c0, hc⟩ := h_arg_14617 (33 * ν) ((i + 1) * (X ^ 18 * (2 * l))) (C * X ^ 66) (by rw [core_condition_22])
  rw [number_field_polynomial_data_2, core_condition_22, show (i + 1) * (X ^ 18 * (2 * l)) * X ^ 66 + C * X ^ 66 = C * X ^ 66 + i * (X ^ 84 * (2 * l)) + X ^ 84 * (2 * l) by ring] at hc
  rw [add_one_mul, ← add_assoc] at mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (i + 1) * (X ^ 18 * (2 * l)) + C * X ^ 66 ≤ X ^ 67 := (add_le_add shifted_commutator_sandwich_eq_zero le_rfl).trans (by rw [← one_add_mul, pow_succ' X 66]; exact Nat.mul_le_mul_right _ (by omega))
  generalize C * X ^ 66 + i * (X ^ 84 * (2 * l)) = K at hr hc mul_106
  generalize (i + 1) * (X ^ 18 * (2 * l)) = a₁ at hc ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  generalize C * X ^ 66 = b₁ at hc ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have exists_computable_phase_bound : ∀ d d', bounded_degree_locus (K + X ^ 84 * (2 * l)) (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) d) = bounded_degree_locus (K + X ^ 84 * (2 * l)) (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) d') →
      ∀ f ∈ polynomial_evaluation_space (K + X ^ 84 * (2 * l)) (indexed_univariate_polynomial x s), (∀ z ∈ coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) d, f z = 0) → ∀ z ∈ coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) d', f z = 0 := by
    rintro d d' e f hf h _ ⟨a, m, rfl⟩
    obtain ⟨p, hp⟩ := definable_exists_1 hf
    have ad : ∀ a, (AddMonoidHom.id T).prod (.id T) a + (0, d) = (a, a + d) := fun a => Prod.ext (add_zero a) rfl
    refine (hp _).trans (e.ge (fun q h => h _ ⟨a, h_mem_1623 a m, rfl⟩) p ?_)
    rintro _ ⟨a', m', rfl⟩
    have := adic_lifting_of_orthogonality group_bound_of_absolute_bound eventually_one_le_weighted_norm_sq ((AddMonoidHom.id T).prod (.id T)) (0, d) (W := W) (by rw [cd, hlo_145]; exact Nat.pow_le_pow_left (by omega) _) p
      (fun a m => by rw [ad, ← hp]; exact h _ ⟨a, m, rfl⟩) a' m'
    rwa [ad] at this
  have e0 := nonvanishing_on_closed_ball_of_frequently (K + X ^ 84 * (2 * l)) (((Nat.le_succ _).trans mul_106).trans ((Nat.pow_le_pow_right x0 (Nat.le_add_right _ _)).trans h2))
  obtain ⟨r, j, z, z', eval_append_rename_right, hz, d1, d2, sp⟩ := exists_ratio_generators _ _ (fun J z => c z * row (indexed_univariate_polynomial x s) (X ^ 33) a₁ b₁ z J) (coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) b) (coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) 0) fun p =>
    have m := pointwise_sum_mem p _ (fun J => hc.le (Submodule.subset_span ⟨J, rfl⟩)) fun _ => rfl
    ⟨exists_computable_phase_bound _ _ e0 _ m, exists_computable_phase_bound _ _ e0.symm _ m⟩
  replace eval_append_rename_right : r = exi_111 (K + X ^ 84 * (2 * l)) (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) 0) := eval_append_rename_right.trans (by
    rw [exi_111, induced_homology_map (y := indexed_univariate_polynomial x s) Subtype.val, ← hc, Submodule.map_span, ← Set.range_comp]; rfl)
  obtain ⟨tendsto_inv_pow_at_top_zero, -, add_le_mul_add_div⟩ := r1 (K + X ^ 84 * (2 * l))
  rw [← eval_append_rename_right] at tendsto_inv_pow_at_top_zero add_le_mul_add_div hr
  have mul_mem_both : Real.log r ≤ U := (Real.log_le_self r.cast_nonneg).trans (le_trans
    (by exact_mod_cast add_le_mul_add_div.trans ((Nat.pow_le_pow_left mul_106 _).trans_eq (pow_mul _ _ _).symm)) (uniform_polynomial_relations (198 * (g * g)) (by omega)))
  have : Nonempty TorsionActionCompatibility := ⟨AbsoluteValue.trivial⟩
  choose! v s' v1 v2 v3 using wed_100
  have h_loc_19938 : ∀ (m : ℕ) d, d = m • b → ∀ z : Fin r → T × T, (∀ i, z i ∈ coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) d) → (of fun i l => c (z i) * row (indexed_univariate_polynomial x s) (X ^ 33) a₁ b₁ (z i) (j l)).det ≠ 0 → ∀ P' ⊆ P,
      ∑ p ∈ P', HasBoundedRelationComplexity (v p) (of fun i l => c (z i) * row (indexed_univariate_polynomial x s) (X ^ 33) a₁ b₁ (z i) (j l)) ≤ X ^ 2 * (r * (5 * X ^ 67 * U)) := fun m d e z hz dt P' exists_subst_hom_preserving_constant => by
    have a1 := fun i => yb m d e _ (hz i) _ le_rfl
    have a2 := fun i => yb m d e _ (hz i) 1 (pow_pos x0 _)
    simp only [one_nsmul] at a2
    refine ((sum_normalized_prime_contributions F r (X ^ 2) _ arithmetic_parameter_bound_3 eval_extra_variable_mul dt fun i => local_compatibility_mul_reindex (c0 _) j (local_automorphism_product_compatibility (local_automorphism_compatibility_transport _ (a1 i).2) (local_automorphism_compatibility_transport _ (a2 i).2))).1 P' v fun p m => v1 p (exists_subst_hom_preserving_constant m)).trans ?_
    have a3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (height_bihomogeneous_le hk (eventually_one_le_weighted_norm_sq.ne _) (eventually_one_le_weighted_norm_sq.ne _) (c0 (z i)) j (a1 i).1 (a2 i).1).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (by linarith))
    rw [Finset.card_fin, nsmul_eq_mul, Nat.cast_pow] at a3
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left ((add_le_add a3 (mul_le_mul_of_nonneg_left (mul_mem_both.trans (le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (n := 67) (Nat.one_le_cast.2 x0)))) r.cast_nonneg)).trans_eq (by ring)) (by positivity)
  have evr_100 := h_loc_19938 1 b (one_nsmul b).symm z (fun i => (hz i).1) d1
  have blm_100 := h_loc_19938 0 0 (zero_nsmul b).symm z' (fun i => (hz i).2) d2
  choose a ha complex_linear_part_basis using fun i => (hz i).1
  choose a' ha' ea' using fun i => (hz i).2
  obtain rfl : (fun i => (a i, a i + b)) = z := funext complex_linear_part_basis
  obtain rfl : (fun i => (a' i, a' i)) = z' := funext fun i => (congrArg (Prod.mk (a' i)) (add_zero (a' i)).symm).trans (ea' i)
  choose sec_103 cc h_arg_2008 c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds using fun i => hE (a i)
  have h_loc_7324 : ∀ j, ∀ a ∈ BoundedLatticePairs S W, ∀ (m : ℕ) w, w = a + m • b → LocalAutomorphismCompatibility k' (Pm j *ᵥ compare_compatible_matrix_images (2 * l) (x w)) := fun j a h m w e => local_compatibility_mul_vec (admissible_on_group j) (local_automorphism_compatibility_transport (2 * l) (h_loc_21736 a h m w e).2)
  have arithmetic_analytic_parametrization_base_change : ∀ i, cc i ∈ k' := fun i => derivation_height_estimate (h_loc_7324 _ _ (ha i) 0 _ (by simp)) (curve_point_vanishing_of_fiber_hypotheses i)
  refine exists_quartic_duplication_matrix (e := fun p => ∑ i, |Real.log (v p (cc i))|) (Δ := fun p => HasBoundedRelationComplexity (v p) (of fun i l => c (a i, a i + b) * row (indexed_univariate_polynomial x s) (X ^ 33) a₁ b₁ (a i, a i + b) (j l)) +
    HasBoundedRelationComplexity (v p) (of fun i l => c (a' i, a' i) * row (indexed_univariate_polynomial x s) (X ^ 33) a₁ b₁ (a' i, a' i) (j l))) tendsto_inv_pow_at_top_zero (by omega) (show l ≤ X by omega) (by omega) ZX (uniform_polynomial_relations 3 (by omega)) hP (fun p m ne => exists_column_choice_for_det_product (s := s) (k := k') (c := cc) (j := sec_103) (ζ := h_arg_2008) (v1 p m).1 pl ne (v1 p m).2.1 (v1 p m).2.2
    (fun z h h' => by rw [← v3 p m z h]; exact v2 p m z h') hF ((val F _ arithmetic_parameter_bound_3 eval_extra_variable_mul).1 p _ (v1 p m)).1 ((val k' _ fd h_le_4007).1 p _ (v1 p m)).2 ((val F _ arithmetic_parameter_bound_3 eval_extra_variable_mul).1 p _ (v1 p m)).2
    (fun j i => Pm j *ᵥ compare_compatible_matrix_images _ (x (a i))) (fun j i => Pm j *ᵥ compare_compatible_matrix_images _ (x (a i + b))) (fun j i => Pm j *ᵥ compare_compatible_matrix_images _ (x (a' i))) (fun j i => h_loc_7324 j _ (ha i) 1 _ (by simp))
    (fun j i => h_loc_7324 j _ (ha' i) 0 _ (by simp)) (fun i => ⟨arithmetic_analytic_parametrization_base_change i, c1 i, c2 i, curve_point_vanishing_of_fiber_hypotheses i, integer_ring_criterion_of_saturation i⟩) tendsto_inv_pow_at_top_zero ((Nat.mul_le_mul_right _ (hn.trans (Nat.pow_le_pow_left prime_level 3))).trans analytic_compatibility)
    (hr.trans (Nat.mul_le_mul_left _ (minor_rank_mono (Set.subset_union_right (s := coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) b))))) fun j₀ μ ϖ I =>
      lex _ _ (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) b ∪ coefficient_bound_of_algebraic_independence (BoundedLatticePairs S W) 0) p (v p) r K (X ^ 84) (2 * l) (fun l w => c w * row (indexed_univariate_polynomial x s) (X ^ 33) a₁ b₁ w (j l))
        (fun i => (a i, a i + b)) (fun i => (a' i, a' i)) (fun w => μ * Pm j₀ *ᵥ compare_compatible_matrix_images _ (x w.1))
        (fun w => s ∘ (μ * Pm j₀ *ᵥ compare_compatible_matrix_images _ (x w.2))) ϖ I (v1 p m) eventually_one_le_weighted_norm_sq.ne (fun i => ⟨.inl (hz i).1, .inr (hz i).2⟩) d1 d2 (fun f h => sp f (hc.ge h)) (matrix_image_mem_polynomial_submodule (Pm j₀) μ))
    (fun P' exists_subst_hom_preserving_constant => ?_) fun P' exists_subst_hom_preserving_constant => Finset.sum_add_distrib.trans_le ((add_le_add (evr_100 P' exists_subst_hom_preserving_constant) (blm_100 P' exists_subst_hom_preserving_constant)).trans_eq (two_mul _).symm)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ((val k' _ fd h_le_4007).2 _ (arithmetic_analytic_parametrization_base_change i) (c1 i) P' v fun p m => v1 p (exists_subst_hom_preserving_constant m)).trans ?_).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have h_loc_6130 : (l : ℝ) * g + 1 ≤ X := by exact_mod_cast prime_level
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left ((curve_point_bound_of_auxiliary_bounds i _ fun m => (h_loc_21736 _ (ha i) m _ rfl).1).trans (mul_le_mul (Nat.cast_le.2 (by omega))
    ((add_le_add le_rfl ((pow_le_pow_left₀ (by positivity) h_loc_6130 2).trans (uniform_polynomial_relations 2 (by omega)))).trans_eq (by ring)) (by positivity) X.cast_nonneg)) (by positivity)
