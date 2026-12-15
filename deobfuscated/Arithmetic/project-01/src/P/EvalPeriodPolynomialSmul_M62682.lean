module
public import P.PolynomialIndexMemSubalgebra_M02741
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.AnalyticHypotheses

variable {g : ℕ}

private theorem residue_character_component_is_primitive_root {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (residue_character_component M) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  exact h

private theorem eval_period_polynomial_smul {M d : ℕ} {r : polynomial_data_type g M}
    (hr : r.IsWeightedHomogeneous (optional_characteristic_index g M) d) (t : ℂ) (v : Der_100 g M → ℂ) :
    eval_period_polynomial (fun a => t * v a) r = t ^ d * eval_period_polynomial v r := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq hp' hq' => rw [map_add, map_add, hp', hq', mul_add]
  | monomial m c hm =>
    subst hm
    simp only [eval_period_polynomial, aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      ← Finset.prod_pow_eq_pow_sum]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o with
    | none => simp [optional_characteristic_index]
    | some a => simp [optional_characteristic_index, mul_pow]

private theorem eval_period_polynomial_twist {M : ℕ} (s : level_index g M) (v : Der_100 g M → ℂ)
    (r : polynomial_data_type g M) :
    eval_period_polynomial v (level_polynomial_action s r) =
      eval_period_polynomial (fun a => residue_character_component M ^ (s.2 a : ℕ) * v (s.1 a)) r := by
  rw [level_polynomial_action, ← AlgHom.comp_apply, comp_aeval, eval_period_polynomial]
  refine congrArg (fun f => aeval f r) (funext fun o => ?_)
  cases o <;> simp

private theorem level_action_weighted_homogeneous {M d : ℕ} (s : level_index g M) {r : polynomial_data_type g M}
    (hr : r.IsWeightedHomogeneous (optional_characteristic_index g M) d) :
    (level_polynomial_action s r).IsWeightedHomogeneous (optional_characteristic_index g M) d := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q hp hq hp' hq' => rw [map_add]; exact hp'.add hq'
  | monomial m c hm =>
    subst hm
    have hX : ∀ o, (Option.elim o (X none) fun a =>
        (X none : polynomial_data_type g M) ^ (s.2 a : ℕ) * X (some (s.1 a))).IsWeightedHomogeneous
          (optional_characteristic_index g M) (optional_characteristic_index g M o) := by
      intro o
      cases o with
      | none => exact isWeightedHomogeneous_X ℚ _ none
      | some a =>
        have h := ((isWeightedHomogeneous_X ℚ (optional_characteristic_index g M) none).pow (s.2 a : ℕ)).mul
          (isWeightedHomogeneous_X ℚ (optional_characteristic_index g M) (some (s.1 a)))
        simpa [optional_characteristic_index] using h
    rw [w_arith.AbelianHeights_1.level_polynomial_action, aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum m _), algebraMap_eq]
    exact (isWeightedHomogeneous_C _ c).mul (IsWeightedHomogeneous.prod _ _ _ fun o _ => (hX o).pow _)

private theorem theta_eval_hom_apply {M : ℕ} (q : polynomial_data_type g M) (x : complex_coordinate_domain g) :
    (polynomial_index_hom g M q).1 x = eval_period_polynomial (fun a => x.1 none * theta_value_at_level M (matrix_of_coordinates x.1) a) q := by
  change ((holomorphic_subalgebra.value_1 x).restrictScalars ℚ) (polynomial_index_hom g M q) = _
  rw [polynomial_index_hom, ← AlgHom.comp_apply, comp_aeval, eval_period_polynomial]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (holomorphic_subalgebra.value_1 x).commutes _
  | some a => exact theta_coordinate_apply M a x

private theorem theta_eval_erased_index {g' M : ℕ} (j : Fin (g' + 1)) (q : polynomial_data_type (g' + 1) M) (y : complex_coordinate_domain g') :
    (coordinate_specialization_3 M j q).1 y = eval_period_polynomial (fun a => if (a.1 j : ℕ) = 0 then
      y.1 none * theta_value_at_level M (matrix_of_coordinates y.1) (a.erase j) else 0) q := by
  change ((holomorphic_subalgebra.value_1 y).restrictScalars ℚ) (coordinate_specialization_3 M j q) = _
  rw [coordinate_specialization_3, ← AlgHom.comp_apply, comp_aeval, eval_period_polynomial]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (holomorphic_subalgebra.value_1 y).commutes _
  | some a =>
    simp only [Option.elim_some]
    split_ifs
    · exact theta_coordinate_apply M _ y
    · exact map_zero _

private theorem period_degree_of_homogeneous {M d : ℕ} {q : polynomial_data_type g M}
    (hq : q.IsWeightedHomogeneous (optional_characteristic_index g M) d) : period_degree_condition d (polynomial_index_hom g M q) :=
  ⟨fun τ => eval_period_polynomial (theta_value_at_level M τ) q, fun x => by
    rw [theta_eval_hom_apply, eval_period_polynomial_smul hq]⟩

private theorem period_degree_condition.pow' {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) (n : ℕ) :
    period_degree_condition (n * d) (F ^ n) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => f τ ^ n, fun x => ?_⟩
  change holomorphic_subalgebra.value_1 x (F ^ n) = _
  rw [map_pow]
  change F.1 x ^ n = _
  rw [hf, mul_pow, ← pow_mul, mul_comm d n]

private theorem period_polynomial_bounded_on_ball {M : ℕ} (q : polynomial_data_type g M) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Der_100 g M → ℂ, ‖v‖ ≤ R → ‖eval_period_polynomial v q‖ ≤ B := by
  have hc : Continuous fun v : Der_100 g M → ℂ => eval_period_polynomial v q := by
    have h : (fun v : Der_100 g M → ℂ => eval_period_polynomial v q) =
        (fun w => eval w (map (algebraMap ℚ ℂ) q)) ∘ fun v o => Option.elim o (residue_character_component M) v := by
      funext v
      rw [Function.comp_apply, eval_period_polynomial, aeval_def, eval₂_eq_eval_map]
    rw [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun o => ?_)
    cases o with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Der_100 g M → ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun v wed_100 => (hB v (by simpa using wed_100)).trans (le_max_left _ _)⟩

private theorem index_hom_eq_zero_of_level_action {g' M : ℕ} {q : polynomial_data_type (g' + 1) M} (s : level_index (g' + 1) M)
    (j : Fin (g' + 1)) (hq : q.IsWeightedHomogeneous (optional_characteristic_index (g' + 1) M) 0)
    (h : coordinate_specialization_3 M j (level_polynomial_action s q) = 0) : polynomial_index_hom (g' + 1) M q = 0 := by
  have hconst : ∀ v, eval_period_polynomial v q = eval_period_polynomial (fun _ => 0) q := fun v => by
    have h0 := eval_period_polynomial_smul hq 0 v
    simp only [zero_mul, pow_zero, one_mul] at h0
    exact h0.symm
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g')
  have hy := congrArg (fun F : polynomial_index_space_1 g' => F.1 ⟨fun o => o.elim 0 t, ht⟩) h
  simp only [theta_eval_erased_index, eval_period_polynomial_twist] at hy
  rw [hconst] at hy
  refine Subtype.ext (funext fun x => ?_)
  rw [theta_eval_hom_apply, hconst]
  exact hy

private def polynomial_data_of_derivation {M : ℕ} (ℓ : ℕ)
    (i : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ} × Der_100 g M) :
    polynomial_data_type g M :=
  (∏ t, X (some (i.1.1 t))) * X (some i.2) ^ ℓ

private theorem weighted_homogeneous_card_add {M : ℕ} (ℓ : ℕ)
    (i : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ} × Der_100 g M) :
    (polynomial_data_of_derivation ℓ i).IsWeightedHomogeneous (optional_characteristic_index g M) (Fintype.card (Der_100 g 2) + ℓ) := by
  have h1 := IsWeightedHomogeneous.prod Finset.univ (fun t => (X (some (i.1.1 t)) : polynomial_data_type g M))
    (fun _ => 1) fun t _ => isWeightedHomogeneous_X ℚ (optional_characteristic_index g M) (some (i.1.1 t))
  have h2 := (isWeightedHomogeneous_X ℚ (optional_characteristic_index g M) (some i.2)).pow ℓ
  simpa [polynomial_data_of_derivation, optional_characteristic_index] using h1.mul h2

private theorem eval_period_monomial {M : ℕ} (ℓ : ℕ)
    (i : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ} × Der_100 g M)
    (v : Der_100 g M → ℂ) :
    eval_period_polynomial v (polynomial_data_of_derivation ℓ i) = (∏ t, v (i.1.1 t)) * v i.2 ^ ℓ := by
  simp [polynomial_data_of_derivation, eval_period_polynomial, map_prod]

private theorem theta_monomial_eq_rank_mul_pow {M : ℕ} (ℓ : ℕ)
    (i : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ} × Der_100 g M) :
    polynomial_index_hom g M (polynomial_data_of_derivation ℓ i) = (rank_reindex_matrix M i.1.1).1 * theta_constant M i.2 ^ ℓ := by
  rw [rank_reindex_matrix, SubmonoidClass.coe_finsetProd]
  simp [polynomial_data_of_derivation, polynomial_index_hom, map_prod]

private theorem uniform_theta_coordinate_bound {M : ℕ} [DecidableEq (level_index g M)] {c c' C₀ : ℝ}
    (r : level_index g M → Fin g → polynomial_data_type g M) (BoundedProjectionData : level_index g M → Fin g → ℝ)
    (B : level_index g M → level_index g M → Fin g → ℝ) (hB0 : ∀ s s' j, 0 ≤ B s s' j)
    (hCs : ∀ s j τ, period_matrix_bound_1 c τ →
      ‖eval_period_polynomial (theta_value_at_level M τ) (level_polynomial_action s (r s j))‖ ≤ BoundedProjectionData s j * Real.exp (-c' * (τ j j).im / M ^ 2))
    (hB : ∀ s s' j (v : Der_100 g M → ℂ), ‖v‖ ≤ C₀ → ‖eval_period_polynomial v (level_polynomial_action s (r s' j))‖ ≤ B s s' j)
    (hC₀ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → ‖theta_value_at_level M τ‖ ≤ C₀) (s : level_index g M)
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : period_matrix_bound_1 c τ) :
    ‖eval_period_polynomial (theta_value_at_level M τ) (level_polynomial_action s (∏ s', ∏ j, r s' j))‖ ≤
      (∑ s, (∏ j, max (BoundedProjectionData s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * period_matrix_bound τ / M ^ 2) := by
  classical
  rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [map_prod, norm_prod]
  have hE : 0 ≤ Real.exp (-c' * period_matrix_bound τ / M ^ 2) := (Real.exp_pos _).le
  have hA : ∀ s, 0 ≤ (∏ j, max (BoundedProjectionData s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j := fun s =>
    mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  have h1 : ∏ j, ‖eval_period_polynomial (theta_value_at_level M τ) (level_polynomial_action s (r s j))‖ ≤
      (∏ j, max (BoundedProjectionData s j) 0) * Real.exp (-c' * period_matrix_bound τ / M ^ 2) := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-c' * period_matrix_bound τ / M ^ 2) = ∏ j, Real.exp (-c' * (τ j j).im / M ^ 2) := by
      rw [← Real.exp_sum, period_matrix_bound, Finset.mul_sum, Finset.sum_div]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
      (hCs s j τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : ∏ s' ∈ Finset.univ.erase s, ∏ j, ‖eval_period_polynomial (theta_value_at_level M τ) (level_polynomial_action s (r s' j))‖ ≤
      ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.prod_le_prod₀ (fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _) fun s' _ =>
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hB s s' j _ (hC₀ τ hτ)
  have h3 := Finset.single_le_sum (f := fun s => (∏ j, max (BoundedProjectionData s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j)
    (fun s _ => hA s) (Finset.mem_univ s)
  calc _ ≤ ((∏ j, max (BoundedProjectionData s j) 0) * Real.exp (-c' * period_matrix_bound τ / M ^ 2)) *
        ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _) hE)
    _ = ((∏ j, max (BoundedProjectionData s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * period_matrix_bound τ / M ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE

private theorem derivation_index_decidability_criterion {M : ℕ} [DecidablePred (derivation_index_compatibility (g := g) (M := M))]
    (hM : 0 < M) (h2 : 2 ∣ M) {c c' K C₁ A : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (h_ne_zero_861 : 0 ≤ A) (h_loc_10644 : complex_matrix_bound_2 g M c)
    (hei_109 : ∀ τ, period_matrix_bound_1 c τ → ∀ s : Der_100 g M, ∃ a, rank_data_compatible a s ∧
      C₁ * Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖theta_value_at_level M τ a‖)
    (h_loc_2946 : ∀ τ, period_matrix_bound_1 c τ → ∃ a : Der_100 g M, 1 / 2 ≤ ‖theta_value_at_level M τ a‖)
    {p : polynomial_data_type g M} {D ℓ n₂ : ℕ} (hn₂ : Fintype.card (Der_100 g 2) = n₂)
    (hp : p.IsWeightedHomogeneous (optional_characteristic_index g M) D)
    (h_loc_7700 : ∀ s τ, period_matrix_bound_1 c τ →
      ‖eval_period_polynomial (theta_value_at_level M τ) (level_polynomial_action s p)‖ ≤ A * Real.exp (-c' * period_matrix_bound τ / M ^ 2))
    (h_cont_126 : (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c') (x : complex_coordinate_domain g) :
    ‖(polynomial_index_hom g M p ^ (n₂ + ℓ)).1 x‖ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D *
      ‖fun i : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ} × Der_100 g M =>
        (polynomial_index_hom g M (polynomial_data_of_derivation ℓ i)).1 x‖ ^ D := by
  have scaled_root_bound := residue_character_component_is_primitive_root hM
  have h_loc_9582 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have h_loc_10270 : ‖residue_character_component M‖ = 1 := scaled_root_bound.norm'_eq_one h_loc_9582
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨Γ, hΓ⟩ := h_loc_10644 (matrix_of_coordinates x.1) x.2
  set τ := matrix_of_coordinates x.1 with h_arg_5288
  set τ' := Γ.act τ with hτ'
  set h_loc_19674 := Γ.factor τ with h_arg_14068
  set κ := x.1 none with hκ
  let h_loc_20228 : level_index g M :=
    (Γ.perm, fun a => ⟨Γ.exponent a % (8 * M ^ 2), Nat.mod_lt _ (Nat.pos_of_ne_zero h_loc_9582)⟩)
  have hθ : theta_value_at_level M τ =
      fun a => h_loc_19674 * (residue_character_component M ^ (h_loc_20228.2 a : ℕ) * theta_value_at_level M τ' (h_loc_20228.1 a)) := by
    funext a
    rw [Γ.theta_value_eq_phase_mul τ x.2 a]
    have ten_101 : residue_character_component M ^ Γ.exponent a = residue_character_component M ^ (Γ.exponent a % (8 * M ^ 2)) := by
      conv_lhs => rw [← Nat.div_add_mod (Γ.exponent a) (8 * M ^ 2), pow_add, pow_mul, scaled_root_bound.pow_eq_one,
        one_pow, one_mul]
    show _ = h_loc_19674 * (residue_character_component M ^ (Γ.exponent a % (8 * M ^ 2)) * theta_value_at_level M τ' (Γ.perm a))
    rw [ten_101]
    ring
  have hnorm : ∀ a, ‖theta_value_at_level M τ a‖ = ‖h_loc_19674‖ * ‖theta_value_at_level M τ' (Γ.perm a)‖ := by
    intro a
    simp only [hθ, norm_mul, norm_pow, h_loc_10270, one_pow, one_mul]
    rfl
  set V := eval_period_polynomial (theta_value_at_level M τ') (level_polynomial_action h_loc_20228 p) with h_arg_13208
  have hPx : (polynomial_index_hom g M p).1 x = κ ^ D * (h_loc_19674 ^ D * V) := by
    rw [theta_eval_hom_apply, ← h_arg_5288, ← hκ, eval_period_polynomial_smul hp, hθ, eval_period_polynomial_smul hp, h_arg_13208,
      eval_period_polynomial_twist]
  have h_loc_9345 : (polynomial_index_hom g M p ^ (n₂ + ℓ)).1 x = (polynomial_index_hom g M p).1 x ^ (n₂ + ℓ) :=
    map_pow (holomorphic_subalgebra.value_1 x) _ _
  have hV : ‖V‖ ≤ A * Real.exp (-c' * period_matrix_bound τ' / M ^ 2) := h_loc_7700 h_loc_20228 τ' hΓ
  let lift : Der_100 g 2 → Der_100 g M := fun t =>
    (fun j => ⟨t.1 j, by have := (t.1 j).isLt; omega⟩, fun j => ⟨t.2 j, by have := (t.2 j).isLt; omega⟩)
  choose σ' h_arg_10572 h_arg_3111 using fun t => hei_109 τ' hΓ (lift t)
  have h_loc_11853 : derivation_index_compatibility σ' := fun t j =>
    ⟨(h_arg_10572 t j).1.trans (Nat.mod_eq_of_lt (t.1 j).isLt), (h_arg_10572 t j).2.trans (Nat.mod_eq_of_lt (t.2 j).isLt)⟩
  obtain ⟨e, he⟩ := Γ.derivative_permutation_iff h2
  let σ : Der_100 g 2 → Der_100 g M := fun t => Γ.perm.symm (σ' (e.symm t))
  have hσ : derivation_index_compatibility σ := by
    rw [he σ]
    convert h_loc_11853 using 1
    funext t
    simp [σ]
  obtain ⟨a₀, ha₀⟩ := h_loc_2946 τ' hΓ
  let i₀ : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ} × Der_100 g M :=
    (⟨σ, hσ⟩, Γ.perm.symm a₀)
  have h_ne_zero_818 : ‖(polynomial_index_hom g M (polynomial_data_of_derivation ℓ i₀)).1 x‖ =
      (‖κ‖ * ‖h_loc_19674‖) ^ (n₂ + ℓ) * ((∏ t, ‖theta_value_at_level M τ' (σ' t)‖) * ‖theta_value_at_level M τ' a₀‖ ^ ℓ) := by
    rw [theta_eval_hom_apply, ← h_arg_5288, ← hκ, eval_period_polynomial_smul (weighted_homogeneous_card_add ℓ i₀),
      eval_period_monomial]
    simp only [norm_mul, norm_pow, norm_prod, hnorm, i₀, σ, Equiv.apply_symm_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hn₂]
    rw [Equiv.prod_comp e.symm (fun t => ‖theta_value_at_level M τ' (σ' t)‖), pow_add]
    ring
  have height_bound_prod : (C₁ * Real.exp (-K * period_matrix_bound τ' / M ^ 2)) ^ n₂ ≤ ∏ t, ‖theta_value_at_level M τ' (σ' t)‖ := by
    calc (C₁ * Real.exp (-K * period_matrix_bound τ' / M ^ 2)) ^ n₂
        = ∏ _t : Der_100 g 2, C₁ * Real.exp (-K * period_matrix_bound τ' / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, hn₂]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC₁.le (Real.exp_pos _).le) fun t _ => h_arg_3111 t
  have hT : 0 ≤ period_matrix_bound τ' := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-c' * period_matrix_bound τ' / M ^ 2) ^ (n₂ + ℓ) ≤ Real.exp (-K * period_matrix_bound τ' / M ^ 2) ^ (n₂ * D) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hu : 0 ≤ period_matrix_bound τ' / M ^ 2 := div_nonneg hT (pow_nonneg (Nat.cast_nonneg _) _)
    have e1 : ((n₂ + ℓ : ℕ) : ℝ) * (-c' * period_matrix_bound τ' / M ^ 2) =
        -(((n₂ + ℓ : ℕ) : ℝ) * c') * (period_matrix_bound τ' / M ^ 2) := by ring
    have e2 : ((n₂ * D : ℕ) : ℝ) * (-K * period_matrix_bound τ' / M ^ 2) = -(D * n₂ * K) * (period_matrix_bound τ' / M ^ 2) := by
      push_cast
      ring
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_right h_cont_126 hu
    linarith
  have hy : 0 ≤ ‖κ‖ * ‖h_loc_19674‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h_loc_18884 : (0 : ℝ) ≤ (1 / 2) ^ ℓ := pow_nonneg (by norm_num) _
  have h_le_2504 : (‖κ‖ * ‖h_loc_19674‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * period_matrix_bound τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) ≤
      ‖(polynomial_index_hom g M (polynomial_data_of_derivation ℓ i₀)).1 x‖ := by
    rw [h_ne_zero_818]
    exact mul_le_mul_of_nonneg_left (mul_le_mul height_bound_prod (pow_le_pow_left₀ (by norm_num) ha₀ ℓ)
      h_loc_18884 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hy _)
  have hC : 0 ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D :=
    div_nonneg (pow_nonneg h_ne_zero_861 _) (pow_nonneg (mul_nonneg (pow_nonneg hC₁.le _) h_loc_18884) _)
  have h_loc_24493 : 0 ≤ (‖κ‖ * ‖h_loc_19674‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * period_matrix_bound τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) :=
    mul_nonneg (pow_nonneg hy _) (mul_nonneg (pow_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) _) h_loc_18884)
  calc ‖(polynomial_index_hom g M p ^ (n₂ + ℓ)).1 x‖ = ((‖κ‖ * ‖h_loc_19674‖) ^ D * ‖V‖) ^ (n₂ + ℓ) := by
        rw [h_loc_9345, hPx, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
    _ ≤ ((‖κ‖ * ‖h_loc_19674‖) ^ D * (A * Real.exp (-c' * period_matrix_bound τ' / M ^ 2))) ^ (n₂ + ℓ) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hy D) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hV (pow_nonneg hy D)) _
    _ = (‖κ‖ * ‖h_loc_19674‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-c' * period_matrix_bound τ' / M ^ 2) ^ (n₂ + ℓ) := by
        ring
    _ ≤ (‖κ‖ * ‖h_loc_19674‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-K * period_matrix_bound τ' / M ^ 2) ^ (n₂ * D) :=
        mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad (mul_nonneg (pow_nonneg hy _) (pow_nonneg h_ne_zero_861 _))
    _ = A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ((‖κ‖ * ‖h_loc_19674‖) ^ (n₂ + ℓ) *
          ((C₁ * Real.exp (-K * period_matrix_bound τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ)) ^ D := by
        field_simp
        ring
    _ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ‖(polynomial_index_hom g M (polynomial_data_of_derivation ℓ i₀)).1 x‖ ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_loc_24493 h_le_2504 D) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm (fun i : {σ : Der_100 g 2 → Der_100 g M // derivation_index_compatibility σ} ×
          Der_100 g M => (polynomial_index_hom g M (polynomial_data_of_derivation ℓ i)).1 x) i₀) D) hC

private theorem homogeneous_integral_relation {R ι : Type*} [CommRing R] [Algebra ℚ R] (I : Ideal R) (F : ι → R)
    (hF : ∀ i, F i ∈ I) {P : R} {m T : ℕ} (hT : 0 < T) (Q : ℕ → MvPolynomial ι ℚ)
    (hQ : ∀ j, (Q j).IsHomogeneous (j * T))
    (heq : P ^ m + ∑ j ∈ Finset.range m, aeval F (Q (m - j)) * P ^ j = 0) : P ^ m ∈ I := by
  have h_mem_1752 : ∀ n, 0 < n → aeval F (Q n) ∈ I := fun n hn => by
    have hmem : Q n ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial ι ℚ)) := by
      rw [mem_ideal_span_X_image]
      intro mm hmm
      by_contra eva_108
      push Not at eva_108
      have h0 : mm = 0 := Finsupp.ext fun i => eva_108 i (Set.mem_univ i)
      have h1 := hQ n (mem_support_iff.mp hmm)
      rw [h0, map_zero] at h1
      exact Nat.mul_ne_zero hn.ne' hT.ne' h1.symm
    have h := Ideal.mem_map_of_mem (aeval F) hmem
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at h
    refine Ideal.span_le.2 ?_ (by simpa only [aeval_X] using h)
    rintro _ ⟨i, rfl⟩
    exact hF i
  rw [eq_neg_of_add_eq_zero_left heq]
  exact I.neg_mem (I.sum_mem fun j hj => I.mul_mem_right _ (h_mem_1752 _ (by simp at hj; omega)))

theorem exists_weighted_homogeneous_family {g' M : ℕ} {c : ℝ} (hg : 1 ≤ g')
    (hL : finite_size_condition (g' + 1) c M) (hF : ∀ g'' ≤ g' + 1, derivation_rank_condition g'' M) :
    ∀ r : level_index (g' + 1) M → Fin (g' + 1) → polynomial_data_type (g' + 1) M,
      (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (optional_characteristic_index (g' + 1) M) d) →
      (∀ s j, coordinate_specialization_3 M j (level_polynomial_action s (r s j)) = 0) →
      (⟨polynomial_index_hom (g' + 1) M (∏ s, ∏ j, r s j), polynomial_index_mem_subalgebra M _⟩ : rational_polynomial_subalgebra (g' + 1) M) ∈
        (Ideal.span (Set.range fun σ : {σ : Der_100 (g' + 1) 2 → Der_100 (g' + 1) M //
          derivation_index_compatibility σ} => rank_reindex_matrix M σ.1)).radical := by
  classical
  have hc := hL.pos_of_finite_size
  have hM := hL.localized_indicator_weight_sub_eq
  have h4 := hL.four_divides_size
  have hA := hL.matrix_bound_of_finite_size
  obtain ⟨-, -, -, hBI, -⟩ := hF (g' + 1) le_rfl
  obtain ⟨c', hc', h_loc_18716⟩ := exists_period_bound_of_specialization g' hc
  obtain ⟨K, hK, h_loc_16619⟩ := exists_representative_exponential_bound (g' + 1) hc
  obtain ⟨C₀, hC₀⟩ := exists_uniform_theta_bound_1 (g' + 1) hc
  intro r hhom exists_weighted_homogeneous_monic_relation
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have h_loc_9582 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  obtain ⟨C₁, hC₁, hei_109⟩ := h_loc_16619 M hM hL.half_size_condition h2
  have h_loc_2946 := exists_theta_value_norm_ge_half (Nat.le_of_dvd hM h2) hA
  choose d hd using hhom
  have hp : (∏ s, ∏ j, r s j).IsWeightedHomogeneous (optional_characteristic_index (g' + 1) M) (∑ s, ∑ j, d s j) :=
    IsWeightedHomogeneous.prod _ _ _ fun s _ => IsWeightedHomogeneous.prod _ _ _ fun j _ => hd s j
  set Pm : rational_polynomial_subalgebra (g' + 1) M := ⟨polynomial_index_hom (g' + 1) M (∏ s, ∏ j, r s j), polynomial_index_mem_subalgebra M _⟩
    with h_loc_542
  rcases Nat.eq_zero_or_pos (∑ s, ∑ j, d s j) with hD0 | hlt_101
  ·
    obtain ⟨s₀⟩ : Nonempty (level_index (g' + 1) M) := ⟨(1, fun _ => ⟨0, Nat.pos_of_ne_zero h_loc_9582⟩)⟩
    have has_matrix_derivative_at_ratio : d s₀ 0 = 0 :=
      Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 hD0) s₀ (Finset.mem_univ _)) 0 (Finset.mem_univ _)
    have hr0 := hd s₀ 0
    rw [has_matrix_derivative_at_ratio] at hr0
    have h0 : polynomial_index_hom (g' + 1) M (r s₀ 0) = 0 := index_hom_eq_zero_of_level_action s₀ 0 hr0 (exists_weighted_homogeneous_monic_relation s₀ 0)
    have hP0 : Pm = 0 := by
      refine Subtype.ext ?_
      show polynomial_index_hom (g' + 1) M (∏ s, ∏ j, r s j) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    rw [hP0]
    exact Ideal.zero_mem _
  generalize hD : ∑ s, ∑ j, d s j = D at hp hlt_101
  generalize hn₂ : Fintype.card (Der_100 (g' + 1) 2) = n₂
  have h_lt_717 : 0 < n₂ := hn₂ ▸ Fintype.card_pos
  choose BoundedProjectionData hCs using fun (s : level_index (g' + 1) M) (j : Fin (g' + 1)) =>
    h_loc_18716 M hM j _ (d s j) (level_action_weighted_homogeneous s (hd s j)) (exists_weighted_homogeneous_monic_relation s j)
  choose B hB0 hB using fun (s s' : level_index (g' + 1) M) (j : Fin (g' + 1)) =>
    period_polynomial_bounded_on_ball (level_polynomial_action s (r s' j)) C₀
  have h_ne_zero_861 : 0 ≤ ∑ s, (∏ j, max (BoundedProjectionData s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c' := by
    refine ⟨⌈(D : ℝ) * n₂ * K / c'⌉₊, ?_⟩
    have h := Nat.le_ceil ((D : ℝ) * n₂ * K / c')
    rw [div_le_iff₀ hc'] at h
    have : (0 : ℝ) ≤ n₂ * c' := mul_nonneg (Nat.cast_nonneg _) hc'.le
    push_cast
    nlinarith
  have hbound := derivation_index_decidability_criterion hM h2 hc hC₁ h_ne_zero_861 (hL.matrix_size_of_le le_rfl) hei_109 h_loc_2946 hn₂ hp
    (fun s τ hτ => uniform_theta_coordinate_bound r BoundedProjectionData B hB0 hCs hB (hC₀ M) s hτ) hℓ
  have complex_function_pairing : ∀ i : {σ : Der_100 (g' + 1) 2 → Der_100 (g' + 1) M // derivation_index_compatibility σ} ×
      Der_100 (g' + 1) M, period_degree_condition (n₂ + ℓ) (polynomial_index_hom (g' + 1) M (polynomial_data_of_derivation ℓ i)) := by
    intro i
    rw [← hn₂]
    exact period_degree_of_homogeneous (weighted_homogeneous_card_add ℓ i)
  obtain ⟨m, Q, hQ, heq⟩ := hBI _ (n₂ + ℓ) D (fun i => polynomial_index_hom (g' + 1) M (polynomial_data_of_derivation ℓ i))
    (polynomial_index_hom (g' + 1) M (∏ s, ∏ j, r s j) ^ (n₂ + ℓ)) (fun i => ⟨polynomial_index_mem_subalgebra M _, complex_function_pairing i⟩)
    (by omega) (pow_mem (polynomial_index_mem_subalgebra M _) _) ((period_degree_of_homogeneous hp).pow' _)
    ⟨_, hbound⟩
  let F' : {σ : Der_100 (g' + 1) 2 → Der_100 (g' + 1) M // derivation_index_compatibility σ} ×
      Der_100 (g' + 1) M → rational_polynomial_subalgebra (g' + 1) M :=
    fun i => ⟨polynomial_index_hom (g' + 1) M (polynomial_data_of_derivation ℓ i), polynomial_index_mem_subalgebra M _⟩
  have hF' : ∀ i, F' i = rank_reindex_matrix M i.1.1 *
      ⟨theta_constant M i.2, derivation_matrix_mem M i.2⟩ ^ ℓ := fun i =>
    Subtype.ext (by push_cast; exact theta_monomial_eq_rank_mul_pow ℓ i)
  have hcoe : ∀ q : MvPolynomial ({σ : Der_100 (g' + 1) 2 → Der_100 (g' + 1) M //
      derivation_index_compatibility σ} × Der_100 (g' + 1) M) ℚ,
      ((aeval F' q : rational_polynomial_subalgebra (g' + 1) M) : polynomial_index_space_1 (g' + 1)) =
        aeval (fun i => polynomial_index_hom (g' + 1) M (polynomial_data_of_derivation ℓ i)) q := fun q => by
    change (rational_polynomial_subalgebra (g' + 1) M).val (aeval F' q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have heq' : (Pm ^ (n₂ + ℓ)) ^ m + ∑ j ∈ Finset.range m, aeval F' (Q (m - j)) * (Pm ^ (n₂ + ℓ)) ^ j = 0 := by
    apply Subtype.val_injective
    push_cast [hcoe]
    exact heq
  refine ⟨(n₂ + ℓ) * m, ?_⟩
  rw [pow_mul]
  refine homogeneous_integral_relation _ F' (fun i => ?_) hlt_101 Q hQ heq'
  rw [hF' i]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.1, rfl⟩)

theorem exists_weighted_homogeneous_family_1 (hr : complex_matrix_condition) (hf : eventual_level_conditions_at_multiples_of_four) (g' : ℕ) (hg : 1 ≤ g') :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
      ∀ r : level_index (g' + 1) M → Fin (g' + 1) → polynomial_data_type (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (optional_characteristic_index (g' + 1) M) d) →
        (∀ s j, coordinate_specialization_3 M j (level_polynomial_action s (r s j)) = 0) →
        (⟨polynomial_index_hom (g' + 1) M (∏ s, ∏ j, r s j), polynomial_index_mem_subalgebra M _⟩ : rational_polynomial_subalgebra (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : Der_100 (g' + 1) 2 → Der_100 (g' + 1) M //
            derivation_index_compatibility σ} => rank_reindex_matrix M σ.1)).radical := by
  classical
  obtain ⟨c, M₀, hL⟩ := eventually_finite_size_of_matrix_condition hr (g' + 1)
  choose Mf hMf using hf
  refine ⟨M₀ + ∑ i ∈ Finset.range (g' + 2), Mf i, fun M hM h_loc_3537 h4 => ?_⟩
  refine exists_weighted_homogeneous_family hg (hL M (by omega) hM h4) fun g'' h_loc_24954 => ?_
  have h := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega : g'' < g' + 2))
  exact hMf g'' M hM (by omega) h4

end w_arith.AbelianHeights_1
