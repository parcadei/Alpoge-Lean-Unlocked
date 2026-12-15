import P.PolynomialBoundAddSmul_M31021
import P.ExistsPolynomialRelationsOfIntegral_M62279
import P.ValueDirectSumGeLogCard_M02817
import P.ValuationComparisonOfLocalAgreement_M26660

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem reindexed_submatrix_left {g₁ r₁ : ℕ} {T : WittCoordinateLift (g₁ + g + (r₁ + r))} (h : T.IsSymm)
    (o : ∀ i j, T (cone_add_add_swap g₁ r₁ g r (.inl i)) (cone_add_add_swap g₁ r₁ g r (.inr j)) = 0) : T = polynomial_sum_bound (T.submatrix
      (cone_add_add_swap g₁ r₁ g r ∘ .inl) (cone_add_add_swap g₁ r₁ g r ∘ .inl)) (T.submatrix (cone_add_add_swap g₁ r₁ g r ∘ .inr) (cone_add_add_swap g₁ r₁ g r ∘ .inr)) := by
  have o' := fun i j => (h.apply _ _).trans (o i j)
  ext i j
  obtain ⟨i | i, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective j <;>
    simp [o, o', polynomial_sum_bound]
theorem polynomial_sum_differential {g₁ r₁ : ℕ} {κ : Type} {d : ℂ → κ → ℂ} {U : ℂ → WittCoordinateLift (g + r)} {Δ : WittCoordinateLift (g + r)} (h : polynomial_coordinate_transform d U Δ)
    (s : WittCoordinateLift (g₁ + r₁)) : polynomial_coordinate_transform d (fun t => polynomial_sum_bound s (U t)) (polynomial_sum_bound 0 Δ) := fun P hP => by
  choose q hq using fun x => show ∃ q : MvPolynomial (κ ⊕ double_block_equiv (g + r)) ℂ, ∀ t T, eval (Sum.elim (d t) (zpow_mul_mem_padic_int_iff T)) q =
      Sum.elim (d t) (zpow_mul_mem_padic_int_iff (polynomial_sum_bound s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [polynomial_sum_bound, zpow_mul_mem_padic_int_iff]⟩, ⟨0, by simp [polynomial_sum_bound, zpow_mul_mem_padic_int_iff]⟩, ⟨0, by simp [polynomial_sum_bound, zpow_mul_mem_padic_int_iff]⟩,
      ⟨X (.inr (i, j)), by simp [polynomial_sum_bound, zpow_mul_mem_padic_int_iff]⟩]
  simpa only [eval_bind_2, hq, polynomial_bound_add_smul] using h (bind₁ q P) fun t ht => by simpa only [eval_bind_2, hq] using hP t ht
theorem image_subspace_le_evaluation {n : ℕ} (𝔥 : Lie n) (T : WittCoordinateLift n) :
    Submodule.span ℂ ((fun A : upper_half_plane_relation n ℂ => derivation_to_triples T * A * stacked_period_matrix T) '' exists_uniform_bound_of_small_sq_integral 𝔥) ≤ eval_eq_sum_of_degree_cover 𝔥 T := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun A hA => ?_)
  induction hA using Submodule.span_induction with
  | mem x hx => exact hx.elim fun A h => Submodule.subset_span ⟨A, h.1, h.2 ▸ rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [Matrix.mul_add, Matrix.add_mul] using add_mem hx hy
  | smul t x _ hx => simpa using Submodule.smul_mem _ t hx
theorem filtered_section_comparison (b : ComplexMatrixHypotheses) {M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c₀ 𝒯) {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲}
    {V : Set (WittCoordinateLift (g + r))} (hV : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V) {Z : FilteredRationalSection g r M 𝔲} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (h : ∀ P k, P.IsHomogeneous k → (∀ T ∈ V ∩ Z.Z, eval (co M T) P = 0) → eval (co M T) P = 0) : T ∈ V ∩ Z.Z := by
  obtain ⟨𝓕, u1, mem_subfield_of_algebraic_sequence⟩ := ((((b.group_admissibility g r M _ _ hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).1
  refine ⟨mem_subfield_of_algebraic_sequence.ge ⟨hT, fun f hf => ?_⟩, hT, funext fun i => ?_⟩
  · obtain ⟨n, P, triple_sub_one_mul_eq_zero, -, rfl⟩ := u1 hf
    exact h P n triple_sub_one_mul_eq_zero fun T hT => (mem_subfield_of_algebraic_sequence.le hT.1).2 _ hf
  · have := h _ _ ((isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)) fun T hT => by
      rw [map_sub, ← monomial_formula_reindex, ← monomial_formula_reindex, hT.2.2, sub_self]
    rwa [map_sub, ← monomial_formula_reindex, ← monomial_formula_reindex, sub_eq_zero] at this

theorem parametric_matrix_valuation_bound (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) {M : ℕ} (M0 : 0 < M) {c₀ : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hg : Num_100 g M c₀ 𝒯) {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} (ha : D.NaturalScalarFamilyCondition) {V : Set (WittCoordinateLift (g + r))}
    (hV : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V) (Z : FilteredRationalSection g r M 𝔲) (g₁ r₁ : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (μ μ' : ℕ) :
    ∃ C : ℝ, ∀ s : WittCoordinateLift (g₁ + r₁), period_matrix_bound_3 c s → ∀ (k N : ℕ) (S : Finset (WittCoordinateLift (g + r))), 1 ≤ N →
      (∀ p ∈ S, period_matrix_bound_3 c p ∧ p ∈ V ∩ Z.Z ∧ D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p) = k ∧ ∃ 𝔥, SmallRangeSequence 𝔥 (polynomial_sum_bound s p) ∧ PolynomialExpressionBound 𝔥 N ∧ finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) (polynomial_sum_bound s p) = μ ∧
        matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) (polynomial_sum_bound s p) = μ' ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence 𝔥 (polynomial_sum_bound s T) → T ∈ D.map_aeval_eq_zero_of_ker_le p) → C * (N : ℝ) ^ ε < S.card →
      ∃ T : ℂ → WittCoordinateLift (g + r), T 0 ∈ S ∧ witt_curve_condition_1 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
        ∀ 𝔩, lie_subspace_compatible 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (T 0)) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (𝔩 ⊓ witt_lie_lift 𝔲 (T 0)) (T 0)) (exists_uniform_residue_bound T) := by
  classical
  obtain ⟨M', δ, β, _, m0, hf⟩ := exists_polynomial_relations_of_integral b M0 (b.adm_100 g r M _ _ hg) (W := V ∩ Z.Z) (fun _ h => h.2.1) g₁ r₁
  obtain ⟨L, _, R, hR⟩ := valuation_estimate_of_local_coordinates k (g₁ + g + (r₁ + r)) μ μ' (power_series_order_ideal (g₁ + g + (r₁ + r)) × power_series_order_ideal (g₁ + g + (r₁ + r)))
  obtain ⟨δ', hδ⟩ := Finite.exists_le fun i => (R i).totalDegree
  obtain ⟨e, ms⟩ := l.admissible_submodule_condition (g₁ + g) (r₁ + r) c hc
  obtain ⟨rk, C₁, galois_valuation_estimate⟩ := (l.admissible_matrix_differential (g₁ + g) (r₁ + r)).imp_right (· c hc)
  obtain ⟨C, matrix_reduction_of_auxiliary_bounds⟩ := b.matrix_polynomial_condition_10 (g₁ + g) (r₁ + r) M' (δ + δ' + 1) c (ε / (e + 1 : ℕ)) ((power_series_order_ideal (g₁ + g + (r₁ + r)) ×
    power_series_order_ideal (g₁ + g + (r₁ + r))) × power_series_order_ideal (g₁ + g + (r₁ + r)) × power_series_order_ideal (g₁ + g + (r₁ + r))) (L ⊕ Fin (g₁ + r₁) × Fin (g + r))
    ((power_series_order_ideal (g₁ + g + (r₁ + r)) × power_series_order_ideal (g₁ + g + (r₁ + r))) ⊕ Fin (g₁ + r₁) × Fin (g + r)) β m0 hc (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (g₁ + g + (r₁ + r) : ℕ) + (g₁ + g + (r₁ + r) : ℕ) := ⟨_, rfl⟩
  refine ⟨C * ((B * B * |C₁| + 1) * 3 ^ (e + 1)) ^ (ε / (e + 1 : ℕ)), fun s hs k N S exists_symplectic_action_with_shift hS hC => ?_⟩
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := hf s hs.1
  have red := fun p hp => ((l.analytic_continuity_1 g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1
  choose! 𝔥 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack using fun p hp => (hS p hp).2.2.2
  choose! H Λ evr_100 blm_100 def_100 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ Y : ℝ, 1 ≤ Y ∧ (∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ Y) ∧ Y = 3 ^ (e + 1) * N ^ (e + 1) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 exists_symplectic_action_with_shift
    rw [← mul_pow]
    exact ⟨_, one_le_pow₀ (by linarith), fun z h => le_trans (by exact_mod_cast h) ((pow_le_pow_left₀ (by positivity)
      (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans (pow_le_pow_right₀ (by linarith) e.le_succ)), rfl⟩
  have distinguished_value_2 : Y ≤ (B * B * |C₁| + 1) * Y := le_mul_of_one_le_left (by linarith)
    (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)))
  let σ := cone_add_add_swap g₁ r₁ g r
  have pr : ∀ p, (polynomial_sum_bound s p).submatrix (σ ∘ .inr) (σ ∘ .inr) = p := fun p => by ext i j; simp [polynomial_sum_bound, σ]
  have off : ∀ p i j, zpow_mul_mem_padic_int_iff (polynomial_sum_bound s p) (σ (.inl i), σ (.inr j)) = 0 := fun p i j => by simp [polynomial_sum_bound, σ, zpow_mul_mem_padic_int_iff]
  have dt : ∀ p ∈ S, exists_limit_polynomial_system (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = exists_uniform_bound_of_small_sq_integral (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (blm_100 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (zpow_mul_mem_padic_int_iff (polynomial_sum_bound s p))) (R i) = 0) →
      SmallRangeSequence (𝔥 p') (polynomial_sum_bound s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', le_one_sub_inv_mul p' hp']; exact (hR' p' hp' _).1.1 h)
  obtain ⟨_, h1, _, h2, T, d, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, ⟨t₀, valuation_extension_of_approximation, polynomial_reduction_of_finite_count⟩, polynomial_criterion_of_valuation_bounds⟩ := matrix_reduction_of_auxiliary_bounds _ (S.image (polynomial_sum_bound s))
    (fun P x => H (P.submatrix (σ ∘ .inr) (σ ∘ .inr)) x.1 x.2.1 x.2.2) f
    (Sum.elim R fun x => X (.inr (σ (.inl x.1), σ (.inr x.2)))) (mixed_anticommutator_eq_scaled_delta.trans distinguished_value_2) (fun i => (f1 i).trans (by omega))
    (Sum.rec (fun i => (hδ i).trans (by omega)) fun _ => (totalDegree_X _).trans_le (by omega))
    (Finset.forall_mem_image.2 fun p hp => by
      simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, off, implies_true, and_true]
      exact ⟨red p hp, f2 p (hS p hp).2.1, (hR' p hp _).1.2 ⟨(a3 p hp).le, (le_one_sub_inv_mul p hp).le⟩,
        fun x => (y2 _ (evr_100 p hp _ _ _).1).trans distinguished_value_2⟩)
    (Finset.forall_mem_image.2 fun p' hp' => ⟨Sum.elim (fun x j => Λ p' x (.inr j.2) (.inl j.1))
      fun x => Pi.single (σ (.inl x.1), σ (.inr x.2)) 1, by
        simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, coordinate_eq_block_trace, Pi.single_apply, Int.cast_ite, Int.cast_one,
          Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, (hR' p' hp' _).1]
        refine ⟨⟨fun x j => (y2 _ (evr_100 p' hp' _ _ _).2).trans distinguished_value_2, fun x j => by split_ifs <;> simp <;> linarith⟩,
          fun Δ T _ _ h h' => ⟨?_, fun x => (congrArg₂ (· + ·) (h'.2 x) (h.2 x)).trans (add_zero _)⟩,
          Finset.forall_mem_image.2 fun p hp h => ⟨fun x => ?_, fun x => by rw [off, norm_zero]; linarith⟩⟩
        · obtain ⟨a, b⟩ := (rk _ _ (a1 p' hp')).2.1 T Δ ((def_100 p' hp' _).2 h.1)
          rw [a, b]
          exact h'.1
        obtain ⟨W, tez_100, twm_100⟩ := galois_valuation_estimate _ _ (red p hp) (ad p hp p' hp' ((hR' p' hp' _).1.2 h.1))
        have := valuation_comparison_of_local_agreement (Y := fromBlocks 0 (polynomial_sum_bound s p) 0 0 - W) (fun i j => y2 _ (evr_100 p' hp' x i j).2)
          fun i j => (twm_100 i j).trans (le_abs_self _)
        rw [Matrix.mul_sub, trace_sub, (def_100 p' hp' W).1 tez_100 x, sub_zero, ← hB] at this
        linarith⟩) (by
      rw [Finset.card_image_of_injective (f := polynomial_sum_bound s) _ fun p q e => by rw [← pr p, e, pr], h_le_4472, ← mul_assoc _ _ (_ ^ _),
        Real.mul_rpow (mul_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)) zero_le_one) (by positivity))
          (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg, mul_div_cancel₀ _ (by positivity),
        ← mul_assoc]
      exact hC)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 h1) (Finset.mem_image.1 h2)
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  clear matrix_reduction_of_auxiliary_bounds ms galois_valuation_estimate hC f1 f2 hf hδ evr_100 def_100 y2 distinguished_value_2 h1 h2
  simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, Prod.forall] at integer_ring_criterion_of_saturation polynomial_criterion_of_valuation_bounds
  obtain ⟨U', U, h_arg_8836, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero, rfl, d1⟩ : ∃ U' U, DifferentiablePointGerm (exists_uniform_residue_bound U') ∧ DifferentiablePointGerm (exists_uniform_residue_bound U) ∧ U' 0 = s ∧ U 0 = p ∧
      ∀ t ∈ ball (0 : ℂ) 1, T t = polynomial_sum_bound (U' t) (U t) :=
    ⟨fun t => (T t).submatrix (σ ∘ .inl) (σ ∘ .inl), fun t => (T t).submatrix (σ ∘ .inr) (σ ∘ .inr), fun x => c1.1 (_, _),
      fun x => c1.1 (_, _), by ext i j; simp [curve_point_vanishing_of_fiber_hypotheses, polynomial_sum_bound, σ], by ext i j; simp [curve_point_vanishing_of_fiber_hypotheses, polynomial_sum_bound, σ],
      fun t ht => reindexed_submatrix_left (c1.2 t ht).1 (polynomial_criterion_of_valuation_bounds t ht).2.2⟩
  have d2 := fun t ht => ((l.analytic_continuity_1 g₁ r₁ g r).1 (U' t) (U t)).1.1 (by rw [← d1 t ht]; exact c1.2 t ht)
  have d3 := fun t ht => map_ring_bifiltration_exp_mul_exp _ (d2 t ht).1 _ (d2 t ht).2 (by rw [← d1 t ht]; exact (polynomial_criterion_of_valuation_bounds t ht).1)
  replace d1 : ∀ t ∈ ball (0 : ℂ) 1, T t = polynomial_sum_bound s (U t) := fun t ht => by
    rw [d1 t ht, constant_on_ball_of_arithmetic_orbit h_arg_8836 (fun t ht => (d3 t ht).1) t ht, derivation_six_eq_zero]
  refine ⟨U, hp, ⟨valuation_bound_of_zero_free_polydisc, fun t ht => (d2 t ht).2⟩, fun t ht => filtered_section_comparison b hg hV (d2 t ht).2 (d3 t ht).2,
    ⟨t₀, valuation_extension_of_approximation, fun h => polynomial_reduction_of_finite_count (by rw [d1 t₀ valuation_extension_of_approximation, h])⟩, fun 𝔩 e1 e2 => family_growth_of_difference_mem G c2 valuation_bound_of_zero_free_polydisc curve_point_bound_of_auxiliary_bounds (U := eval_eq_sum_of_degree_cover (𝔩 ⊓ witt_lie_lift 𝔲 (U 0)) (U 0))
      fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← integer_ring_criterion_of_saturation, ← curve_point_vanishing_of_fiber_hypotheses]; exact (polynomial_criterion_of_valuation_bounds 0 z0).2.1 i
  obtain ⟨𝔨, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := (l.analytic_continuity_1 g₁ r₁ g r).2.2.1 _ _ _ g1
  have polynomial_bound_of_joint_filtration := dist_le_of_observable_family_close.finrank_eq_lift_bound l ha (hS _ hp).1.1
  have determinant_bounds_of_local_subgroups := dist_le_of_observable_family_close.finrank_eq_lift_bound l ha (hS _ hp').1.1
  rw [(hS _ hp).2.2.1] at polynomial_bound_of_joint_filtration
  rw [(hS _ hp').2.2.1] at determinant_bounds_of_local_subgroups
  rw [((l.analytic_continuity_2 g r _ _ e1).2.2.2.1 _ ((((l.module_condition_1 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.exists_spanning_field_generators l)).2.2.1]
  refine ⟨difference_mem_degree_cover l h e1 e2, analytic_chart_valuation_comparison G l D g2 (hS _ hp').1.1 (fun T hT => iterate_two_pow_le_ack p' hp' T hT.1 (lift_compatibility_of_intertwining.le hT)) (determinant_bounds_of_local_subgroups.symm.trans polynomial_bound_of_joint_filtration)
    ((level_subgroup_of_matrix_and_polynomial Δ).2 (image_subspace_le_evaluation _ _ ?_))⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((shifted_commutator_sandwich_eq_zero _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (polynomial_sum_bound 0 Δ) (fun i => by
      rw [← integer_ring_criterion_of_saturation]
      exact polynomial_sum_differential h s (R i) fun t ht => by simpa only [← d1 t ht] using (polynomial_criterion_of_valuation_bounds t ht).2.1 i) _ g1.2.2 mul_106
  rwa [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Submodule.smul_mem_iff _ (by simp)] at this
end N
end is_admissible_matrix
