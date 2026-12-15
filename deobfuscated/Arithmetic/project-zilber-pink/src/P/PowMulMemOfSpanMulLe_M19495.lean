import P.EventuallyConstantAdjoinOfUltralimit_M58628

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.J
open finite_scale_index ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Matrix Metric MvPolynomial
open finite_scale_index.fib_100.BoundedMatrixComparison (transfer_inl transfer_inr mem_product_domain_iff product_coordinates transfer_eval_product_index)
open SiegelGeometry (HomogeneousEliminationData DifferentiablePointGerm complex_family_growth)
open is_admissible_matrix (polynomial_sum_bound bounded_doubled_coordinates laurent_series_compatible cone_add_add_swap ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100 homogeneous_ideal_vanishes_smul)
open is_admissible_matrix.N (closed_subset mem_of_closed_of_elimination polarization_symm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {κ S : Type}

theorem tendsto_minor_invariant {f : ℂ → κ → ℂ} {m n : ℕ} (h : complex_family_growth m f) (u : m ≤ n) : complex_family_growth n f := fun j =>
  let ⟨P, a, b⟩ := h (j ∘ Fin.castLE (Nat.succ_le_succ u))
  ⟨rename (Fin.castLE (Nat.succ_le_succ u)) P, fun e => a (rename_injective _ (Fin.castLE_injective _) (e.trans (map_zero _).symm)),
    fun t m => (eval_rename _ _ _).trans (b t m)⟩
theorem finite_polynomial_value_bound : Countable (SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n) :=
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (transform_compatible B.D.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (matrix_transformation_group B.D.n) := Units.val_injective.countable
  inferInstance
def CartierOperator (Θ : B.P r → κ → ℂ) (𝔲 : is_admissible_matrix.Sub r) (PP : Finset (matrix_transformation_group B.D.n)) (c : ℝ) (Q : S → ℕ → B.P r → Prop) : Prop :=
  ∀ (f : Finset (MvPolynomial κ ℂ)) (ε : ℝ), (∀ P ∈ f, ∃ e, P.IsHomogeneous e) → 0 < ε → ∃ C : ℝ, ∀ s (k N : ℕ) (F : Finset (B.P r)),
    1 ≤ N → (∀ p ∈ F, ReductionCompatible PP c p ∧ (∀ P ∈ f, eval (Θ p) P = 0) ∧ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ ε < F.card →
    ∃ x : ℂ → B.P r, PowerSeriesIntegralModel x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ P ∈ f, eval (Θ (x t)) P = 0) ∧
      ∀ l, lie_subspace_compatible l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift 𝔲 (x 0)) (x 0)) fun t => smooth_transition_chain_rule (x t)
theorem ReductionCompatible.pow_mul_mem_of_span_mul_le {PP c} {p : B.P r} (h : ReductionCompatible PP c p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
variable (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {PP : Finset (matrix_transformation_group B.D.n)} {c : ℝ}
include a l1 auxiliary_polynomial_substitution_1
theorem auxiliary_set_subset_lift {Θ : B.P r → κ → ℂ} (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε → OrthogonalParitySystem Θ β δ ε {p | ReductionCompatible PP c p}) :
    CartierOperator Θ 𝔲 PP c fun (_ : Unit) N p => ∃ l, SmallRangeSequence l p ∧ PolynomialExpressionBound l N ∧ analytic_sequence_of_auxiliary_hypotheses l p ⊆ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p := fun f ε hf hε => by
  choose e he using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le e
  refine (h f δ ε hε).imp fun C h _ k N F n1 hF hc => ?_
  choose! l evr_100 blm_100 def_100 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', u, x, u1, rfl, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h N F l (↑) n1 (fun P => ⟨_, hδ P, he P⟩)
    (fun p m => ⟨(hF p m).1, evr_100 p m, blm_100 p m, fun P => (hF p m).2.1 P P.2⟩) hc
  have L := (l1 g r B).2
  obtain ⟨power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := ((L _ _).2 ((L _ _).1 (evr_100 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, fun t w P v => mem_subfield_of_algebraic_sequence t w ⟨P, v⟩, fun k v w => tendsto_minor_invariant (triple_sub_one_mul_eq_zero k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, le_mul_pow_succ_of_div_le⟩ := And.intro (analytic_set_eq_inter a v power_growth_estimate_of_le_pow) (analytic_set_eq_inter a v ((L _ _).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 _ (hF _ m).1.pow_mul_mem_of_span_mul_le).1).1)
  refine valuation_bound_antitone l1 v1 v3 ?_
  rw [v2, le_mul_pow_succ_of_div_le, polynomial_bound_by_sixth_power, ← sta_101 a l1 auxiliary_polynomial_substitution_1 (hF _ m').1.pow_mul_mem_of_span_mul_le (def_100 p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (def_100 p' m')
omit l1 auxiliary_polynomial_substitution_1
variable {B₂ : PeriodDomainRepresentation (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : fib_100.analytic_polynomial_principle e) [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝒯 h_arg_14064}
omit a in
theorem automorphy_factor_injective {s p s' p' : B.P r} (h : sec_103 e s p = sec_103 e s' p') : s = s' ∧ p = p' :=
  let ⟨u, v⟩ := polynomial_sum_injective (congrArg Prod.fst h)
  let ⟨u', v'⟩ := (fib_100.BoundedMatrixComparison.pair_eq_pair_iff_1 _ _ _ _).1 (congrArg Prod.snd h)
  ⟨Prod.ext u u', Prod.ext v v'⟩
include q
theorem exists_polynomial_relations_of_integral {α : Type} [Fintype α] {η : SiegelGeometry.WittCoordinateLift (g + r) → α → ℂ} (n1 : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, η T ≠ 0) (s1 : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r,
    ∀ T' ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (η T) (η T') → ∃ γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, T' = SiegelGeometry.arithmeticAction_1 γ.1 T) (hb : B.D.Base M θ h_arg_14064) {f : Finset (MvPolynomial (α × κ) ℂ)} (hf : ∀ P ∈ f, ∃ e, P.IsHomogeneous e) :
    ∃ (β : Type) (_ : Fintype β) (δ : ℕ), ∀ s ∈ B.X r, ∃ f₂ : β → MvPolynomial _ ℂ, (∀ k, ∃ e ≤ δ, (f₂ k).IsHomogeneous e) ∧
      (∀ p, (∀ P ∈ f, eval (exists_generators_with_coordinate_ratios η θ p) P = 0) → ∀ k, eval (exists_generators_with_coordinate_ratios (paired_theta_value η) (fib_100.exists_generators_with_coordinate_ratios e θ θ) (sec_103 e s p)) (f₂ k) = 0) ∧
      ∀ z ∈ B₂.X (r + r), (∀ k, eval (exists_generators_with_coordinate_ratios (paired_theta_value η) (fib_100.exists_generators_with_coordinate_ratios e θ θ) z) (f₂ k) = 0) → ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z = sec_103 e s' p ∧
        (∃ γ : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n, aeval_preserves_congruence γ.1 γ.2 s = s') ∧ ∀ P ∈ f, eval (exists_generators_with_coordinate_ratios η θ p) P = 0 := by
  choose d hd using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le d
  obtain ⟨ι, e1⟩ : ∃ ι : α × κ → α × κ → _, ∀ (s p : B.P r) i j, exists_generators_with_coordinate_ratios (paired_theta_value η) (fib_100.exists_generators_with_coordinate_ratios e θ θ) (sec_103 e s p) (ι i j) =
      exists_generators_with_coordinate_ratios η θ s i * exists_generators_with_coordinate_ratios η θ p j := ⟨fun i j => (some (i.1, j.1), i.2, j.2), fun s p i j => by
    simp only [exists_generators_with_coordinate_ratios, sec_103, paired_theta_value, recover_witt_coordinate, block_projection_glue, fib_100.exists_generators_with_coordinate_ratios, frame_matrix_inl, frame_right_apply, Option.elim]
    ring⟩
  have e2 : ∀ (s p : B.P r) i (P : f), eval (exists_generators_with_coordinate_ratios (paired_theta_value η) (fib_100.exists_generators_with_coordinate_ratios e θ θ) (sec_103 e s p)) (rename (ι i) P.1) =
      exists_generators_with_coordinate_ratios η θ s i ^ d P * eval (exists_generators_with_coordinate_ratios η θ p) P.1 := fun s p i P => by
    rw [eval_rename, show exists_generators_with_coordinate_ratios (paired_theta_value η) (fib_100.exists_generators_with_coordinate_ratios e θ θ) (sec_103 e s p) ∘ ι i = exists_generators_with_coordinate_ratios η θ s i • exists_generators_with_coordinate_ratios η θ p from funext (e1 s p i), homogeneous_ideal_vanishes_smul (hd P)]
  have n0 : ∀ p ∈ B.X r, ∃ i, exists_generators_with_coordinate_ratios η θ p i ≠ 0 := fun p h =>
    let ⟨i, u⟩ := Function.ne_iff.1 (n1 _ h.1); let ⟨j, v⟩ := Function.ne_iff.1 (hb.model.ne _ h.2); ⟨(i, j), mul_ne_zero u v⟩
  refine ⟨(κ × κ) ⊕ ((α × κ) × f) ⊕ (α × κ) × (α × κ) × α × κ, inferInstance, δ + 1, fun s hs => ⟨Sum.elim (fun j => X (none, j)) (Sum.elim
      (fun i => rename (ι i.1) i.2.1) fun i => C (exists_generators_with_coordinate_ratios η θ s i.1) * X (ι i.2.1 i.2.2) - C (exists_generators_with_coordinate_ratios η θ s i.2.1) * X (ι i.1 i.2.2)),
    ?_, fun p m => ?_, ?_⟩⟩
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [⟨1, le_add_self, isHomogeneous_X _ _⟩, ⟨_, (hδ i.2).trans le_self_add, (hd i.2).rename_isHomogeneous⟩,
      ⟨1, le_add_self, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩]
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1]
    · simp only [exists_generators_with_coordinate_ratios, paired_theta_value, sec_103, recover_witt_coordinate, block_projection_glue, Option.elim, if_true, zero_mul]
    · rw [e2, m _ i.2.2, mul_zero]
    · ring
  rintro ⟨T, y⟩ w u
  obtain ⟨y, y', rfl⟩ := exists_frame_coordinates e y
  obtain ⟨v2, v3⟩ := (q.2.1 _ _).1 w.2
  obtain ⟨T, T', rfl⟩ : ∃ s p, T = polynomial_sum_bound s p := ⟨_, _, by_contra fun v => by
    obtain ⟨⟨i, le_mul_pow_succ_of_div_le⟩, j, integer_height_one_prime⟩ := And.intro (Function.ne_iff.1 (hb.model.ne _ v2)) (Function.ne_iff.1 (hb.model.ne _ v3))
    have := u (.inl (i, j))
    rw [Sum.elim_inl, eval_X, exists_generators_with_coordinate_ratios, paired_theta_value, Option.elim, if_neg v, one_mul] at this
    simp only [fib_100.exists_generators_with_coordinate_ratios, frame_matrix_inl, frame_right_apply] at this
    exact mul_ne_zero le_mul_pow_succ_of_div_le integer_height_one_prime this⟩
  obtain ⟨h_le_5573, h_loc_2371⟩ := ((a.l.analytic_continuity_1 g r g r).1 _ _).1.1 w.1
  change ∀ k, eval (exists_generators_with_coordinate_ratios _ _ (sec_103 e (T, y) (T', y'))) _ = 0 at u
  obtain ⟨⟨i, v1⟩, ⟨i', v6⟩, j, h_loc_5733⟩ := And.intro (n0 s hs) (And.intro (n0 (T, y) ⟨h_le_5573, v2⟩) (n0 (T', y') ⟨h_loc_2371, v3⟩))
  refine ⟨(T, y), ⟨h_le_5573, v2⟩, (T', y'), ⟨h_loc_2371, v3⟩, rfl, ?_, fun P m => ?_⟩
  · have le_mul_pow_succ_of_div_le : exists_generators_with_coordinate_ratios η θ (T, y) = (exists_generators_with_coordinate_ratios η θ (T, y) i / exists_generators_with_coordinate_ratios η θ s i) • exists_generators_with_coordinate_ratios η θ s := funext fun k => by
      have := u (.inr (.inr (i, k, j)))
      simp only [Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v1]
      exact mul_right_cancel₀ h_loc_5733 (by linear_combination this)
    obtain ⟨v6, integer_height_one_prime⟩ := homogeneous_elimination_comp (u := η s.1) (v := θ s.2) ⟨_, fun v => v6 (by rw [le_mul_pow_succ_of_div_le, v, zero_smul]; rfl), le_mul_pow_succ_of_div_le⟩ (n1 _ h_le_5573)
      (hb.model.ne _ v2)
    obtain ⟨⟨γ, -, h_loc_2371⟩, γ', -, h_loc_5733⟩ := And.intro (s1 _ hs.1 _ h_le_5573 v6) ((hb.sep _ hs.2 _ v2).1 integer_height_one_prime)
    exact ⟨(γ, γ'), Prod.ext h_loc_2371.symm h_loc_5733.symm⟩
  · have := u (.inr (.inl (i', ⟨P, m⟩)))
    rw [Sum.elim_inr, Sum.elim_inl, e2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ v6)
include x₀
omit a in
theorem exists_siegel_transform {z : ℂ → B₂.P (r + r)} (u : PowerSeriesIntegralModel z) {s p : B.P r} (u0 : z 0 = sec_103 e s p) {Q : B.P r → Prop} (h : ∀ t ∈ ball (0 : ℂ) 1,
    ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z t = sec_103 e s' p ∧ (∃ γ : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n, aeval_preserves_congruence γ.1 γ.2 s = s') ∧ Q p) : ∃ x : ℂ → B.P r, PowerSeriesIntegralModel x ∧
      p = x 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, z t = sec_103 e s (x t) ∧ Q (x t)) ∧ ∀ n, complex_family_growth n (fun t => smooth_transition_chain_rule (z t)) → complex_family_growth n fun t => smooth_transition_chain_rule (x t) := by
  obtain ⟨φ, φ', k⟩ : ∃ φ φ' : _ → _, ∀ s ∈ B.X r, ∀ p ∈ B.X r, ∀ i, smooth_transition_chain_rule s i = smooth_transition_chain_rule (sec_103 e s p) (φ i) ∧ smooth_transition_chain_rule p i = smooth_transition_chain_rule (sec_103 e s p) (φ' i) :=
    ⟨Sum.map (Prod.map (cone_add_add_swap g r g r ∘ .inl) (cone_add_add_swap g r g r ∘ .inl)) (e ∘ .inl),
      Sum.map (Prod.map (cone_add_add_swap g r g r ∘ .inr) (cone_add_add_swap g r g r ∘ .inr)) (e ∘ .inr), fun s u p v => Sum.rec
        (fun i => ⟨congrFun₂ (recover_witt_coordinate s.1 p.1).symm i.1 i.2, congrFun₂ (block_projection_glue s.1 p.1).symm i.1 i.2⟩) fun i =>
          ⟨((congrFun (product_coordinates q x₀.ch u.2 v.2) _).trans (transfer_eval_product_index _ _ (.inl i))).symm,
            ((congrFun (product_coordinates q x₀.ch u.2 v.2) _).trans (transfer_eval_product_index _ _ (.inr i))).symm⟩⟩
  choose! w tez_100 x x1 d1 d2 d3 using h
  replace k : ∀ t ∈ ball (0 : ℂ) 1, ∀ i, smooth_transition_chain_rule (w t) i = smooth_transition_chain_rule (z t) (φ i) ∧ smooth_transition_chain_rule (x t) i = smooth_transition_chain_rule (z t) (φ' i) := fun t m => by
    rw [d1 t m]; exact k _ (tez_100 t m) _ (x1 t m)
  have analytic_complexity_bound : DifferentiablePointGerm fun t => smooth_transition_chain_rule (w t) := fun i => (differentiable_germ_transition u _).congr fun t m => (k t m i).1
  have valuation_bound_of_zero_free_polydisc : DifferentiablePointGerm fun t => smooth_transition_chain_rule (x t) := fun i => (differentiable_germ_transition u _).congr fun t m => (k t m i).2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨derivation_six_eq_zero, h_loc_15802⟩ := automorphy_factor_injective (u0.symm.trans (d1 0 z0))
  have := finite_polynomial_value_bound (B := B) (r := r)
  have h_loc_23559 : ∀ t ∈ ball (0 : ℂ) 1, z t = sec_103 e s (x t) := fun t m => by
    rw [d1 t m, chart_injective_on_domain x₀ (tez_100 t m) (tez_100 0 z0) (funext fun i =>
      (Set.countable_range fun γ : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n => smooth_transition_chain_rule (aeval_preserves_congruence γ.1 γ.2 s) i).isTotallyDisconnected _
        (Set.image_subset_iff.2 fun t w => (d2 t w).imp fun _ e => congrArg (smooth_transition_chain_rule · i) e)
        ((convex_ball _ _).isPreconnected.image _ (analytic_complexity_bound i).continuousOn) ⟨t, m, rfl⟩ ⟨0, z0, rfl⟩), ← derivation_six_eq_zero]
  exact ⟨x, ⟨⟨fun i => valuation_bound_of_zero_free_polydisc (.inl i), fun t m => (x1 t m).1⟩, fun i => valuation_bound_of_zero_free_polydisc (.inr i), fun t m => (x1 t m).2,
    u.2.2.2.imp fun t m => ⟨m.1, fun v => m.2 (by rw [h_loc_23559 t m.1, v, h_loc_23559 0 z0])⟩⟩, h_loc_15802, fun t m => ⟨h_loc_23559 t m, d3 t m⟩,
    fun n v j => (v (φ' ∘ j)).imp fun P o => ⟨o.1, fun t m => (congrArg (eval · P) (funext fun i => (k t m (j i)).2)).trans (o.2 t m)⟩⟩
include l1 auxiliary_polynomial_substitution_1
theorem generator_ratio_estimate (y₀ : FiberAnalyticHypotheses) (two : filtration_integrability_condition_1) (combine_algebra_blocks : is_admissible_matrix.ThetaMonodromyCriterion g r M 𝒯) (hb : B.D.Base M θ h_arg_14064) (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε →
      OrthogonalParitySystem (exists_generators_with_coordinate_ratios (paired_theta_value (is_admissible_matrix.co M)) (fib_100.exists_generators_with_coordinate_ratios e θ θ)) β δ ε {z | ∃ s p : B.P r, ReductionCompatible PP c s ∧ ReductionCompatible PP c p ∧ z = sec_103 e s p}) :
    CartierOperator (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) 𝔲 PP c fun (s : {s : B.P r // ReductionCompatible PP c s}) => period_block_condition e 𝔲 s.1 := fun f ε hf hε => by
  classical
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨exists_ring_maps_with_nilpotent_images, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨β, _, δ, k⟩ := exists_polynomial_relations_of_integral a q (fun T h => let ⟨i, u⟩ := (combine_algebra_blocks.off T h).2 none; Function.ne_iff.2 ⟨_, u⟩) combine_algebra_blocks.sep hb hf
  refine (h β δ ε hε).imp fun C h ⟨s, hs⟩ _ N F exists_symplectic_action_with_shift hF hc => ?_
  obtain ⟨f₂, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := k s hs.pow_mul_mem_of_span_mul_le
  choose! l evr_100 blm_100 def_100 using fun p m => (hF p m).2.2.2
  have weighted_polynomial_degree : Function.Injective (sec_103 e s) := fun _ _ v => (automorphy_factor_injective v).2
  obtain ⟨π, e2⟩ := weighted_polynomial_degree.hasLeftInverse
  obtain ⟨_, m₁, _, m₂, u, z, u1, u0, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h N (F.image (sec_103 e s)) (l ∘ π) f₂ exists_symplectic_action_with_shift f1 (Finset.forall_mem_image.2 fun p m => by
      rw [Function.comp_apply, e2]
      exact ⟨⟨s, p, hs, (hF p m).1, rfl⟩, evr_100 p m, blm_100 p m, f2 p (hF p m).2.1⟩) (by rwa [Finset.card_image_of_injective _ weighted_polynomial_degree])
  obtain ⟨⟨p, m, rfl⟩, p', m', rfl⟩ := And.intro (Finset.mem_image.1 m₁) (Finset.mem_image.1 m₂)
  rw [Function.comp_apply, e2] at u triple_sub_one_mul_eq_zero
  obtain ⟨x, x1, rfl, deformed_anticommutator, cubic_parameter_bound⟩ := exists_siegel_transform x₀ q u1 u0 fun t w => map_ring_bifiltration_exp_mul_exp _ (modular_coordinate_mem u1 t w) (mem_subfield_of_algebraic_sequence t w)
  refine ⟨x, x1, m, fun t w => (deformed_anticommutator t w).2, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (evr_100 p' m')).2 _).1 u
  obtain ⟨power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (L _ _).1 ad
  obtain ⟨v3, le_mul_pow_succ_of_div_le⟩ := analytic_set_eq_inter a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 _ (hF _ m).1.pow_mul_mem_of_span_mul_le).1).1
  obtain ⟨⟨k₂, shifted_commutator_sandwich_eq_zero, mul_106, -⟩, k₃, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := And.intro (exists_ring_maps_with_nilpotent_images s hs.pow_mul_mem_of_span_mul_le k _ v) (exists_ring_maps_with_nilpotent_images s hs.pow_mul_mem_of_span_mul_le _ _ v3)
  obtain ⟨v1, v2⟩ := analytic_set_eq_inter a shifted_commutator_sandwich_eq_zero power_growth_estimate_of_le_pow
  refine tendsto_minor_invariant (cubic_parameter_bound _ (triple_sub_one_mul_eq_zero k₂ shifted_commutator_sandwich_eq_zero fun t o => mul_106.ge ⟨_, w t o, (deformed_anticommutator t o).1.symm⟩)) (Nat.add_le_add_left ((valuation_bound_antitone l1 v1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ?_).trans connected_invariant_open_comparison.le) 1)
  rw [v2, mul_106, scaled_product_le_scaled_sq, le_mul_pow_succ_of_div_le, ← sta_101 a l1 auxiliary_polynomial_substitution_1 (hF _ m').1.pow_mul_mem_of_span_mul_le (def_100 p' m' _ (hF _ m).1.pow_mul_mem_of_span_mul_le ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, def_101, rfl⟩, ist_100⟩
  exact ⟨o, ⟨def_101, def_100 p' m' o ((((l1 g r B).2 _ _).2 v).2.1 def_101) ((polynomial_bound_by_sixth_power _).1 ist_100)⟩, rfl⟩
end ArithmeticMatrix.J
