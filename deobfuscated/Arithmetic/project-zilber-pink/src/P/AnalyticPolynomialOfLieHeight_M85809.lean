import P.ExistsBoundedAnnihilatorOfAeval_M13361
import P.ExistsUniformTraceBound_M21989
import P.ExistsIntegralAdjointSeparator_M70851
import P.MatrixBoundsOfEntrywiseApprox_M46554

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.exponential_coordinate_list
open Matrix finite_scale_index Filter Topology ArithmeticMatrix.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} (a : EmbeddingWeightHypotheses)
include a
section
open SiegelGeometry (WittCoordinateLift GermExpressionBound RationalAndLocalMatrixData exists_derivation_over_algebraic_extension Med_100)
open is_admissible_matrix
variable {K : Set (WittCoordinateLift (g + r))} (s : K ⊆ theta_coordinate_value_pow_four_transform g r) (k : IsCompact K)
include s k
theorem finite_small_range_expressions (N : ℕ) : {𝔨 | PolynomialExpressionBound 𝔨 N ∧ ∃ T ∈ K, SmallRangeSequence 𝔨 T}.Finite := by
  obtain ⟨c, G, c0, hG⟩ := (a.G.f.siegel_integral_data g).2.2.2.1 (local_component_lifting '' K) (Set.image_subset_iff.2 fun T m => (s m).2)
    (k.image (continuous_id.matrix_submatrix _ _))
  obtain ⟨𝒩, f, h⟩ := (a.l.coordinate_polynomial_5 g r).2.1 c N c0
  refine k.induction_on (p := fun K => {𝔨 | PolynomialExpressionBound 𝔨 N ∧ ∃ T ∈ K, SmallRangeSequence 𝔨 T}.Finite) (by simp)
    (fun _ _ u v => v.subset fun _ ⟨i, T, m, j⟩ => ⟨i, T, u m, j⟩)
    (fun _ _ u v => (u.union v).subset fun _ ⟨i, T, m, j⟩ => m.imp (fun m => ⟨i, T, m, j⟩) fun m => ⟨i, T, m, j⟩) fun T₀ m => ?_
  choose δ hδ prime_measure_eq_3 using fun γ => period_coordinate_list.mab_100 a.G.f.matrix_nondegenerate a.l.scalar_field_condition a.l.group_field_condition a.l.continuous_group_condition γ (s m)
  refine ⟨_, (((G.eventually_all.2 fun γ _ => prime_measure_eq_3 γ).filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin),
    (G.finite_toSet.biUnion fun γ _ => f.biUnion (t := fun 𝔫 => {𝔨 | RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (δ γ).1) 𝔨 𝔫}) fun 𝔫 _ => Set.Subsingleton.finite
      fun 𝔨 h h_loc_10035 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm).subset fun 𝔨 ⟨i, T, ⟨u, v⟩, j⟩ => ?_⟩
  obtain ⟨γ, g1, g2⟩ := hG _ ⟨T, v, rfl⟩
  obtain ⟨𝔫, e⟩ := exists_rational_local_matrix_data a.G (δ γ) 𝔨
  obtain ⟨t, -, t'⟩ := transfer_lie_bounds a.G a.l (hδ γ) e
  exact Set.mem_biUnion g1 (Set.mem_biUnion ((h 𝔫 _ (u γ g1 c g2) (t N i)).1 ((t' T j.1).2.1 j)) e)
theorem finite_translates_meeting_compact {𝔩 : SiegelGeometry.Lie (g + r)} {T : WittCoordinateLift (g + r)} (n : lie_subspace_compatible 𝔩 T) :
    {Z | (∃ γ, laurent_series_compatible γ ∧ Z = SiegelGeometry.arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite := by
  obtain ⟨evr_100, blm_100, -, def_100⟩ := a.l.analytic_continuity_1 g r g r
  obtain ⟨𝔭, p, q⟩ := (a.l.module_condition_1 g r).2.1
  have m := (q T n.1).1.small_range_inf_normalizer a.l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  obtain ⟨𝔥, h⟩ := def_100 _ 𝔩 _ m.2.1 le inf_le_right le_rfl
  obtain ⟨N, z⟩ := (a.l.coordinate_polynomial_5 _ _).1 𝔥
  have h' : ∀ X ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T, SmallRangeSequence 𝔥 (polynomial_sum_bound T X) := fun X u => (h _).2 ⟨T, X, rfl, m, m.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le T u), u⟩
  refine ((finite_small_range_expressions a (K := polynomial_sum_bound T '' K) (Set.image_subset_iff.2 fun X u => (evr_100 T X).1.2 ⟨n.1, s u⟩) (k.image
    ((continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).matrix_reindex _ _)) N).image
      fun 𝔪 => {X | SmallRangeSequence 𝔪 (polynomial_sum_bound T X)}).subset ?_
  rintro _ ⟨⟨γ, u, rfl⟩, X, v, v'⟩
  obtain ⟨δ, d, -, d'⟩ := blm_100 1 γ (fun _ => one_mulVec _) u
  simp only [one_matrix_action] at d'
  obtain ⟨𝔪, e⟩ := exists_rational_local_matrix_data a.G δ 𝔥
  obtain ⟨t, -, t'⟩ := transfer_lie_bounds a.G a.l d e
  have w : ∀ X ∈ SiegelGeometry.arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T, SmallRangeSequence 𝔪 (polynomial_sum_bound T X) := Set.forall_mem_image.2 fun X u =>
    d' T n.1 X u.1 ▸ (t' _ (h' X u).1).2.1 (h' X u)
  refine ⟨𝔪, ⟨t N z, _, ⟨X, v', rfl⟩, w X v⟩, Set.ext fun X => ⟨fun u => ?_, w X⟩⟩
  have i := h' T (mem_analytic_sequence_of_transform 𝔩 n.1)
  obtain ⟨Y, j, e⟩ := (t' _ i.1).2.2.1.ge (((t' _ i.1).2.1 i).mem_auxiliary_sequence_of_small_range.2 u)
  obtain ⟨T₁, T₂, rfl, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := (h _).1 (i.mem_auxiliary_sequence_of_small_range.1 j)
  rw [d' _ derivation_coordinate_eq_sum.1 _ deriv_eq_sub_base_value.1] at e
  obtain ⟨rfl, -, -, rfl⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨_, tensor_valuation_bound, rfl⟩
end
open PeriodDomainRepresentation
theorem continuous_on_kernel_factorizations (B : PeriodDomainRepresentation g) : ContinuousOn B.image_kernel_factorizations (B.X r) := by
  obtain ⟨b, -, s⟩ := fib_100.coordinate_neighborhood.exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  obtain ⟨l, hl⟩ := (fib_100.coordinate_neighborhood.commute_or_bounded_common_multiple ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 s.toIntegralLieBracketBasis.common_multiple_map_injective)
  refine (fib_100.BoundedMatrixComparison.append_linear_map ℝ B.e).continuous_of_finiteDimensional.comp_continuousOn (.prodMk (.congr
    (((2 : ℝ)⁻¹ • l).continuous_of_finiteDimensional.comp_continuousOn ((a.G.f.coefficient_norm_1 g).2.2.1.comp (f := fun z : B.P r => is_admissible_matrix.local_component_lifting z.1)
      (continuous_fst.matrix_submatrix _ _).continuousOn fun z m => m.1.2)) fun z m => ?_) continuousOn_snd)
  simp [s.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting z.1) m.1.2, ← LinearMap.comp_apply l, hl]

theorem analytic_polynomial_of_lie_height_1 (y : LieHeightHypotheses) (t : hypersurface_action_compatibility) : analytic_polynomial_condition_11 := fun g r B M l x _ n K s k => by
  have c := (continuous_on_kernel_factorizations a B).mono s
  refine ⟨((finite_translates_meeting_compact a (K := Prod.fst '' K) (Set.image_subset_iff.2 fun z m => (s m).1) (k.image continuous_fst) n.1).image2
    (fun Z Z' => {z | z.1 ∈ Z ∧ B.image_kernel_factorizations z ∈ Z'}) ((y.polynomial_elimination_of_continuity _ _ _ n.2).1 _ (Set.image_subset_iff.2 fun z m => image_mem_iff_of_transform (s m))
      (k.image_of_continuousOn c))).subset ?_, ?_⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, z, w, w'⟩
    replace u := is_admissible_matrix.germ_computable_of_mem a.l u
    replace v := (((y.lv _ M).1 δ).1 v).1
    obtain ⟨η, e1, -, e2, -⟩ := (t g r B).1 γ u 1 (one_mem _)
    have i : ∀ (D : IsHypersurfacePresentation) γ, γ ∈ D.norm_kronecker_eq_mul 1 ↔ finite_scale_index.real_matrix_condition D.L D.y₀ γ := fun D γ => ((y.lv D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
    have spe_100 := (i _ _).1 (mul_mem ((i _ _).2 ((fib_100.BoundedMatrixComparison.real_block_matrix_condition_iff B.prod_map_permuted_ratio 1 δ).2 ⟨(i _ _).1 (one_mem _), v⟩)) ((i _ _).2 e1))
    have o : ∀ {n} (u : complex_coordinate_condition n ℝ), arithmeticAction_1 1 u = u := fun u => (congrArg (· *ᵥ u) finite_scale_index.L.matrix_lift_one).trans (one_mulVec u)
    have mu : ∀ γ δ (u : complex_coordinate_condition B.E.n ℝ), arithmeticAction_1 (γ * δ) u = arithmeticAction_1 γ (arithmeticAction_1 δ u) := fun γ δ u =>
      (congrArg (· *ᵥ u) (finite_scale_index.L.lift_mul_eq_lift_add γ δ)).trans (mulVec_mulVec _ _ _).symm
    have finite_prime_condition_of_max_valuation_diff : ∀ z ∈ B.X r, B.image_kernel_factorizations (aeval_preserves_congruence γ δ z) = arithmeticAction_1 (fib_100.BoundedMatrixComparison.exi_114 B.e 1 δ * η) (B.image_kernel_factorizations z) := fun z m => by
      rw [mu, ← (e2 z m).2]
      exact ((fib_100.BoundedMatrixComparison.arithmetic_action_block_sum 1 δ _ _).trans (congrArg₂ _ (o _) (congrArg _ (o _)))).symm
    generalize fib_100.BoundedMatrixComparison.exi_114 B.e 1 δ * η = η at spe_100 finite_prime_condition_of_max_valuation_diff
    have j : ∀ z ∈ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses l x, z.1 ∈ SiegelGeometry.arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ B.image_kernel_factorizations z ∈ arithmeticAction_1 η '' B.E.analytic_sequence_of_auxiliary_hypotheses l.2 (B.image_kernel_factorizations x) :=
      Set.forall_mem_image.2 fun z m => ⟨⟨_, m.1, rfl⟩, _, m.2, (finite_prime_condition_of_max_valuation_diff z (mem_of_image_kernel m.1.1 m.2.1)).symm⟩
    refine ⟨_, ⟨⟨γ, u, rfl⟩, _, (j z w).1, z, w', rfl⟩, _, ⟨⟨η, spe_100, rfl⟩, _, (j z w).2, z, w', rfl⟩,
      Set.ext fun z => ⟨fun ⟨⟨T, p, e⟩, q, p', e'⟩ => ?_, j z⟩⟩
    obtain ⟨b, m, f⟩ := v.2.ge ((B.prod_map_permuted_ratio.2.1 _ _).1 (e'.subst (motive := (· ∈ B.E.X)) (spe_100.2.le ⟨q, p'.1, rfl⟩))).2
    obtain rfl : aeval_preserves_congruence γ δ (T, b) = z := Prod.ext e f
    replace e' := congrArg (arithmeticAction_1 η⁻¹) (e'.trans (finite_prime_condition_of_max_valuation_diff _ ⟨p.1, m⟩))
    rw [← mu, ← mu, inv_mul_cancel, o, o] at e'
    exact ⟨_, ⟨p, e' ▸ p'⟩, rfl⟩
  · convert (isClosed_closure.preimage continuous_fst (t := closure (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1))).inter
      ((c.sub (continuousOn_const (c := B.image_kernel_factorizations x))).preimage_isClosed_of_isClosed k.isClosed (derivation_residue_set l.2).closed_of_finiteDimensional) using 1
    exact Set.ext fun z => ⟨fun u => ⟨subset_closure u.1.1, u.2, u.1.2.2⟩,
      fun u => ⟨⟨(a.l.analytic_continuity_2 g r _ _ n.1).2.2.1 _ (s u.2.1).1 u.1, image_mem_iff_of_transform (s u.2.1), u.2.2⟩, u.2.1⟩⟩
end ArithmeticMatrix.exponential_coordinate_list
