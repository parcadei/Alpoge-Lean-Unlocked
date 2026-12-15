import P.ExistsRingModelOfGaloisRatFunc_M79691
import P.ExistsBranchedFibersAndPullback_M74122
import P.ExistsUniformTraceBound_M20678
import P.PeriodFunctionInvariance_M27327
import P.MatrixMulActionEqCompApply_M87801
set_option autoImplicit false
namespace differential_continuity_condition.ControlledDifferentialFactorization
open Matrix Complex Set differential_continuity_condition.OrthogonalCoordinateConditions differential_continuity_condition.intermediate_field_matrix_condition_8 differential_continuity_condition.matrix_descent_1 differential_continuity_condition.is_regular_within_at differential_continuity_condition.ClosedProjectiveEmbedding
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie FiniteRelationWitnesses exists_uniform_specialization_bounds exi_130 arithmeticAction_1 den trace_span_of_paired_scalars number_field_evaluation_estimate exists_bounded_eliminant_of_invariant_family analytic_sequence_of_auxiliary_hypotheses lie_subspace_compatible Sig_100 InvariantPeriodFunction zilber_pink_height_bound_1 con_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k M : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → WittCoordinateLift g → WittCoordinateLift g} {j : G → WittCoordinateLift g → ℂ} {Λ G₀ : Subgroup G}
  {Δ : Subgroup (GermExpressionBound g)} {f : WittCoordinateLift g → ℂ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem det_den_mul_1 (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    (den (δ * γ).1 τ).det = (den δ.1 (arithmeticAction_1 γ.1 τ)).det * (den γ.1 τ).det :=
  (congrArg det ((((SiegelGeometry.nondegenerate_matrix_conditions_hold g).2.1 γ).2 τ h).2 δ)).trans (det_mul _ _)
theorem det_den_ne_zero (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : (den γ.1 τ).det ≠ 0 := (((SiegelGeometry.nondegenerate_matrix_conditions_hold g).2.1 γ).2 τ h).1
theorem automorphy_factor_mul_of_mem (d : ApproximateRootTranslations 𝔥 a j w) (δ γ : G) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : j (δ * γ) τ = j δ (a γ τ) * j γ τ :=
  (((d.mul τ h).2 γ).2 δ).2
theorem automorphy_factor_one_sq (d : ApproximateRootTranslations 𝔥 a j w) {τ : WittCoordinateLift g} (h : τ ∈ exists_uniform_specialization_bounds 𝔥) : j 1 τ ^ 2 = (den (1 : GermExpressionBound g).1 τ).det ^ (2 * w) := by
  have e1 := automorphy_factor_mul_of_mem d 1 1 h
  have e2 := det_den_mul_1 1 1 h.1
  rw [mul_one, (d.mul τ h).1] at e1
  rw [mul_one, one_matrix_action] at e2
  rw [(mul_eq_right₀ (cocycle_eval_ne_zero d 1 h)).1 e1.symm, (mul_eq_right₀ (det_den_ne_zero 1 h.1)).1 e2.symm, one_pow, one_pow]
def translation_stabilizer (d : ApproximateRootTranslations 𝔥 a j w) : Subgroup (G × GermExpressionBound g) where
  carrier := {p | ∀ σ ∈ exists_uniform_specialization_bounds 𝔥, a p.1 σ = arithmeticAction_1 p.2.1 σ ∧ j p.1 σ ^ 2 = (den p.2.1 σ).det ^ (2 * w)}
  mul_mem' := fun {p q} hp hq σ t => by
    obtain ⟨evr_100, blm_100⟩ := hp _ (action_mem_domain d q.1 t)
    rw [Prod.fst_mul, Prod.snd_mul, matrix_map_action_mul_1 d _ _ t, automorphy_factor_mul_of_mem d _ _ t, matrix_mul_action_eq_comp_apply _ _ t.1, det_den_mul_1 _ _ t.1, mul_pow, mul_pow,
      evr_100, blm_100, (hq σ t).2, (hq σ t).1]
    exact ⟨rfl, rfl⟩
  one_mem' := fun σ t => ⟨(d.mul σ t).1.trans one_matrix_action.symm, automorphy_factor_one_sq d t⟩
  inv_mem' := fun {p} hp σ t => by
    have m := action_mem_domain d p.1⁻¹ t
    obtain ⟨evr_100, blm_100⟩ := hp _ m
    have e : a p.1⁻¹ σ = arithmeticAction_1 (p.2⁻¹).1 σ := by rw [← is_regular_within_at.inverse_arithmetic_action p.2 m.1, ← evr_100, action_inv_cancel_of_approximate_translations d _ t]
    have e1 := automorphy_factor_one_sq d t
    rw [← mul_inv_cancel p.1, ← mul_inv_cancel p.2, automorphy_factor_mul_of_mem d _ _ t, det_den_mul_1 _ _ t.1, mul_pow, mul_pow, blm_100, ← e] at e1
    exact ⟨e, mul_left_cancel₀ (pow_ne_zero _ (det_den_ne_zero _ m.1)) e1⟩
theorem exists_common_coordinate_indexing {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup K) (h : L.FiniteIndex) :
    (L.map p).relIndex p.range ≠ 0 :=
  Subgroup.index_comap _ p ▸ (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map p L)).index_ne_zero
theorem finite_index_comap {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup A) (h : L.FiniteIndex) :
    (L.comap p).FiniteIndex := ⟨(Subgroup.index_comap L p).symm ▸ Subgroup.FiniteIndex.index_ne_zero⟩
structure Pair (d : ApproximateRootTranslations 𝔥 a j w) (M : ℕ) (Λ : Subgroup G) (Δ : Subgroup (GermExpressionBound g)) : Prop where
  exists_spanning_field_generators : Λ.Normal
  fin : Λ.FiniteIndex
  le : Δ ≤ trace_span_of_paired_scalars g M
  up : ∀ γ ∈ Λ, ∃ δ ∈ Δ, (γ, δ) ∈ translation_stabilizer d
  exi_145 : ∀ δ ∈ Δ, ∃ γ ∈ Λ, (γ, δ) ∈ translation_stabilizer d
  cof : ∀ W ⊆ exists_uniform_specialization_bounds 𝔥, W.Nonempty → FiniteIndexStabilizerSubgroup M W (Δ ⊓ completion_limit_of_lie_relations W)
theorem exists_independent_subfamily_span_eq (S : RationalBoxApproximation 𝔥 a j w G₀ M 𝒯) (group_action_of_lie_data : Λ.FiniteIndex) : ∃ Λ₀ ≤ Λ, ∃ Δ, Pair S.exists_limit_polynomial_system M Λ₀ Δ := by
  let p := (MonoidHom.fst G (GermExpressionBound g)).comp (translation_stabilizer S.exists_limit_polynomial_system).subtype
  let q := (MonoidHom.snd G (GermExpressionBound g)).comp (translation_stabilizer S.exists_limit_polynomial_system).subtype
  have s := finite_index_comap q _ (SiegelGeometry.binary_map_spec g M 𝒯 S.field_tower_polynomial_criterion).2.2.1
  have := S.fin
  have r : p.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ u => (S.rep γ u).elim fun δ v =>
    ⟨⟨(γ, δ), fun σ t => ⟨(v σ t).1, by rw [(v σ t).2, ← pow_mul, mul_comm]⟩⟩, rfl⟩
  have f1 : (((trace_span_of_paired_scalars g M).comap q).map p).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_ne_zero_trans (exists_common_coordinate_indexing p _ s) ((Subgroup.relIndex_top_right p.range).trans_ne r.index_ne_zero)⟩
  have f2 : (Λ ⊓ ((trace_span_of_paired_scalars g M).comap q).map p).normalCore.FiniteIndex := inferInstance
  have le := (Λ ⊓ ((trace_span_of_paired_scalars g M).comap q).map p).normalCore_le
  have := finite_index_comap p _ f2
  have term_le_of_neg_translate : (((Λ ⊓ ((trace_span_of_paired_scalars g M).comap q).map p).normalCore.comap p ⊓ (trace_span_of_paired_scalars g M).comap q).map q) ≤ trace_span_of_paired_scalars g M :=
    fun _ ⟨_, u, e⟩ => e ▸ u.2
  refine ⟨_, le.trans inf_le_left, _, inferInstance, f2, term_le_of_neg_translate, fun γ u => ?_, fun _ ⟨x, u, e⟩ => ⟨_, u.1, e ▸ x.2⟩,
    fun W hW ⟨τ, t⟩ => ⟨inf_le_left.trans term_le_of_neg_translate, inf_le_right, ⟨?_⟩⟩⟩
  · obtain ⟨x, v, rfl⟩ := (le u).2
    exact ⟨_, ⟨x, ⟨u, v⟩, rfl⟩, x.2⟩
  · rw [Subgroup.inf_subgroupOf_right]
    exact Subgroup.relIndex_ne_zero_trans (exists_common_coordinate_indexing q _ inferInstance) fun z => (trace_span_inf_condition S.field_tower_polynomial_criterion W).fin.index_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left (K := q.range) (fun δ u => (S.sep δ u.1 τ (hW t) (hW ((u.2 τ (hW t).1).2 t))).elim
        fun γ v => ⟨⟨(γ, δ), v.2⟩, rfl⟩) z)

theorem differential_continuity_of_chart (H : matrix_norm_bound_1.IrreducibleChartCriterion) : period_differentiability_condition g := fun γ _ h => (matrix_norm_bound_1.det_im_arithmetic_action H.ac γ h).2.2
theorem coordinate_derivative_of_simple_root (H : matrix_norm_bound_1.IrreducibleChartCriterion) (l : Sig_100 g M 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ δ ∈ trace_span_of_paired_scalars g M, ∀ τ ∈ exi_130 g, ∀ s : ℂ,
    number_field_evaluation_estimate M (arithmeticAction_1 δ.1 τ) = s • number_field_evaluation_estimate M τ → s ^ (2 * e) = (den δ.1 τ).det ^ e := by
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 l
  refine ⟨e, e0, fun δ m τ t s hs => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 τ t)
  have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t
  simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
  exact mul_right_cancel₀ (pow_ne_zero _ hi) e1
theorem low (H : matrix_norm_bound_1.IrreducibleChartCriterion) (l : Sig_100 g M 𝒯) : ∃ B : ℝ, ∀ τ ∈ exi_130 g, 1 ≤ B * ‖number_field_evaluation_estimate M τ‖ ^ 2 * o153732 τ := by
  obtain ⟨-, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, constantZero_1, hB⟩ := matrix_norm_bound_1.normalized_inverse_of_reduced_period (g := g) H.determinant_product_equations_of_pos hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨(1 + B) / δ ^ 2, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (H.inv_seven_mem_valuation_subring g).2.1 c₁ c _ hc cc r
  obtain ⟨i, hi⟩ := (hD _ r).1
  have evr_100 := pow_le_pow_left₀ δ0.le (hi.trans (norm_le_pi_norm _ i)) 2
  have blm_100 : o153732 (arithmeticAction_1 γ.1 τ) * ‖(den γ.1 τ).det‖ = o153732 τ := (local_bound_matrix_image (differential_continuity_of_chart H) ⊤).off_diagonal_entry_eq_zero ⟨γ, trivial⟩ ⟨τ, t⟩
  obtain ⟨def_100, par_102⟩ := positive_and_sq_eq_scaled_det r.1
  have auxiliary_height_bound := (hB _ r).2.2.1.trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left r.1.2.det_pos.le
    (one_le_pow₀ (n := g) one_le_two)).trans_eq par_102.symm) constantZero_1.le)
  have polynomial_matrix_data_1 : 1 ≤ (1 + B) * o153732 (arithmeticAction_1 γ.1 τ) := by
    by_contra z
    have := mul_pos constantZero_1 def_100
    nlinarith
  rw [(H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t] at evr_100
  rw [← blm_100, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact (one_mul _).ge.trans ((mul_le_mul polynomial_matrix_data_1 evr_100 (by positivity) (by positivity)).trans_eq (by ring))
theorem exists_locally_invariant_power (H : matrix_norm_bound_1.IrreducibleChartCriterion) (l : Sig_100 g M 𝒯) (le : Δ ≤ trace_span_of_paired_scalars g M) (h : BoundedSiegelForm Δ k f) :
    ∃ e b : ℕ, 0 < e ∧ LocalInvariantPeriodFunction (exi_130 g) Δ M b fun τ => f τ ^ e := by
  obtain ⟨e, e0, he⟩ := coordinate_derivative_of_simple_root H l
  obtain ⟨B, hB⟩ := low H l
  obtain ⟨C, hC⟩ := (h.pow e).bdd
  refine ⟨e, 2 * (k * e), e0, (h.pow e).integral_of_derivation_valuation_bounds, ?_, C * B ^ (k * e), fun τ t => ?_⟩
  · rintro τ t _ - s ⟨⟨δ, u, rfl⟩, v⟩
    rw [(h.pow e).inv δ u τ t, mul_comm k, ← mul_assoc, pow_mul s, he δ (le u) τ t s v, pow_mul]
  · have p := (positive_and_sq_eq_scaled_det t).1
    have q := pos_of_mul_pos_left (one_pos.trans_le (hB τ t)) p.le
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k * e) (hB τ t))).trans ?_
    rw [mul_pow, mul_left_comm, mul_assoc, pow_mul _ 2, ← mul_pow B, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC τ t) (by positivity)
theorem growth_subalgebra_mono_1 {W W' : Set (WittCoordinateLift g)} {Δ' : Subgroup (GermExpressionBound g)} (h : LocalInvariantPeriodFunction W Δ M k f) (s : W' ⊆ W) (le : Δ' ≤ Δ) :
    LocalInvariantPeriodFunction W' Δ' M k f :=
  ⟨h.integral_of_derivation_valuation_bounds.mono fun _ u => s u, fun τ t τ' t' c ⟨⟨δ, u, e⟩, v⟩ => h.inv τ (s t) τ' (s t') c ⟨⟨δ, le u, e⟩, v⟩,
    h.bdd.imp fun _ u τ t => u τ (s t)⟩
theorem exists_power_mem_filtered (H : matrix_norm_bound_1.IrreducibleChartCriterion) (S : RationalBoxApproximation 𝔥 a j w G₀ M 𝒯) (P : Pair S.exists_limit_polynomial_system M Λ Δ) (h : LocalInvariantPeriodFunction (exi_130 g) Δ M k f)
    {T : Finset (FiniteRelationWitnesses g M)} (hT : T ∈ 𝒯) : ∃ n, 0 < n ∧ (fun τ => (exists_bounded_eliminant_of_invariant_family M T τ * f τ) ^ n) ∈ filtered_piece_le_homogeneous_image 𝔥 a j w Λ := by
  obtain ⟨e, e0, he⟩ := coordinate_derivative_of_simple_root H S.field_tower_polynomial_criterion
  obtain ⟨st, -, -, -, -, -, -, prepend_two_weights⟩ := H.a2 g M 𝒯 S.field_tower_polynomial_criterion
  have ch : InvariantPeriodFunction M (4 ^ g) (exists_bounded_eliminant_of_invariant_family M T) := by
    convert prepend_two_weights _ _ (matrix_norm_bound_1.homogeneous_theta_variable S.field_tower_polynomial_criterion hT) using 1
    funext τ
    simp [exists_bounded_eliminant_of_invariant_family]
  have v := local_invariant_period_function_mul (local_invariant_of_invariant_period_function subset_rfl ch) h
  obtain ⟨C, δ, n, C0, δ0, hs⟩ := matrix_norm_bound_1.large_degree_power_bounds H S (gram_form_const_eq_zero_shift 1)
  obtain ⟨K, hK⟩ := matrix_norm_bound_1.exp_neg_mul_pow_bounded δ0 (g * (4 ^ g + k))
  obtain ⟨C', hC'⟩ := h.bdd
  have wei_121 := S.exists_limit_polynomial_system.pos
  simp only [norm_one] at hs
  generalize 4 ^ g = N at v hs hK
  refine ⟨4 * (e * w), by positivity, 2 * (e * (N + k)), (v.integral_of_derivation_valuation_bounds.mono fun _ u => u.1).pow _, fun γ u τ t => ?_,
    ((C * C') ^ 4 * C ^ (N + k) * K) ^ (2 * (e * w)), 0, fun τ t _ _ => ?_⟩
  · obtain ⟨d, d1, d2⟩ := P.up γ u
    obtain ⟨s, -, hs⟩ := (st d).1 (P.le d1) τ t.1
    have e1 : a γ τ = arithmeticAction_1 d.1 τ := (d2 τ t).1
    have e2 : j γ τ ^ 2 = (den d.1 τ).det ^ (2 * w) := (d2 τ t).2
    have spe_100 : (s ^ (N + k)) ^ (4 * (e * w)) = j γ τ ^ (2 * (e * (N + k))) :=
      calc _ = (s ^ (2 * e)) ^ (2 * w * (N + k)) := by ring
        _ = _ := by rw [he d (P.le d1) τ t.1 s hs, pow_mul (j γ τ), e2]; ring
    rw [e1, v.inv τ t.1 _ (is_regular_within_at.matrix_action_mem_of_maps_le d t.1) s ⟨⟨d, d1, rfl⟩, hs⟩, mul_pow, spe_100]
  · obtain ⟨x, x0, -, h2, h3⟩ := hs τ t
    have p := det_im_pos t
    have evr_100 := pow_le_pow_left₀ (by positivity) (mul_le_mul (h2 T hT) (hC' τ t.1) (norm_nonneg _) (by positivity)) 4
    have blm_100 := pow_le_pow_left₀ (by positivity) h3 (N + k)
    have def_100 : Real.exp (-(δ * x)) ^ 4 ≤ Real.exp (-(δ * x)) :=
      pow_le_of_le_one (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by norm_num)
    have par_102 : ‖exists_bounded_eliminant_of_invariant_family M T τ * f τ‖ ^ 4 * (τ.map im).det ^ (N + k) ≤ (C * C') ^ 4 * C ^ (N + k) * K :=
      calc _ ≤ _ := norm_mul (exists_bounded_eliminant_of_invariant_family M T τ) (f τ) ▸ mul_le_mul_of_nonneg_right evr_100 (pow_pos p (N + k)).le
        _ = (C * C') ^ 4 * (Real.exp (-(δ * x)) ^ 4 * (‖number_field_evaluation_estimate M τ‖ ^ 4 * (τ.map im).det) ^ (N + k)) := by ring
        _ ≤ (C * C') ^ 4 * (Real.exp (-(δ * x)) * (C * (1 + x) ^ g) ^ (N + k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul def_100 blm_100 (by positivity) (by positivity)) (by positivity)
        _ = (C * C') ^ 4 * C ^ (N + k) * (Real.exp (-(δ * x)) * (1 + x) ^ (g * (N + k))) := by
          rw [mul_pow C (_ ^ g), ← pow_mul]
          generalize (1 + x) ^ _ = z
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK x x0) (by positivity)
    rw [pow_zero, mul_one, norm_pow]
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) par_102 _)
    generalize ‖exists_bounded_eliminant_of_invariant_family M T τ * f τ‖ = z
    ring

theorem exists_nonzero_specialization_factor (hF : zilber_pink_height_bound_1) (H : matrix_norm_bound_1.IrreducibleChartCriterion) (S : RationalBoxApproximation 𝔥 a j w G₀ M 𝒯) (P : Pair S.exists_limit_polynomial_system M Λ Δ) {𝔩 : Lie g} {τ₀ : WittCoordinateLift g}
    (hN : lie_subspace_compatible 𝔩 τ₀) (hW : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ exists_uniform_specialization_bounds 𝔥) : matrix_domain_condition (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) (exists_nsmul_mem_lattice_span a Λ (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) := by
  have d := S.exists_limit_polynomial_system
  have t₀ : τ₀ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := (SiegelGeometry.polynomial_continuity_condition_holds_3 g 𝔩 τ₀ hN).1
  have is_semisimple_ad_of_commuting := subset_lattice_closure (invariant_uniform_domain d Λ) hW
  refine ⟨closed_iff_separated_by_functions.2 ⟨orbit_subset_of_invariant (invariant_uniform_domain d Λ) hW, fun q hq n => by_contra fun z => n ?_⟩, ⟨_, is_semisimple_ad_of_commuting t₀⟩,
    fun Y Z y z u => ?_⟩
  · have := P.fin
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id S.field_tower_polynomial_criterion
    obtain ⟨T, hT, hq'⟩ := bs.exists_bounded_eliminant_of_invariant_family q hq.1
    obtain ⟨k, f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := coefficient_property_of_finite_expansion (differential_continuity_of_chart H) Δ hq.1 ((finite_range fun c : G ⧸ Λ => a c.out⁻¹ q).inter_of_left
      {t | ∀ δ ∈ Δ, arithmeticAction_1 δ.1 q ≠ t}) fun _ ⟨⟨c, e⟩, v⟩ => ⟨e ▸ (action_mem_domain d _ hq).1, v⟩
    obtain ⟨e, b, e0, u⟩ := exists_locally_invariant_power H S.field_tower_polynomial_criterion P.le f1
    obtain ⟨s, s0, σ, hσ, hx⟩ := filtration_polynomial_data hF S.field_tower_polynomial_criterion hN (P.cof _ hW ⟨_, t₀⟩) (fun _ : Unit => b) (fun _ τ => f τ ^ e)
      (fun _ => growth_subalgebra_mono_1 u (fun _ v => v.1) inf_le_left) (Sum.elim (number_field_evaluation_estimate M q) fun _ => f q ^ e) (fun R hR => by
        set B : FiniteRelationWitnesses g M ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => b
        set U : FiniteRelationWitnesses g M ⊕ Unit → WittCoordinateLift g → ℂ := Sum.elim (fun i τ => number_field_evaluation_estimate M τ i) fun _ τ => f τ ^ e
        have hU : ∀ i, LocalInvariantPeriodFunction (exi_130 g) Δ M (B i) (U i) := by
          rintro (i | i)
          exacts [local_invariant_of_invariant_period_function subset_rfl (by
            simpa [B, U] using (H.a2 g M 𝒯 S.field_tower_polynomial_criterion).2.2.2.2.2.2.2 1 _ (MvPolynomial.isHomogeneous_X ℂ i)), u]
        have analytic_at_of_local_condition : ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, exists_branched_fibers_and_pullback B U τ R = 0 := fun τ t => Polynomial.eq_zero_of_infinite_isRoot _
          ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs =>
            (eval_weighted_substitution B U τ R s).trans (hR _ ⟨s, hs, τ, t, fun _ => rfl⟩))
        have l1 : exists_branched_fibers_and_pullback B U q R = 0 := Polynomial.ext fun n => by_contra fun ne => by
          obtain ⟨m, m0, k', F⟩ := exists_power_mem_filtered H S P (local_period_pullback_coeff hU R n) hT
          refine z ⟨_, ⟨k', F⟩, pow_ne_zero _ (mul_ne_zero hq' ne), ?_⟩
          rintro _ ⟨γ, v, τ, t, rfl⟩
          refine (F.inv γ v τ (hW t)).trans ?_
          rw [analytic_at_of_local_condition τ t, Polynomial.coeff_zero, mul_zero, zero_pow m0.ne', mul_zero]
        have exists_square_decomposition_of_quartic := eval_weighted_substitution B U q R 1
        rw [l1, Polynomial.eval_zero, show (fun i => 1 ^ B i * U i q) = Sum.elim (number_field_evaluation_estimate M q) fun _ => f q ^ e from
          funext (by rintro (i | i) <;> simp [U])] at exists_square_decomposition_of_quartic
        exact exists_square_decomposition_of_quartic.symm) ⟨T, hT, hq'⟩
    have m := hW hσ
    have lie_bracket_matrix_intertwine : f σ ≠ 0 := fun v => pow_ne_zero e f2 ((hx (.inr ())).trans (by simp [v, e0.ne']))
    obtain ⟨δ, h_le_8259, directional_and_weierstrass_derivations⟩ := bs.sep σ hσ.1 q hq.1 ⟨s, s0, funext fun i => by simpa using hx (.inl i)⟩
    obtain ⟨γ, -, h_loc_19751⟩ := S.sep δ h_le_8259 σ m (directional_and_weierstrass_derivations ▸ hq)
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul Λ γ
    have e1 : a (γ : G ⧸ Λ).out⁻¹ q = a r.1⁻¹ σ := by
      rw [hr, directional_and_weierstrass_derivations, ← (h_loc_19751 σ m).1, ← matrix_map_action_mul_1 d _ _ m, _root_.mul_inv_rev, inv_mul_cancel_right]
    obtain ⟨β, h_le_6287, h_le_977⟩ := P.up _ (inv_mem r.2)
    by_contra n
    refine mul_ne_zero (pow_ne_zero k (det_den_ne_zero β hσ.1)) lie_bracket_matrix_intertwine ((f1.inv β h_le_6287 σ hσ.1).symm.trans
      (map_ring_bifiltration_exp_mul_exp _ ⟨⟨γ, e1.trans (h_le_977 σ m).1⟩, fun δ' v e' => n ?_⟩))
    obtain ⟨γ', v1, v2⟩ := P.exi_145 δ' v
    exact ⟨γ'⁻¹ * r.1⁻¹, mul_mem (inv_mem v1) (inv_mem r.2), σ, hσ, by
      rw [matrix_map_action_mul_1 d _ _ m, ((h_le_977 σ m).1.trans e'.symm).trans (v2 q hq).1.symm, inv_action_action_eq_self d _ hq]⟩
  · have k : ∀ Y, Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) Y → ¬ exists_nsmul_mem_lattice_span a Λ (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) ⊆ Y → ∃ f, DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) f ∧
        (∃ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y y n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := (closed_iff_separated_by_functions.1 y).2 x (hW t) fun c => n (invariant_subspace_of_filtration d y γ v x c)
      exact ⟨f, f1.holo, ⟨x, t, f2⟩, map_ring_bifiltration_exp_mul_exp⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, map_ring_bifiltration_exp_mul_exp⟩ := k Y y fun c => n (.inl c)
    obtain ⟨f', h_le_5460, ⟨x', t', h_le_1653⟩, h_le_390⟩ := k Z z fun c => n (.inr c)
    obtain ⟨D, Φ, c⟩ := SiegelGeometry.root_pairing_cases g 𝔩 τ₀ hN
    obtain ⟨p, hp, rfl⟩ := c.prime_degree_bounds_map_cast_int_matrix.ge t
    obtain ⟨p', hp', rfl⟩ := c.prime_degree_bounds_map_cast_int_matrix.ge t'
    exact ((SiegelGeometry.weierstrass_derivative_independence _ D _ c.op c.conv (differentiable_on_chart_comp c (u := f) (f1.mono fun _ v => hW v))).2 _
      (differentiable_on_chart_comp c (u := f') (h_le_5460.mono fun _ v => hW v)) fun x v => mul_eq_zero.2
        ((u (is_semisimple_ad_of_commuting (c.prime_degree_bounds_map_cast_int_matrix.le ⟨x, v, rfl⟩))).imp (map_ring_bifiltration_exp_mul_exp _) (h_le_390 _))).elim (fun v => f2 (v p hp)) fun v => h_le_1653 (v p' hp')

end differential_continuity_condition.ControlledDifferentialFactorization
