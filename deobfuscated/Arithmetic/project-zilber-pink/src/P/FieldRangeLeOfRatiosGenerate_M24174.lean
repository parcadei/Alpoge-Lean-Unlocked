import P.GeneralTypeFiniteSupCondition_M36181
import P.EmbeddingWeightHypotheses_M35156
import P.ProjectionEqOfBracketEqZero_M34072
import P.HeightGrowthBoundsMono_M77963
import P.IsTranscendenceBasisSumElim_M88954
import P.ExistsBoundedAnnihilatorOfAeval_M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ArithmeticAlgebra.H.MatrixSubspaceBounds
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100.InvariantSubmodule PolynomialMethods PolynomialMethods.K
open SiegelGeometry (HomogeneousEliminationData)
variable {D H : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {R R' : ℕ}

theorem linearized_chart_bound (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (h.2.2 i) l⟩
theorem lie_image_of_intertwining {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : complex_coordinate_condition D.n ℝ} {W : Set (complex_coordinate_condition D.n ℝ)} (exists_injective_matrix_extension : D.Sub U) (w : W ⊆ D.X)
    (lie : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (weierstrass_invariants_and_torsion_mem : LinearMap.range φ.mulVecLin = D.aev_100 U) (hz : z ∈ derivation_residue_set (U ⊓ D.exists_common_valuation_denominator U))
    (im : (fun x => exists_positive_trace_ratio φ *ᵥ x + z) '' H.X = W) : ad D.L ℝ z * exists_positive_trace_ratio φ = 0 ∧ ∀ (H' : IsHypersurfacePresentation) β β', H'.Hom H β → H.Hom H' β' → β * β' = 1 →
      PolynomialMethods.ThetaOrbitSeparation H' D (φ * β) z ∧ (fun x => exists_positive_trace_ratio (φ * β) *ᵥ x + z) '' H'.X = W := by
  have c : ad D.L ℝ z * exists_positive_trace_ratio φ = 0 := Matrix.ext_of_mulVec_single fun i => by
    have m : exists_positive_trace_ratio φ *ᵥ Pi.single i 1 ∈ derivation_residue_set ((⊤ : RootCorootAxioms H.n).map φ.mulVecLin) := (map_mem_of_generators_mem φ).ge ⟨_, mem_derivation_residue_set_top, rfl⟩
    rw [Submodule.map_top, weierstrass_invariants_and_torsion_mem] at m
    rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, zero_mulVec, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (derivation_residue_inf.le hz).2 _ (local_approximation_bound.derivation_residue_set_mono_1 (Submodule.span_le.2 (by
      rintro _ ⟨x, a, x', b, rfl⟩; exact exists_injective_matrix_extension x a x' b)) m), neg_zero]
  have le : D.subobject_of_weighted_submodule z ≤ U ⊓ D.exists_common_valuation_denominator U := sInf_le ⟨fun x a x' b => by rw [mem_matrix_centralizer_iff.1 b.2 x a.1]; exact zero_mem _, hz⟩
  refine ⟨c, fun H' β β' h h' e => ?_⟩
  have i : (fun x => exists_positive_trace_ratio (φ * β) *ᵥ x + z) '' H'.X = W := by
    rw [← im]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨exists_positive_trace_ratio β *ᵥ x, h.2 x m, by simp only [matrix_transform_mul_1, mulVec_mulVec]⟩
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨exists_positive_trace_ratio β' *ᵥ x, h'.2 x m, by simp only [mulVec_mulVec, ← matrix_transform_mul_1, Matrix.mul_assoc, e, Matrix.mul_one]⟩
  refine ⟨⟨fun x => ?_, ⟨by rw [matrix_transform_mul_1, ← Matrix.mul_assoc, c, Matrix.zero_mul], Submodule.span_eq_bot.2 ?_⟩,
    fun x m => w (i.le ⟨x, m, rfl⟩)⟩, i⟩
  · rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, lie, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨x, a, x', b, rfl⟩
    exact mem_matrix_centralizer_iff.1 (le b).2 x (le a).1

variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F)
include g
theorem prime_degree_bounds_map_cast_int_matrix (nm : ExplicitInequalities_1 F S) {α z} (sh : HeightGrowthBounds H R) (sd : HeightGrowthBounds D R) (a : IteratedIdealBounds R α) (b : dependent_automorphy_entries ℝ R z) (m : PolynomialMethods.ThetaOrbitSeparation H D α z) :
    bounded_automorphy_condition (F^[9] R) fun p => ∃ x ∈ (fun x => exists_positive_trace_ratio α *ᵥ x + z) '' H.X, HomogeneousEliminationData ((S.C D).θ 3 x) p := by
  have l : Ari_100 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) ((S.C H).r 3) 1 := ⟨(nm.nm H 3 R sh l).r⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) ((S.C D).r 3) 1 := ⟨(nm.nm D 3 R sd l).r⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) (F R) 1 := ⟨le_rfl⟩
  have := automorphic_norm_condition.product_coordinate_model_of_automorphic_norm box_parametrization_principle.number_field_valuation_condition_holds_6 g sd.1
  have d := nm.transfer_invariant_valuation_predicate H D α z 3 3 R sh sd l l a b m
  have e (p) : (∃ x ∈ (fun x => exists_positive_trace_ratio α *ᵥ x + z) '' H.X, HomogeneousEliminationData ((S.C D).θ 3 x) p) ↔
      ∃ q, joint_value_condition H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (exists_positive_trace_ratio α *ᵥ y + z)) (q, p) :=
    ⟨by rintro ⟨_, ⟨x, m, rfl⟩, t, n, rfl⟩; exact ⟨_, x, m, 1, t, one_ne_zero, n, rfl⟩,
      fun ⟨_, x, m, _, t, _, n, e⟩ => ⟨_, ⟨x, m, rfl⟩, t, n, congrArg Prod.snd e⟩⟩
  simp only [e]
  generalize joint_value_condition H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (exists_positive_trace_ratio α *ᵥ y + z)) = G at d
  exact ((HasBoundedRelationComplexity.ex (S := fun _ p q => G (q, p)) (h := (HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g sd.1) d).comp _ (fun p : _ × _ => (p.2, p.1)) _)).up
    (j := 9) (by decide)).h
theorem field_range_le_of_ratios_generate (transfer_definable_iff_from_distinguished_model : multivariate_polynomial_condition_29.admissible_growth F) (sd : HeightGrowthBounds D R) {y n v} (a : D.SmallRangeSequence U y) (p : D.HomogeneousMetricData U n v) (hn : n ≤ R) (wed_100 : ∀ i j, |v i j| ≤ R) :
    ∃ y', D.SmallRangeSequence U y' ∧ dependent_automorphy_entries ℝ (F^[10] R) y' := by
  have : DomainScaleBound (product_coordinate_model_of_automorphic_norm g sd.1) D 0 := ⟨sd⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) n 0 := ⟨hn⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) (F R) 1 := ⟨le_rfl⟩
  have hh (i j) : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) (v i j).natAbs 0 := .valuation_lifting_of_independent_triple (wed_100 i j)
  have : HasBoundedRelationComplexity complex_series_value (product_coordinate_model_of_automorphic_norm g sd.1) (fun _ (p : complex_coordinate_condition D.n ℝ × Unit) => p.1 ∈ D.X) 3 :=
    ((HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g sd.1) (transfer_definable_iff_from_distinguished_model D R (F R) sd le_rfl).2.1).comp _ (fun p : _ × Unit => p.1) _).up (by decide)
  obtain ⟨y', ⟨m, e⟩, b⟩ := (multivariate_polynomial_condition_29.exists_bounded_witness_and_card_bound ((product_coordinate_model_of_automorphic_norm g sd.1).definable_vector_combination 9) (o097893 (product_coordinate_model_of_automorphic_norm g sd.1) _ 9)
    (S := fun x => x ∈ D.X ∧ v.map (Int.cast : ℤ → ℝ) *ᵥ x = (n : ℝ) • x) (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g sd.1) 9) ⟨a.1, projection_eq_of_bracket_eq_zero p (lie_compatible_of_small_range a) a.2.2⟩).1
  exact ⟨y', ⟨m, a.2.1, ((derivation_residue_set U).smul_mem_iff (ad_sq_sub_two_i_smul_ad_eq_zero p).ne').1 (e ▸ analytic_composition_bound p y')⟩, fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (b i)
    ((generated_subring_le g (n := 1) (by decide) _).trans ((product_coordinate_model_of_automorphic_norm g sd.1).resolution_step_of_smooth 9).ge)⟩
theorem exists_quartic_duplication_matrix (exists_subst_hom_preserving_constant : exists_full_rank_ad_intertwiner) (nm : ExplicitInequalities_1 F S) (sub : prime_finset_condition_6.integral_polynomial_condition_21 F) (transfer_definable_iff_from_distinguished_model : multivariate_polynomial_condition_29.admissible_growth F) (sd : HeightGrowthBounds D R) {y n v} (a : D.SmallRangeSequence U y) (p : D.HomogeneousMetricData U n v)
    (hn : n ≤ R) (wed_100 : ∀ i j, |v i j| ≤ R) : bounded_automorphy_condition (F^[29] R) fun z => ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, HomogeneousEliminationData ((S.C D).θ 3 x) z := by
  obtain ⟨y', a', b⟩ := field_range_le_of_ratios_generate g transfer_definable_iff_from_distinguished_model sd a p hn wed_100
  rw [show D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses U y' from Set.ext fun x => and_congr_right fun _ =>
    ((derivation_residue_set U).sub_mem_iff_left a.2.2).trans ((derivation_residue_set U).sub_mem_iff_left a'.2.2).symm]
  obtain ⟨H, φ, rk, lie, weierstrass_invariants_and_torsion_mem, z, im⟩ := exists_subst_hom_preserving_constant D U y' a'
  obtain ⟨c, k⟩ := lie_image_of_intertwining (W := D.analytic_sequence_of_auxiliary_hypotheses U y') a.2.1 (fun _ => And.left) lie weierstrass_invariants_and_torsion_mem z im
  have is_semisimple_ad_of_commuting : prime_finset_condition_6.InvariantLieSubalgebra R U := pow_le_restrict_scalars p (lie_compatible_of_small_range a) fun i => Submodule.subset_span ⟨(p.2 _).1, fun j => by
    rw [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact AckermannBounds_1.exists_int_eq_coordinate (wed_100 j i) (le_trans (by decide) sd.1)⟩
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (product_coordinate_model_of_automorphic_norm g sd.1).up l
  have s1 := linearized_chart_bound sd (u (Nat.zero_le 10))
  obtain ⟨H', β, β', φ', ist_101, ite_101, e1, -, frame_residual, sh, cont_diff_at_smul_fderiv_apply, e, -⟩ := sub D H (F^[10] R) φ y' ⟨s1.1, s1.2.1⟩ rk lie
    (weierstrass_invariants_and_torsion_mem ▸ prime_finset_condition_6.InvariantLieSubalgebra.mono (u (i := 2) (by decide)) (prime_finset_condition_6.ProjectivePolynomial.invariant_lie_subalgebra_of_extension g ⟨sd.1, sd.2.1⟩ is_semisimple_ad_of_commuting)) (fun i => b (i, ())) c
  rw [← Function.iterate_succ_apply' F] at sh cont_diff_at_smul_fderiv_apply
  obtain ⟨m, w⟩ := k H' β β' ist_101.2.2 ite_101.2.2 e1
  have q : IteratedIdealBounds (F^[11] R) (φ * β) := e ▸ fun i j => P.dependent_map (Int.castRingHom ℚ) (cont_diff_at_smul_fderiv_apply i j)
  rw [show exists_positive_trace_ratio φ *ᵥ H.y₀ = exists_positive_trace_ratio (φ * β) *ᵥ H'.y₀ by rw [matrix_transform_mul_1, ← mulVec_mulVec, ← frame_residual]; rfl] at m w
  generalize φ * β = α at m w q
  have : DomainScaleBound (product_coordinate_model_of_automorphic_norm g sd.1) H' 11 := ⟨sh⟩
  have : BoundedProjectionData ℝ (product_coordinate_model_of_automorphic_norm g sd.1) y' 10 := ⟨b⟩
  have := BoundedProjectionData.sq_le_sum_norm_pow_sq (s := product_coordinate_model_of_automorphic_norm g sd.1) (j := 11) q
  rw [← w, show 29 = 9 + 20 from rfl, Function.iterate_add_apply]
  exact prime_degree_bounds_map_cast_int_matrix g nm (linearized_chart_bound sh (u (by decide))) (linearized_chart_bound sd (u (Nat.zero_le _))) (fun i j => AckermannBounds_1.is_dependent_over_set_mono_1 (q i j) (u (by decide)))
    (K.exists_uniform_bound_of_small_sq_integral (product_coordinate_model_of_automorphic_norm g sd.1) 20) m
theorem iterate_bound_of_admissible_growth (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (exists_subst_hom_preserving_constant : exists_full_rank_ad_intertwiner) (nm : ExplicitInequalities_1 F S) (re : PolynomialMethods.valuation_reduction_principle F) (sub : prime_finset_condition_6.integral_polynomial_condition_21 F) (transfer_definable_iff_from_distinguished_model : multivariate_polynomial_condition_29.admissible_growth F) :
    multivariate_valuation_condition_1 F^[33] S := fun D R sd U y a ⟨n, hn, d⟩ => by
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (product_coordinate_model_of_automorphic_norm g sd.1).up l
  obtain ⟨γ, hγ, q⟩ := (re D R sd).1 y a.1
  have t {γ} (m : γ ∈ D.norm_kronecker_eq_mul 3) := (((lv D 3).1 γ).1 m).1
  obtain ⟨o, w, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (t hγ) (lie_compatible_of_small_range a)
  obtain ⟨v, p⟩ := ((count_le_succ_height_mul_pi D _ _ o).2.1 n).1 (local_approximation_bound.matrix_condition_map (t hγ) d)
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) n 0 := ⟨hn⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) (F (F R)) 2 := ⟨le_rfl⟩
  have k := exists_quartic_duplication_matrix g exists_subst_hom_preserving_constant nm sub transfer_definable_iff_from_distinguished_model (linearized_chart_bound sd (u (Nat.zero_le 4))) (y := arithmeticAction_1 γ y) ⟨o.1, o.2.1, (map_mem_of_generators_mem _).ge ⟨y, a.2.2,
    congrFun (local_approximation_bound.action_matrix_mul_vec γ) y⟩⟩ p (hn.trans (u (Nat.zero_le 4))) fun i j =>
      ((re D _ (linearized_chart_bound sd (u (Nat.zero_le 1)))).2.1 _ _ n v q o p i j).trans (by exact_mod_cast o097893 (product_coordinate_model_of_automorphic_norm g sd.1) (F (F R) * n ^ 2) 4)
  rw [← Function.iterate_add_apply, ← w] at k
  suffices i : ∀ z, (∃ x ∈ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y, HomogeneousEliminationData ((S.C D).θ 3 x) z) ↔ ∃ x ∈ finite_scale_index.mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y), HomogeneousEliminationData ((S.C D).θ 3 x) z from
    fun _ _ _ _ e h => (i _).1 (k _ _ _ _ e ((i _).2 h))
  refine fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, r⟩
    exact ⟨_, ⟨γ, hγ, x, m, rfl⟩, r⟩
  · rintro ⟨_, ⟨δ, hδ, x, m, rfl⟩, s, s0, rfl⟩
    obtain ⟨r, tendsto_inv_pow_at_top_zero, e⟩ := (((S.C D).base 3 (by decide) dvd_rfl).1.sep _ ((t hγ).2.le ⟨x, m.1, rfl⟩) _ ((t hδ).2.le ⟨x, m.1, rfl⟩)).2
      ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩
    exact ⟨_, ⟨x, m, rfl⟩, s * r, mul_ne_zero s0 tendsto_inv_pow_at_top_zero, by rw [e, smul_smul]⟩
omit g
theorem finite_matrix_bound_of_lie_height (x : ArithmeticMatrix.LieHeightHypotheses) : multivariate_valuation_of_matrix_hypotheses := fun exists_subst_hom_preserving_constant _ _ g nm re sub transfer_definable_iff_from_distinguished_model D R sd U y a d =>
  P.expression_bound_condition_mono (iterate_bound_of_admissible_growth g x.lv x.count_le_succ_height_mul_pi x.lie_compatible_arithmetic_action exists_subst_hom_preserving_constant nm re sub transfer_definable_iff_from_distinguished_model D R sd U y a d) ((product_coordinate_model_of_automorphic_norm g sd.1).up (i := 33) (j := 99))
end ArithmeticAlgebra.H.MatrixSubspaceBounds
