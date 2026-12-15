import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.EvalSmulOfHomogeneous_M19806
import P.ExistsIndependentMinor_M63188
import P.DetHomogeneousOfRows_M93259
import P.ExistsCurveWithLiftedFirstJetBasis_M57925
import P.EventuallyExistsSmulChart_M29645

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1

variable {N n : ℕ}

private lemma is_compact_cone_unit_slice (C : Cone N n) : IsCompact {y ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate y = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h_loc_4613 : {y ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate y = 1} =
        {y | exists_bounded_radical_certificate y = 1} ∩ ⋂ j, {y | MvPolynomial.eval y (C.eqn j) = 0} := by
      ext y
      simp only [Cone.homogeneous_system_of_integral_extension, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨⟨-, h⟩, h1⟩
        exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩
        refine ⟨⟨?_, h⟩, h1⟩
        rintro rfl
        simp [exists_bounded_radical_certificate] at h1
    rw [h_loc_4613]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    unfold exists_bounded_radical_certificate
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : Space_1 N)) (r := 1)).subset ?_
    rintro y ⟨-, h1⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖y i‖ ^ 2 ≤ exists_bounded_radical_certificate y :=
      Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (y i)]

private lemma tangent_iff_mem_jacobian_ker (C : Cone N n) (y V : Space_1 N) :
    C.HomogeneousOppositeMap y V ↔ V ∈ LinearMap.ker (Matrix.of fun j => prime_factors_at_chart (C.eqn j) y).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

private lemma homogeneous_opposite_map_smul_2 (C : Cone N n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (c : ℂ) (hc : c ≠ 0) :
    c • y ∈ C.homogeneous_system_of_integral_extension ∧ ∀ V, C.HomogeneousOppositeMap y V → C.HomogeneousOppositeMap (c • y) V := by
  refine ⟨⟨smul_ne_zero hc hy.1, fun j => ?_⟩, fun V hV j => ?_⟩
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [AnalyticMaps.eval_smul_of_homogeneous he, hy.2 j, mul_zero]
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [AnalyticMaps.gradient_smul_of_homogeneous he, smul_dotProduct, hV j, smul_zero]

private lemma radial_mem_tangent (C : Cone N n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) : C.HomogeneousOppositeMap y y := fun j => by
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [AnalyticMaps.gradient_dot_eq_degree_mul_eval he, hy.2 j, mul_zero]

private lemma linear_independent_of_local_matrix (C : Cone N n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    ∃ V : Fin n → Space_1 N, C.IntegralDifferentialBasis y (Fin.cons y V) := by
  set T := LinearMap.ker (Matrix.of fun j => prime_factors_at_chart (C.eqn j) y).mulVecLin with hT
  have hyT : y ∈ T := (tangent_iff_mem_jacobian_ker C y y).1 (radial_mem_tangent C hy)
  have hfin : Module.finrank ℂ T = n + 1 := PolynomialFamily.chart_kernel_finrank C hy
  have key : ∀ k ≤ n, ∃ v : Fin (k + 1) → T, LinearIndependent ℂ v ∧ v 0 = ⟨y, hyT⟩ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => ⟨y, hyT⟩, ?_, rfl⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.2 fun h => hy.1 (congrArg Subtype.val h)
    | succ k ih =>
      obtain ⟨v, wed_100, h0⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank wed_100 (by rw [hfin]; omega)
      refine ⟨Fin.snoc v x, hx, ?_⟩
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  obtain ⟨v, wed_100, h0⟩ := key n le_rfl
  refine ⟨fun j => (v j.succ : Space_1 N), hy, fun a => ?_, ?_⟩
  · refine (tangent_iff_mem_jacobian_ker C y _).2 ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hyT
    · exact (v j.succ).2
  · have hcons : (Fin.cons y fun j => (v j.succ : Space_1 N) : Fin (n + 1) → Space_1 N) = T.subtype ∘ v := by
      ext1 a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [h0]
      · simp
    rw [hcons]
    exact wed_100.map' T.subtype T.ker_subtype

private lemma tangent_mem_span_lifted_basis (C : Cone N n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (B : Fin (n + 1) → Space_1 N)
    (hB : C.IntegralDifferentialBasis y B) (V : Space_1 N) (hV : C.HomogeneousOppositeMap y V) : V ∈ Submodule.span ℂ (Set.range B) := by
  have hle : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker (Matrix.of fun j => prime_factors_at_chart (C.eqn j) y).mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (tangent_iff_mem_jacobian_ker C y _).1 (hB.2.1 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hB.2.2, Fintype.card_fin, PolynomialFamily.chart_kernel_finrank C hy])
  rw [heq]
  exact (tangent_iff_mem_jacobian_ker C y V).1 hV

theorem analytic_differentiability_7 : analytic_section_differentiability_condition := by
  intro N n C
  refine ⟨is_compact_cone_unit_slice C, PolynomialMeasure_1.exists_homogeneous_tangent_generators C, fun y hy =>
    ⟨homogeneous_opposite_map_smul_2 C hy, linear_independent_of_local_matrix C hy, fun B hB V hV => tangent_mem_span_lifted_basis C hy B hB V hV,
      fun V hV => AnalyticNeighborhood_2.exists_curve_with_lifted_first_jet_basis C V hV, ?_⟩⟩
  intro χ t₀ hχ h0 hF
  subst h0
  exact finite_projective_image_cover.eventually_exists_smul_chart C χ t₀ hχ hF

end w_arith.Hyperbolic_1
