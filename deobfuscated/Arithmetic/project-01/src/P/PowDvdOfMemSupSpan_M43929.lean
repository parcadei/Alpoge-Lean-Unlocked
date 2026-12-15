import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.HasDerivAtPolynomialEval_M76982
import P.MinorThreeTermRelation_M34299
import P.ExistsIndependentTestColumns_M25346

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1

open DifferentialIntegration.analytic_derivative_bound_condition.PolynomialMatrixDerivative DifferentialIntegration.analytic_derivative_bound_condition.AnalyticDeterminants
  DifferentialIntegration.analytic_derivative_bound_condition.MeasurableMatrixFamilies MvPolynomial

variable {N n R : ℕ}

private def field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : Space_1 N) : Space_1 N :=
  fun l => eval y (σ i l)

private def indexed_polynomial_family (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin N)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin N)).symm m b)).det

private lemma eval_minor_relation (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : Space_1 N) : (fun m => eval y (indexed_polynomial_family σ μ m)) = min_115 (fun a => field σ (μ a) y) := by
  funext m
  simp only [indexed_polynomial_family, min_115, row_100, field]
  rw [RingHom.map_det]
  rfl

private def polynomial_family_weight (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : Space_1 N) : ℝ :=
  measurable_fiber_integral_sum (min_115 fun a => field σ (μ a) y) (complement_jacobian (indexed_polynomial_family σ μ) y *ᵥ W)

private def polynomial_frame_matrix (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y : Space_1 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (complement_jacobian (indexed_polynomial_family σ μ) y * frame_matrix (fun a => field σ (μ a) y))ᴴ *
    complex_coordinate_matrix_1 (min_115 fun a => field σ (μ a) y) *
      (complement_jacobian (indexed_polynomial_family σ μ) y * frame_matrix (fun a => field σ (μ a) y))

private lemma weighted_matrix_quadratic_form (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y V : Space_1 N) : star V ⬝ᵥ polynomial_frame_matrix σ μ y *ᵥ V =
      (polynomial_family_weight σ μ y (frame_matrix (fun a => field σ (μ a) y) *ᵥ V) : ℂ) := by
  rw [polynomial_frame_matrix, quadratic_form_conj_transpose, hermitian_form_eq_fiber_integral, polynomial_family_weight,
    ← mulVec_mulVec]

private lemma fiber_integral_sum_smul (y V : Space_1 N) (a : ℂ) : measurable_fiber_integral_sum y (a • V) = ‖a‖ ^ 2 * measurable_fiber_integral_sum y V := by
  simp only [measurable_fiber_integral_sum, exists_bounded_radical_certificate, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma polynomial_family_weight_smul (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : Space_1 N) (a : ℂ) : polynomial_family_weight σ μ y (a • W) = ‖a‖ ^ 2 * polynomial_family_weight σ μ y W := by
  rw [polynomial_family_weight, mulVec_smul, fiber_integral_sum_smul, polynomial_family_weight]

private lemma homogeneous_opposite_map_smul_1 {C : Cone N n} {y V : Space_1 N} (h : C.HomogeneousOppositeMap y V) (a : ℂ) :
    C.HomogeneousOppositeMap y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ ν : Fin (n + 1) → Fin R}

private lemma homogeneous_opposite_map_field (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (i : Fin R) : C.HomogeneousOppositeMap y (field σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma analytic_frame_of_independent_eval (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (W : Space_1 N) :
    W ∈ Submodule.span ℂ (Set.range fun a => field σ (μ a) y) ↔ C.HomogeneousOppositeMap y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => homogeneous_opposite_map_field hs hy _, hμ⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨μ a, rfl⟩

private lemma exists_independent_subfamily_1 (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) : ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := by
  obtain ⟨-, ⟨V, hV⟩, h_loc_21547, -⟩ := (hC N n C).2.2 y hy
  have commuting_matrix_polynomial_relation : Submodule.span ℂ (Set.range fun i => field σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space_1 N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact h_loc_21547 _ hV _ (homogeneous_opposite_map_field hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, h_arg_2546, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => field σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [h_arg_2546, commuting_matrix_polynomial_relation, h2] at h1
    simpa using h1.symm
  refine ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  exact hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective

private lemma continuous_minor_relation (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => min_115 fun a => field σ (μ a) y := by
  have : (fun y => min_115 fun a => field σ (μ a) y) = fun y m => eval y (indexed_polynomial_family σ μ m) :=
    funext fun y => (eval_minor_relation σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma eventually_linear_independent_fields (hG : PrimeFamilyEstimates) {y : Space_1 N} (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => field σ (μ a) x :=
  ((continuous_minor_relation σ μ).continuousAt.eventually_ne ((minor_ne_zero_iff_linear_independent hG _).2 hμ)).mono
    fun _ hx => (minor_ne_zero_iff_linear_independent hG _).1 hx

private lemma curve_derivative_satisfies_homogeneous_relation {X : ℂ → Space_1 N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (h_mem_1423 : ∀ᶠ t in 𝓝 z, X t ∈ C.homogeneous_system_of_integral_extension) : C.HomogeneousOppositeMap (X z) (deriv X z) := by
  intro j
  have h1 := has_deriv_at_polynomial_eval (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := h_mem_1423.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma analytic_lift_on_closed_ball (hG : PrimeFamilyEstimates)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → Space_1 N} {z : ℂ} (hX : ContinuousAt X z) (h_mem_1423 : ∀ᶠ t in 𝓝 z, X t ∈ C.homogeneous_system_of_integral_extension)
    (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    ∀ᶠ t in 𝓝 z, C.IntegralDifferentialBasis (X t) (fun a => field σ (μ a) (X t)) := by
  filter_upwards [h_mem_1423, hX.tendsto.eventually (eventually_linear_independent_fields hG hμ)] with t ht wed_100
  exact ⟨ht, fun a => homogeneous_opposite_map_field hs ht _, wed_100⟩

private lemma analytic_independent_frame_estimate (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → Space_1 N} {B : ℂ → Fin (n + 1) → Space_1 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z)
    (hF : ∀ᶠ t in 𝓝 z, C.IntegralDifferentialBasis (X t) (B t)) (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    mem_weight_subgroup_of_block_diagonal (fun t => Real.log (sum_100 (B t))) z 1 = polynomial_family_weight σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => field σ (μ a) (X t)) z :=
    analytic_at_polynomial_family_eval (fun a l => σ (μ a) l) hX
  have hlo_136 : ∀ᶠ t in 𝓝 z, ∀ a, field σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t)) :=
    hF.mono fun t ht a => ((hC N n C).2.2 (X t) ht.1).2.2.1 (B t) ht _ (homogeneous_opposite_map_field hs ht.1 _)
  rw [analytic_frame_derivative_identity hL hG hB hF.self_of_nhds.2.2,
    frame_change_of_eventual_span hG hB hB' hF.self_of_nhds.2.2 hμ hlo_136]
  have : (fun t => min_115 fun a => field σ (μ a) (X t)) = fun t m => eval (X t) (indexed_polynomial_family σ μ m) :=
    funext fun t => (eval_minor_relation σ μ (X t)).symm
  rw [this, (polynomial_family_derivative_jacobian (indexed_polynomial_family σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma exists_eventual_residue_bound (hC : analytic_section_differentiability_condition) {y W : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hW : C.HomogeneousOppositeMap y W) :
    ∃ X : ℂ → Space_1 N, AnalyticAt ℂ X 0 ∧ X 0 = y ∧ deriv X 0 = W ∧ ∀ᶠ t in 𝓝 0, X t ∈ C.homogeneous_system_of_integral_extension := by
  obtain ⟨-, ⟨V, hV⟩, h_loc_21547, h_loc_15538, -⟩ := (hC N n C).2.2 y hy
  obtain ⟨χ, h_loc_21700, h_loc_14253, h_arg_6010⟩ := h_loc_15538 V hV
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_loc_21547 _ hV W hW)
  set b : Space_1 n := fun j => c j.succ
  have h_le_4882 : χ 0 = y := by simpa [first_jet_vectors] using congrFun h_loc_14253 0
  have hb : b = ∑ j, b j • drop_nonpos_of_zero_direction j := by
    ext i
    simp [drop_nonpos_of_zero_direction, Pi.single_apply]
  have has_deriv_at_radial_eval : fderiv ℂ χ 0 b = ∑ j, c j.succ • V j := by
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simpa [first_jet_vectors] using congrFun h_loc_14253 j.succ
  have h1 : HasDerivAt (fun t : ℂ => 1 + t * c 0) (c 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (c 0)).const_add 1
  have h2 : HasDerivAt (fun t : ℂ => t • b) ((1 : ℂ) • b) 0 := (hasDerivAt_id (0 : ℂ)).smul_const b
  have h3 : HasDerivAt (fun t : ℂ => χ (t • b)) (fderiv ℂ χ 0 ((1 : ℂ) • b)) 0 :=
    h_loc_21700.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℂ => t • b := by fun_prop
    simpa using hcont.tendsto 0
  have eva_108 : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c 0 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine ⟨fun t => (1 + t * c 0) • χ (t • b), ?_, by simp [h_le_4882], ?_, ?_⟩
  · exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).smul
      (h_loc_21700.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))
  · have h4 : HasDerivAt (fun t : ℂ => (1 + t * c 0) • χ (t • b)) _ 0 := h1.smul h3
    rw [h4.deriv, ← hc, Fin.sum_univ_succ]
    simp [h_le_4882, has_deriv_at_radial_eval, b, add_comm]
  · filter_upwards [ht.eventually h_arg_6010, eva_108] with t h1 h2
    exact (((hC N n C).2.2 _ h1.1).1 _ h2).1

private lemma independent_frame_change (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y) (hW : C.HomogeneousOppositeMap y W) :
    polynomial_family_weight σ μ y W = polynomial_family_weight σ ν y W := by
  obtain ⟨X, hX, h_loc_24386, h_mem_1673, h_le_8709⟩ := exists_eventual_residue_bound hC hy hW
  subst h_loc_24386 h_mem_1673
  have hF := analytic_lift_on_closed_ball hG hs hX.continuousAt h_le_8709 hμ
  rw [← analytic_independent_frame_estimate hL hG hC hs hX (analytic_at_polynomial_family_eval (fun a l => σ (μ a) l) hX) hF hμ,
    ← analytic_independent_frame_estimate hL hG hC hs hX (analytic_at_polynomial_family_eval (fun a l => σ (μ a) l) hX) hF hν]

private lemma independent_family_comparison (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space_1 N} {c : ℂ} (hc : c ≠ 0) (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) (c • y)) (hW : C.HomogeneousOppositeMap y W) :
    polynomial_family_weight σ μ y W = polynomial_family_weight σ ν (c • y) (c • W) := by
  obtain ⟨X, hX, h_loc_24386, h_mem_1673, h_le_8709⟩ := exists_eventual_residue_bound hC hy hW
  subst h_loc_24386 h_mem_1673
  have hF := analytic_lift_on_closed_ball hG hs hX.continuousAt h_le_8709 hμ
  have hB := analytic_at_polynomial_family_eval (fun a l => σ (μ a) l) hX
  have hF' : ∀ᶠ t in 𝓝 0, C.IntegralDifferentialBasis (c • X t) (fun a => field σ (μ a) (X t)) := by
    filter_upwards [hF] with t ht
    have h := ((hC N n C).2.2 (X t) ht.1).1 c hc
    exact ⟨h.1, fun a => h.2 _ (ht.2.1 a), ht.2.2⟩
  have h_subset_83 : AnalyticAt ℂ (fun t => c • X t) 0 := hX.const_smul (c := c)
  have e := analytic_independent_frame_estimate (X := fun t => c • X t) (B := fun t a => field σ (μ a) (X t)) (μ := ν) hL hG hC hs
    h_subset_83 hB hF' hν
  rw [← deriv_const_smul c hX.differentiableAt]
  exact (analytic_independent_frame_estimate (B := fun t a => field σ (μ a) (X t)) hL hG hC hs hX hB hF hμ).symm.trans e

private lemma independent_family_differential_condition (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    polynomial_family_weight σ μ y y = 0 := by
  have eva_108 : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have hF : ∀ᶠ t in 𝓝 (0 : ℂ), C.IntegralDifferentialBasis ((1 + t) • y) (fun a => field σ (μ a) y) := by
    filter_upwards [eva_108] with t ht
    have h := ((hC N n C).2.2 y hy).1 _ ht
    exact ⟨h.1, fun a => h.2 _ (homogeneous_opposite_map_field hs hy _), hμ⟩
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have e := analytic_independent_frame_estimate hL hG hC hs (X := fun t : ℂ => (1 + t) • y) (by fun_prop) analyticAt_const hF
    (by simpa using hμ)
  rw [hd.deriv] at e
  simpa [mem_weight_subgroup_of_block_diagonal] using e.symm

private lemma independent_frame_expansion (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (V : Space_1 N) :
    C.HomogeneousOppositeMap y (frame_matrix (fun a => field σ (μ a) y) *ᵥ V) :=
  (analytic_frame_of_independent_eval hC hs hy hμ _).1 (frame_matrix_mul_vec_mem_span _ V)

private lemma independent_frame_tangent (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (hW : C.HomogeneousOppositeMap y W) :
    frame_matrix (fun a => field σ (μ a) y) *ᵥ W = W :=
  frame_matrix_fixes_span hμ ((analytic_frame_of_independent_eval hC hs hy hμ W).2 hW)

private lemma independent_field_comparison (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y y' : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hy' : y' ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y') (h : ∀ W, C.HomogeneousOppositeMap y W ↔ C.HomogeneousOppositeMap y' W) :
    frame_matrix (fun a => field σ (μ a) y) = frame_matrix (fun a => field σ (ν a) y') :=
  frame_matrix_eq_of_span_eq hμ hν (Submodule.ext fun W => by rw [analytic_frame_of_independent_eval hC hs hy hμ, analytic_frame_of_independent_eval hC hs hy' hν, h])

end Cone

open Classical in
private def pow_dvd_of_mem_sup_span (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.homogeneous_system_of_integral_extension ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y then
    polynomial_frame_matrix σ h.2.choose y else 0

private lemma analytic_span_criterion {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin R}
    (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    pow_dvd_of_mem_sup_span C σ y = polynomial_frame_matrix σ μ y := by
  have h : y ∈ C.homogeneous_system_of_integral_extension ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := ⟨hy, μ, hμ⟩
  unfold pow_dvd_of_mem_sup_span
  split_ifs
  have hν := h.2.choose_spec
  apply matrix_eq_of_star_quadratic_eq
  intro V
  rw [weighted_matrix_quadratic_form, weighted_matrix_quadratic_form, independent_field_comparison hC hs hy hy hν hμ fun _ => Iff.rfl,
    independent_frame_change hL hG hC hs hy hν hμ (independent_frame_expansion hC hs hy hμ V)]

theorem boundedness_property : analytic_derivative_bound_condition := by
  intro hL hG hC N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C
  have h_loc_9962 : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨pow_dvd_of_mem_sup_span C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := exists_independent_subfamily_1 hC hs hy₀
    have heq : pow_dvd_of_mem_sup_span C σ =ᶠ[𝓝[C.homogeneous_system_of_integral_extension] y₀] polynomial_frame_matrix σ μ := by
      filter_upwards [self_mem_nhdsWithin, (eventually_linear_independent_fields hG hμ).filter_mono nhdsWithin_le_nhds] with y hy wed_100
      exact analytic_span_criterion hL hG hC hs hy wed_100
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (analytic_span_criterion hL hG hC hs hy₀ hμ)
    have hF : Continuous fun y => fun a => field σ (μ a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := continuous_at_frame_matrix hF.continuousAt hμ
    have blo_104 := (continuous_complement_jacobian (indexed_polynomial_family σ μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => complex_coordinate_matrix_1 (min_115 fun a => field σ (μ a) y)) y₀ :=
      (continuous_at_matrix_of_ne_zero ((minor_ne_zero_iff_linear_independent hG _).2 hμ)).comp
        (f := fun y => min_115 fun a => field σ (μ a) y) (continuous_minor_relation σ μ).continuousAt
    unfold polynomial_frame_matrix
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := exists_independent_subfamily_1 hC hs hy
    have hK := analytic_span_criterion hL hG hC hs hy hμ
    have h_loc_10816 : (polynomial_frame_matrix σ μ y).PosSemidef :=
      (matrix_pos_semidef_of_ne_zero hG ((minor_ne_zero_iff_linear_independent hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨h_mem_2305, ⟨V, hV⟩, -⟩ := (hC N n C).2.2 y hy
    refine ⟨by rw [hK]; exact h_loc_10816, ?_, fun c hc => ?_⟩
    · have hyT : C.HomogeneousOppositeMap y y := by simpa using hV.2.1 0
      rw [hK, h_loc_9962, ← h_loc_10816.dotProduct_mulVec_zero_iff, weighted_matrix_quadratic_form,
        independent_frame_tangent hC hs hy              hμ hyT]
      simpa using independent_family_differential_condition hL hG hC    hs hy hμ
    · obtain ⟨h_mem_2362, htan⟩ := h_mem_2305 c hc
      obtain ⟨ν, hν⟩ := exists_independent_subfamily_1 hC hs h_mem_2362
      have hiff : ∀ W, C.HomogeneousOppositeMap (c • y) W ↔ C.HomogeneousOppositeMap y W := fun W =>
        ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using ((hC N n C).2.2 _ h_mem_2362).1 c⁻¹ (inv_ne_zero hc) |>.2 W h,
          htan W⟩
      rw [hK, analytic_span_criterion hL hG hC hs h_mem_2362 hν]
      have hm : polynomial_frame_matrix σ μ y = (‖c‖ ^ 2 : ℝ) • polynomial_frame_matrix σ ν (c • y) := by
        apply matrix_eq_of_star_quadratic_eq
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, weighted_matrix_quadratic_form, weighted_matrix_quadratic_form,
          independent_field_comparison hC hs h_mem_2362 hy hν hμ hiff]
        have hT := independent_frame_expansion hC hs hy hμ W
        have key := independent_family_comparison hL hG hC hs hc hy hμ hν (homogeneous_opposite_map_smul_1 hT c⁻¹)
        rw [smul_inv_smul₀ hc, polynomial_family_weight_smul] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X B z hX hB hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := exists_independent_subfamily_1 hC hs hy
    rw [exists_hermitian_quadratic_potential, analytic_span_criterion hL hG hC hs hy hμ, h_loc_9962, weighted_matrix_quadratic_form, Complex.ofReal_re,
      independent_frame_tangent hC hs hy hμ (curve_derivative_satisfies_homogeneous_relation hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact analytic_independent_frame_estimate hL hG hC hs hX hB hF hμ

end w_arith.Hyperbolic_1
