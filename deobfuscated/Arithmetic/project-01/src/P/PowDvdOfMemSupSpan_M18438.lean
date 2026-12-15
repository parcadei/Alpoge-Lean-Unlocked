import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.HasDerivAtPolynomialEval_M76982
import P.MinorThreeTermRelation_M34299
import P.ExistsIndependentTestColumns_M25346

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

open DifferentialIntegration.analytic_derivative_bound_condition.PolynomialMatrixDerivative DifferentialIntegration.analytic_derivative_bound_condition.AnalyticDeterminants
  DifferentialIntegration.analytic_derivative_bound_condition.MeasurableMatrixFamilies MvPolynomial

variable {N n R M : ℕ}

private def eval_polynomial_family_1 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : Space_1 N) : Space_1 M :=
  fun l => eval y (σ i l)

private def indexed_polynomial_family (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin M)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin M)).symm m b)).det

private lemma eval_minor_relation (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : Space_1 N) : (fun m => eval y (indexed_polynomial_family σ μ m)) = min_115 (fun a => eval_polynomial_family_1 σ (μ a) y) := by
  funext m
  simp only [indexed_polynomial_family, min_115, row_100, eval_polynomial_family_1]
  rw [RingHom.map_det]
  rfl

private lemma continuous_minor_of_eval_family (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => min_115 fun a => eval_polynomial_family_1 σ (μ a) y := by
  have : (fun y => min_115 fun a => eval_polynomial_family_1 σ (μ a) y) = fun y m => eval y (indexed_polynomial_family σ μ m) :=
    funext fun y => (eval_minor_relation σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma linear_independent_eval_of_prime_estimates (hG : PrimeFamilyEstimates) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {y : Space_1 N} (hμ : LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (μ a) x :=
  ((continuous_minor_of_eval_family σ μ).continuousAt.eventually_ne ((minor_ne_zero_iff_linear_independent hG _).2 hμ)).mono
    fun _ hx => (minor_ne_zero_iff_linear_independent hG _).1 hx

private lemma eval_smul_of_homogeneous_ternary {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ)
    (y : Space_1 N) : eval (c • y) p = c ^ d * eval y p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hs]
  ring

private lemma eval_family_smul {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ} {d : ℕ} (hσ : ∀ i l, (σ i l).IsHomogeneous d)
    (c : ℂ) (y : Space_1 N) (i : Fin R) : eval_polynomial_family_1 σ i (c • y) = c ^ d • eval_polynomial_family_1 σ i y := by
  funext l
  simp [eval_polynomial_family_1, eval_smul_of_homogeneous_ternary (hσ i l)]

private def polynomial_family_weight (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : Space_1 N) : ℝ :=
  measurable_fiber_integral_sum (min_115 fun a => eval_polynomial_family_1 σ (μ a) y) (complement_jacobian (indexed_polynomial_family σ μ) y *ᵥ W)

private def polynomial_frame_matrix (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) {S : ℕ}
    (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y : Space_1 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (complement_jacobian (indexed_polynomial_family ρ μ) y * frame_matrix (fun a => eval_polynomial_family_1 σ (ν a) y))ᴴ *
    complex_coordinate_matrix_1 (min_115 fun a => eval_polynomial_family_1 ρ (μ a) y) *
      (complement_jacobian (indexed_polynomial_family ρ μ) y * frame_matrix (fun a => eval_polynomial_family_1 σ (ν a) y))

private lemma weighted_matrix_quadratic_form (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    {S : ℕ} (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y V : Space_1 N) :
    star V ⬝ᵥ polynomial_frame_matrix ρ μ σ ν y *ᵥ V = (polynomial_family_weight ρ μ y (frame_matrix (fun a => eval_polynomial_family_1 σ (ν a) y) *ᵥ V) : ℂ) := by
  rw [polynomial_frame_matrix, quadratic_form_conj_transpose, hermitian_form_eq_fiber_integral, polynomial_family_weight,
    ← mulVec_mulVec]

private lemma fiber_integral_sum_smul (y V : Space_1 N) (a : ℂ) : measurable_fiber_integral_sum y (a • V) = ‖a‖ ^ 2 * measurable_fiber_integral_sum y V := by
  simp only [measurable_fiber_integral_sum, exists_bounded_radical_certificate, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma polynomial_family_weight_smul (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : Space_1 N) (a : ℂ) : polynomial_family_weight σ μ y (a • W) = ‖a‖ ^ 2 * polynomial_family_weight σ μ y W := by
  rw [polynomial_family_weight, mulVec_smul, fiber_integral_sum_smul, polynomial_family_weight]

private lemma analytic_independent_frame_estimate (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {X : ℂ → Space_1 N} {B : ℂ → Fin (n + 1) → Space_1 M} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hli : LinearIndependent ℂ (B z))
    (hμ : LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (μ a) (X z))
    (hlo_136 : ∀ᶠ t in 𝓝 z, ∀ a, eval_polynomial_family_1 σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t))) :
    mem_weight_subgroup_of_block_diagonal (fun t => Real.log (sum_100 (B t))) z 1 = polynomial_family_weight σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => eval_polynomial_family_1 σ (μ a) (X t)) z :=
    analytic_at_polynomial_family_eval (fun a l => σ (μ a) l) hX
  rw [analytic_frame_derivative_identity hL hG hB hli, frame_change_of_eventual_span hG hB hB' hli hμ hlo_136]
  have : (fun t => min_115 fun a => eval_polynomial_family_1 σ (μ a) (X t)) = fun t m => eval (X t) (indexed_polynomial_family σ μ m) :=
    funext fun t => (eval_minor_relation σ μ (X t)).symm
  rw [this, (polynomial_family_derivative_jacobian (indexed_polynomial_family σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma homogeneous_opposite_map_smul_1 {C : Cone N n} {y V : Space_1 N} (h : C.HomogeneousOppositeMap y V) (a : ℂ) :
    C.HomogeneousOppositeMap y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {ν : Fin (n + 1) → Fin R}

private lemma opposite_map_eval_family
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (i : Fin R) : C.HomogeneousOppositeMap y (eval_polynomial_family_1 σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma analytic_frame_of_independent_eval (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hν : LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν a) y) (W : Space_1 N) :
    W ∈ Submodule.span ℂ (Set.range fun a => eval_polynomial_family_1 σ (ν a) y) ↔ C.HomogeneousOppositeMap y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => opposite_map_eval_family hs hy _, hν⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨ν a, rfl⟩

private lemma exists_independent_eval_of_span (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) : ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν a) y := by
  obtain ⟨-, ⟨V, hV⟩, h_loc_21547, -⟩ := (hC N n C).2.2 y hy
  have commuting_matrix_polynomial_relation : Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space_1 N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact h_loc_21547 _ hV _ (opposite_map_eval_family hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, h_arg_2546, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => eval_polynomial_family_1 σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [h_arg_2546, commuting_matrix_polynomial_relation, h2] at h1
    simpa using h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma curve_derivative_satisfies_homogeneous_relation {X : ℂ → Space_1 N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (h_mem_1423 : ∀ᶠ t in 𝓝 z, X t ∈ C.homogeneous_system_of_integral_extension) : C.HomogeneousOppositeMap (X z) (deriv X z) := by
  intro j
  have h1 := has_deriv_at_polynomial_eval (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := h_mem_1423.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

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

private lemma independent_frame_expansion (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hν : LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν a) y) (V : Space_1 N) :
    C.HomogeneousOppositeMap y (frame_matrix (fun a => eval_polynomial_family_1 σ (ν a) y) *ᵥ V) :=
  (analytic_frame_of_independent_eval hC hs hy hν _).1 (frame_matrix_mul_vec_mem_span _ V)

private lemma independent_frame_tangent (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 σ i y))
    {y W : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hν : LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν a) y) (hW : C.HomogeneousOppositeMap y W) :
    frame_matrix (fun a => eval_polynomial_family_1 σ (ν a) y) *ᵥ W = W :=
  frame_matrix_fixes_span hν ((analytic_frame_of_independent_eval hC hs hy hν W).2 hW)

private lemma frame_comparison_of_opposite_span (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 σ i y))
    {ν' : Fin (n + 1) → Fin R} {y y' : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hy' : y' ∈ C.homogeneous_system_of_integral_extension)
    (hν : LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν a) y) (hν' : LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν' a) y')
    (h : ∀ W, C.HomogeneousOppositeMap y W ↔ C.HomogeneousOppositeMap y' W) :
    frame_matrix (fun a => eval_polynomial_family_1 σ (ν a) y) = frame_matrix (fun a => eval_polynomial_family_1 σ (ν' a) y') :=
  frame_matrix_eq_of_span_eq hν hν' (Submodule.ext fun W => by rw [analytic_frame_of_independent_eval hC hs hy hν, analytic_frame_of_independent_eval hC hs hy' hν', h])

end Cone

section Pair

variable {C : Pair N n}

private lemma finrank_eval_family_span {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 C.value i y)) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma exists_linear_independent_eval {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    ∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) y := by
  obtain ⟨κ, a, ha, h_arg_2546, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => eval_polynomial_family_1 C.value i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    rw [h_arg_2546, finrank_eval_family_span hy] at h1
    exact h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma eval_mem_span_of_linear_independent {y : Space_1 N} {μ : Fin (n + 1) → Fin C.R} (hy : y ∈ C.homogeneous_system_of_integral_extension)
    (hμ : LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) y) (i : Fin C.R) :
    eval_polynomial_family_1 C.value i y ∈ Submodule.span ℂ (Set.range fun a => eval_polynomial_family_1 C.value (μ a) y) := by
  have hle : Submodule.span ℂ (Set.range fun a => eval_polynomial_family_1 C.value (μ a) y) ≤
      Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 C.value i y) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨μ a, rfl⟩)
  rw [Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hμ, finrank_eval_family_span hy, Fintype.card_fin])]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma specialization_mem_span_1 (hP : analytic_derivative_condition_3) {y : Space_1 N} {c : Fin n → Space_1 C.R}
    (hc : C.Dua_100 y c) (i : Fin C.R) : eval_polynomial_family_1 C.value i y ∈ Submodule.span ℂ (Set.range (C.specialization_at_marked_point y c)) := by
  obtain ⟨a₀, a, h, -⟩ := ((hP N n C y hc.1).2.1 c hc).1 (Pi.single i 1)
  have height_bihomogeneous_le : coordinate_representation_binop C.value y (Pi.single i 1) = eval_polynomial_family_1 C.value i y := by
    funext l
    simp [coordinate_representation_binop, eval_polynomial_family_1, Pi.single_apply]
  rw [← height_bihomogeneous_le, h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
  simp [Pair.specialization_at_marked_point]

private lemma analytic_at_mv_polynomial_eval_comp (p : MvPolynomial (Fin N) ℂ) {X : ℂ → Space_1 N} {z : ℂ}
    (hX : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun t => eval (X t) p) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hX.eventually_analyticAt] with s hs
  exact (has_deriv_at_polynomial_eval p hs.differentiableAt.hasDerivAt).differentiableAt

private lemma analytic_at_specialization {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.specialization_at_marked_point (X t) (c t)) z := by
  rw [analyticAt_pi_iff]
  intro a
  rw [analyticAt_pi_iff]
  intro l
  cases a using Fin.cases with
  | zero => simpa [Pair.specialization_at_marked_point] using analytic_at_mv_polynomial_eval_comp (C.euler l) hX
  | succ j =>
    simp only [Pair.specialization_at_marked_point, Fin.cons_succ, coordinate_representation_binop]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (analytic_at_mv_polynomial_eval_comp _ hX)

private lemma independent_frame_change (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) {μ μ' : Fin (n + 1) → Fin C.R}
    {y W : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) y)
    (hμ' : LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ' a) y) (hW : C.HomogeneousOppositeMap y W) :
    polynomial_family_weight C.value μ y W = polynomial_family_weight C.value μ' y W := by
  obtain ⟨X, hX, h_loc_24386, h_mem_1673, h_le_8709⟩ := exists_eventual_residue_bound hC hy hW
  subst h_loc_24386 h_mem_1673
  have hB : AnalyticAt ℂ (fun t a => eval_polynomial_family_1 C.value (μ a) (X t)) 0 :=
    analytic_at_polynomial_family_eval (fun a l => C.value (μ a) l) hX
  have exi_115 : ∀ᶠ t in 𝓝 0, X t ∈ C.homogeneous_system_of_integral_extension ∧ LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) (X t) :=
    h_le_8709.and (hX.continuousAt.tendsto.eventually (linear_independent_eval_of_prime_estimates hG hμ))
  rw [← analytic_independent_frame_estimate hL hG hX hB hμ hμ (exi_115.mono fun t ht a => eval_mem_span_of_linear_independent ht.1 ht.2 _),
    ← analytic_independent_frame_estimate hL hG hX hB hμ hμ' (exi_115.mono fun t ht a => eval_mem_span_of_linear_independent ht.1 ht.2 _)]

private lemma independent_family_comparison (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) {μ ν : Fin (n + 1) → Fin C.R}
    {y W : Space_1 N} {c : ℂ} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (ν a) (c • y)) (hW : C.HomogeneousOppositeMap y W) :
    polynomial_family_weight C.value μ y W = polynomial_family_weight C.value ν (c • y) (c • W) := by
  obtain ⟨X, hX, h_loc_24386, h_mem_1673, h_le_8709⟩ := exists_eventual_residue_bound hC hy hW
  subst h_loc_24386 h_mem_1673
  have hB : AnalyticAt ℂ (fun t a => eval_polynomial_family_1 C.value (μ a) (X t)) 0 :=
    analytic_at_polynomial_family_eval (fun a l => C.value (μ a) l) hX
  have exi_115 : ∀ᶠ t in 𝓝 0, X t ∈ C.homogeneous_system_of_integral_extension ∧ LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) (X t) :=
    h_le_8709.and (hX.continuousAt.tendsto.eventually (linear_independent_eval_of_prime_estimates hG hμ))
  have e1 := analytic_independent_frame_estimate hL hG hX hB hμ hμ (exi_115.mono fun t ht a => eval_mem_span_of_linear_independent ht.1 ht.2 _)
  have e2 := analytic_independent_frame_estimate (X := fun t => c • X t) (μ := ν) hL hG (hX.const_smul (c := c)) hB hμ hν
    (exi_115.mono fun t ht a => by
      rw [eval_family_smul C.degrees.2.1]
      exact Submodule.smul_mem _ _ (eval_mem_span_of_linear_independent ht.1 ht.2 _))
  rw [← deriv_const_smul c hX.differentiableAt]
  exact e1.symm.trans e2

private lemma independent_family_differential_condition (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) {μ : Fin (n + 1) → Fin C.R} {y : Space_1 N}
    (hμ : LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) y) : polynomial_family_weight C.value μ y y = 0 := by
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have hX : AnalyticAt ℂ (fun t : ℂ => (1 + t) • y) 0 := (analyticAt_const.add analyticAt_id).smul analyticAt_const
  have hB : AnalyticAt ℂ (fun (_ : ℂ) a => eval_polynomial_family_1 C.value (μ a) y) 0 := analyticAt_const
  have hμ0 : LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) ((1 + (0 : ℂ)) • y) := by
    rw [add_zero, one_smul]
    exact hμ
  have hlo_136 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, eval_polynomial_family_1 C.value (μ a) ((1 + t) • y) ∈
      Submodule.span ℂ (Set.range fun a => eval_polynomial_family_1 C.value (μ a) y) := Eventually.of_forall fun t a => by
    rw [eval_family_smul C.degrees.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have e := analytic_independent_frame_estimate hL hG hX hB hμ hμ0 hlo_136
  rw [hd.deriv] at e
  simpa [mem_weight_subgroup_of_block_diagonal] using e.symm

end Pair

open Classical in
private def pow_dvd_of_mem_sup_span (C : Pair N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.homogeneous_system_of_integral_extension ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν a) y then
    polynomial_frame_matrix C.value h.2.1.choose σ h.2.2.choose y else 0

private lemma analytic_span_criterion {C : Pair N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin C.R}
    {ν : Fin (n + 1) → Fin R} (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition)
    (hs : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ V, C.HomogeneousOppositeMap y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => eval_polynomial_family_1 σ i y))
    {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hμ : LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν a) y) : pow_dvd_of_mem_sup_span C σ y = polynomial_frame_matrix C.value μ σ ν y := by
  have h : y ∈ C.homogeneous_system_of_integral_extension ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => eval_polynomial_family_1 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => eval_polynomial_family_1 σ (ν a) y := ⟨hy, ⟨μ, hμ⟩, ν, hν⟩
  rw [pow_dvd_of_mem_sup_span, dite_eq_left h]
  apply matrix_eq_of_star_quadratic_eq
  intro V
  rw [weighted_matrix_quadratic_form, weighted_matrix_quadratic_form,
    frame_comparison_of_opposite_span hC hs hy hy h.2.2.choose_spec hν fun _ => Iff.rfl,
    independent_frame_change hL hG hC hy h.2.1.choose_spec hμ (independent_frame_expansion hC hs hy hν V)]

theorem boundedness_property : analytic_derivative_bound_condition := by
  intro hL hG hC hP N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C.toCone
  have h_loc_9962 : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨pow_dvd_of_mem_sup_span C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := exists_linear_independent_eval hy₀
    obtain ⟨ν, hν⟩ := exists_independent_eval_of_span hC hs hy₀
    have heq : pow_dvd_of_mem_sup_span C σ =ᶠ[𝓝[C.homogeneous_system_of_integral_extension] y₀] polynomial_frame_matrix C.value μ σ ν := by
      filter_upwards [self_mem_nhdsWithin, (linear_independent_eval_of_prime_estimates hG hμ).filter_mono nhdsWithin_le_nhds,
        (linear_independent_eval_of_prime_estimates hG hν).filter_mono nhdsWithin_le_nhds] with y hy h1 h2
      exact analytic_span_criterion hL hG hC hs hy h1 h2
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (analytic_span_criterion hL hG hC hs hy₀ hμ hν)
    have hF : Continuous fun y => fun a => eval_polynomial_family_1 σ (ν a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := continuous_at_frame_matrix hF.continuousAt hν
    have blo_104 := (continuous_complement_jacobian (indexed_polynomial_family C.value μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => complex_coordinate_matrix_1 (min_115 fun a => eval_polynomial_family_1 C.value (μ a) y)) y₀ :=
      (continuous_at_matrix_of_ne_zero ((minor_ne_zero_iff_linear_independent hG _).2 hμ)).comp
        (f := fun y => min_115 fun a => eval_polynomial_family_1 C.value (μ a) y) (continuous_minor_of_eval_family C.value μ).continuousAt
    unfold polynomial_frame_matrix
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := exists_linear_independent_eval hy
    obtain ⟨ν, hν⟩ := exists_independent_eval_of_span hC hs hy
    have hK := analytic_span_criterion hL hG hC hs hy hμ hν
    have h_loc_10816 : (polynomial_frame_matrix C.value μ σ ν y).PosSemidef :=
      (matrix_pos_semidef_of_ne_zero hG ((minor_ne_zero_iff_linear_independent hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨h_mem_2305, ⟨V, hV⟩, -⟩ := (hC N n C.toCone).2.2 y hy
    refine ⟨by rw [hK]; exact h_loc_10816, ?_, fun c hc => ?_⟩
    · have hyT : C.HomogeneousOppositeMap y y := by simpa using hV.2.1 0
      rw [hK, h_loc_9962, ← h_loc_10816.dotProduct_mulVec_zero_iff, weighted_matrix_quadratic_form,
        independent_frame_tangent hC hs hy              hν hyT]
      simpa using independent_family_differential_condition hL hG hμ
    · obtain ⟨h_mem_2362, htan⟩ := h_mem_2305 c hc
      obtain ⟨μ', hμ'⟩ := exists_linear_independent_eval h_mem_2362
      obtain ⟨ν', hν'⟩ := exists_independent_eval_of_span hC hs h_mem_2362
      have hiff : ∀ W, C.HomogeneousOppositeMap (c • y) W ↔ C.HomogeneousOppositeMap y W := by
        intro W
        refine ⟨fun h => ?_, htan W⟩
        have h' := (((hC N n C.toCone).2.2 _ h_mem_2362).1 c⁻¹ (inv_ne_zero hc)).2 W h
        simpa [smul_smul, inv_mul_cancel₀ hc] using h'
      rw [hK, analytic_span_criterion hL hG hC hs h_mem_2362 hμ' hν']
      have hm : polynomial_frame_matrix C.value μ σ ν y = (‖c‖ ^ 2 : ℝ) • polynomial_frame_matrix C.value μ' σ ν' (c • y) := by
        apply matrix_eq_of_star_quadratic_eq
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, weighted_matrix_quadratic_form, weighted_matrix_quadratic_form,
          frame_comparison_of_opposite_span hC hs h_mem_2362 hy hν' hν hiff]
        have hT := independent_frame_expansion hC hs hy hν W
        have key := independent_family_comparison hL hG hC hy hμ hμ' (homogeneous_opposite_map_smul_1 hT c⁻¹)
        rw [smul_inv_smul₀ hc, polynomial_family_weight_smul] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X c z hX hc hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := exists_linear_independent_eval hy
    obtain ⟨ν, hν⟩ := exists_independent_eval_of_span hC hs hy
    rw [exists_hermitian_quadratic_potential, analytic_span_criterion hL hG hC hs hy hμ hν, h_loc_9962, weighted_matrix_quadratic_form, Complex.ofReal_re,
      independent_frame_tangent hC hs hy hν (curve_derivative_satisfies_homogeneous_relation hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact analytic_independent_frame_estimate hL hG hX (analytic_at_specialization hX hc) hF.self_of_nhds.2 hμ
      (hF.mono fun t ht _ => specialization_mem_span_1 hP ht _)

end w_arith.Hyperbolic_1.Log_1
