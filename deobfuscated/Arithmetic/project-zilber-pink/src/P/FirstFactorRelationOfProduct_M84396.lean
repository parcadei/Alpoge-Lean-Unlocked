import P.EmbeddingWeightHypotheses_M35156
import P.EvalNeZeroIffEventually_M46436

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.coordinate_algebra_analytic_independence
open finite_scale_index PeriodDomainRepresentation Matrix MvPolynomial
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (Alg_100 FilteredMatrixExpansion ideal_locus_condition)

section
variable {κ κ' ι : Type} {x y z : κ → ℂ} {x' y' : κ' → ℂ} {α : ι → κ →₀ ℕ} {N : ℕ}
theorem homogeneous_coordinate_ratios (h : HomogeneousEliminationData x y) (c₀ c : κ) : y c / y c₀ = x c / x c₀ := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem polarization_symm (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x :=
  let ⟨s, s0, e⟩ := h
  ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem div_eq_of_homogeneous_elimination_1 (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z :=
  let ⟨s, s0, e⟩ := h
  let ⟨t, t0, e'⟩ := h'
  ⟨t * s, mul_ne_zero t0 s0, by rw [e', e, smul_smul]⟩
theorem homogeneous_elimination_reindex (f : κ' → κ) (h : HomogeneousEliminationData x y) : HomogeneousEliminationData (fun i => x (f i)) fun i => y (f i) := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s, s0, rfl⟩
theorem ratio_eq_of_homogeneous_elimination_1 {c : κ} (h : x c ≠ 0) : HomogeneousEliminationData (fun k => x k / x c) x := ⟨x c, h, funext fun _ => (mul_div_cancel₀ _ h).symm⟩
def first_factor_relation_of_product (x : κ → ℂ) (x' : κ' → ℂ) (i : κ × κ') : ℂ := x i.1 * x' i.2
theorem product_vector_ne_zero (n : x ≠ 0) (n' : x' ≠ 0) : first_factor_relation_of_product x x' ≠ 0 :=
  let ⟨c, h⟩ := Function.ne_iff.1 n
  let ⟨c', h'⟩ := Function.ne_iff.1 n'
  Function.ne_iff.2 ⟨(c, c'), mul_ne_zero h h'⟩
theorem product_coordinate_div (i j : κ × κ') : first_factor_relation_of_product x x' i / first_factor_relation_of_product x x' j = x i.1 / x j.1 * (x' i.2 / x' j.2) := mul_div_mul_comm _ _ _ _
theorem homogeneous_relation_product (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData x' y') : HomogeneousEliminationData (first_factor_relation_of_product x x') (first_factor_relation_of_product y y') := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem exists_nonzero_factor_scalars (n : y ≠ 0) (n' : y' ≠ 0) (h : HomogeneousEliminationData (first_factor_relation_of_product x x') (first_factor_relation_of_product y y')) : HomogeneousEliminationData x y ∧ HomogeneousEliminationData x' y' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨c', hc'⟩ := Function.ne_iff.1 n'
  replace hc : y c ≠ 0 := hc
  replace hc' : y' c' ≠ 0 := hc'
  replace e : ∀ i j, y i * y' j = s * (x i * x' j) := fun i j => congrFun e (i, j)
  have n0 := right_ne_zero_of_mul ((e c c').symm.trans_ne (mul_ne_zero hc hc'))
  refine ⟨⟨s * x' c' / y' c', div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hc', funext fun i => ?_⟩,
    s * x c / y c, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hc, funext fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc', e]; ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc, mul_comm, e]; ring
theorem matrix_image_eq_eval_monomial (α : ι → κ →₀ ℕ) (x : κ → ℂ) (i : ι) : is_admissible_matrix.compare_compatible_matrix_images α x i = eval x (monomial (α i) 1) := by
  rw [eval_monomial, one_mul]; rfl
theorem compatible_images_preserve_relation (h : ∀ i, (α i).degree = N) (p : HomogeneousEliminationData x y) : HomogeneousEliminationData (is_admissible_matrix.compare_compatible_matrix_images α x) (is_admissible_matrix.compare_compatible_matrix_images α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => by
    rw [Pi.smul_apply, matrix_image_eq_eval_monomial, matrix_image_eq_eval_monomial, is_admissible_matrix.homogeneous_ideal_vanishes_smul (isHomogeneous_monomial _ (h i))]; rfl⟩
theorem coordinate_ratio_mem_1 (h : ∀ i, (α i).degree = N) {K : Subfield ℂ} (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) :
    is_admissible_matrix.compare_compatible_matrix_images α x i / is_admissible_matrix.compare_compatible_matrix_images α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [homogeneous_coordinate_ratios (compatible_images_preserve_relation h (ratio_eq_of_homogeneous_elimination_1 hc))]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
end

theorem theta_ratio_density_criterion (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ Alg_100}) : ideal_locus_condition θ Alg_100 W :=
  (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ W θ).2 Alg_100 W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ Alg_100} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))

theorem exists_primitive_residue_multiple {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ c, IsAlgebraic ℚ c ∧ ∀ σ : ℂ ≃+* ℂ, σ c = c → σ a = a ∧ σ b = b := by
  have := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  obtain ⟨c, hc⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ {a, b})
  refine ⟨c, (IsAlgebraic.of_finite ℚ c).algebraMap, fun σ s => ?_⟩
  have f : ∀ t ∈ IntermediateField.adjoin ℚ {c}, σ t = t := fun t h => by
    induction h using IntermediateField.adjoin_induction with
    | mem t h => exact h ▸ s
    | algebraMap q => simp
    | add _ _ _ _ u v => simp [u, v]
    | inv _ _ u => simp [u]
    | mul _ _ _ _ u v => simp [u, v]
  exact ⟨f ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial),
    f ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial)⟩

variable {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} {B : PeriodDomainRepresentation g} {σ : ℂ ≃+* ℂ}
theorem exists_common_degree (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) : ∃ N, ∀ i, (D.α i).degree = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
theorem filtered_expansion_of_coordinate_ratios (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) {κ : Type} {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {p p' : B.P r}
    (h : FilteredMatrixExpansion (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ p.1 p'.1) (h' : FilteredMatrixExpansion B.D.X θ σ p.2 p'.2) : FilteredMatrixExpansion (B.X r) (exists_generators_with_coordinate_ratios D.θ θ) σ p p' := by
  obtain ⟨N, hN⟩ := exists_common_degree D
  refine ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ?_⟩
  rw [show (fun i => σ (exists_generators_with_coordinate_ratios D.θ θ p i)) = first_factor_relation_of_product (is_admissible_matrix.compare_compatible_matrix_images D.α fun i => σ (is_admissible_matrix.co M p.1 i)) fun i => σ (θ p.2 i) from
    funext fun i => by simp only [exists_generators_with_coordinate_ratios, first_factor_relation_of_product, is_admissible_matrix.dist_le_of_observable_family_close.θ, is_admissible_matrix.compare_compatible_matrix_images, map_mul, map_finsuppProd, map_pow]]
  exact homogeneous_relation_product (compatible_images_preserve_relation hN h.2.2) h'.2.2
theorem image_mem_iff_of_transform {p : B.P r} (h : p ∈ B.X r) : B.image_kernel_factorizations p ∈ B.E.X := (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.1 h.1.2, h.2⟩

theorem level_compatibility_of_galois_comparison (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) : analytic_polynomial_hypothesis_9 := fun D C M p m0 ad_cube_apply_eq_ad_apply h i j => by
  refine is_admissible_matrix.mem_of_is_algebraic ((a.G.f.siegel_algebra_condition_1 Alg_100 inferInstance).2.1 _ (((x.polynomial_continuity_condition_holds_1 D).1.image fun z => C.θ M z i / C.θ M z j).mono ?_))
  rintro _ ⟨σ, s, rfl⟩
  have e := C.ex M σ m0 ad_cube_apply_eq_ad_apply (s _ (is_admissible_matrix.mem_algebraic_numbers_iff_1.2 (C.base M m0 ad_cube_apply_eq_ad_apply).2))
  obtain ⟨p', u, m, c⟩ := e.1 p h.1
  exact ⟨p', (y.polynomial_elimination_of_local_criteria D C σ p p' u m h).1, (homogeneous_coordinate_ratios (e.2 p p' u m c).2.2 j i).trans (map_div₀ σ _ _).symm⟩
end ArithmeticMatrix.coordinate_algebra_analytic_independence
