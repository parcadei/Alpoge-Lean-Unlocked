import P.ExistsMultipleOfEigenvalueMem_M99354
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector.has_maximal_galois_displacement
variable {n r : ℕ}

theorem weighted_fibre_sum_recovers_target (y : Fin r → E n) (i : Fin r) : weighted_sum_on_count_fibre (flat_bound_of_surjective_tests y) i = y i := by
  funext j; simp only [weighted_sum_on_count_fibre, flat_bound_of_surjective_tests, Equiv.symm_apply_apply]
theorem flat_bound_weighted_fibre_sum (y : E (r * n)) : flat_bound_of_surjective_tests (fun i => weighted_sum_on_count_fibre y i) = y := by
  funext a; simp only [weighted_sum_on_count_fibre, flat_bound_of_surjective_tests, Prod.mk.eta, Equiv.apply_symm_apply]
theorem uncurry_single_apply (i i' : Fin r) (j : Fin n) (c : ℂ) :
    weighted_sum_on_count_fibre (Pi.single (finProdFinEquiv (i', j)) c : E (r * n)) i = if i = i' then Pi.single j c else 0 := by
  funext k
  by_cases h : i = i' <;> simp [weighted_sum_on_count_fibre, Pi.single_apply, h]

def exists_congruent_lift_of_small_coordinates (f : Fin r → E n → E n) : E (r * n) → E (r * n) := fun z => flat_bound_of_surjective_tests fun i => f i (weighted_sum_on_count_fibre z i)

section
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
def local_property_of_uniform_presentations (i : Fin r) : E (r * n) →L[𝕜] E n := ContinuousLinearMap.pi fun j => .proj (finProdFinEquiv (i, j))
def growth_coordinate_locus : (Fin r → E n) →L[𝕜] E (r * n) := ContinuousLinearMap.pi fun a =>
  (ContinuousLinearMap.proj (finProdFinEquiv.symm a).2 : E n →L[𝕜] ℂ) ∘L .proj (finProdFinEquiv.symm a).1
variable {𝕜}
def eval_sum_elim_eq_algebra_map_mul (A : Fin r → E n →L[𝕜] E n) : E (r * n) →L[𝕜] E (r * n) := growth_coordinate_locus 𝕜 ∘L ContinuousLinearMap.pi fun i => A i ∘L local_property_of_uniform_presentations 𝕜 i
theorem specialize_block_matrix (A : Fin r → E n →L[𝕜] E n) (w : E (r * n)) : eval_sum_elim_eq_algebra_map_mul A w = flat_bound_of_surjective_tests fun i => A i (weighted_sum_on_count_fibre w i) := rfl
theorem has_fderiv_at_coordinate_family {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, DifferentiableAt 𝕜 (f i) (weighted_sum_on_count_fibre z i)) :
    HasFDerivAt (exists_congruent_lift_of_small_coordinates f) (eval_sum_elim_eq_algebra_map_mul fun i => fderiv 𝕜 (f i) (weighted_sum_on_count_fibre z i)) z :=
  (growth_coordinate_locus 𝕜).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => HasFDerivAt.comp z (h i).hasFDerivAt (local_property_of_uniform_presentations 𝕜 i).hasFDerivAt)
theorem smooth_at_of_fibre_condition {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt 𝕜 ∞ (f i) (weighted_sum_on_count_fibre z i)) : ContDiffAt 𝕜 ∞ (exists_congruent_lift_of_small_coordinates f) z :=
  (growth_coordinate_locus 𝕜).contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => ContDiffAt.comp z (h i) (local_property_of_uniform_presentations 𝕜 i).contDiff.contDiffAt)
theorem block_operator_comp (A B : Fin r → E n →L[𝕜] E n) : eval_sum_elim_eq_algebra_map_mul A ∘L eval_sum_elim_eq_algebra_map_mul B = eval_sum_elim_eq_algebra_map_mul fun i => A i ∘L B i := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, specialize_block_matrix, weighted_fibre_sum_recovers_target]
end

theorem linear_approximation_family_apply (A : Fin r → E n →L[ℝ] E n) : dist_le_of_approximates_linear (eval_sum_elim_eq_algebra_map_mul A) = eval_sum_elim_eq_algebra_map_mul fun i => dist_le_of_approximates_linear (A i) :=
  ContinuousLinearMap.ext fun _ => funext fun _ => rfl

def ope_100 : Fin (r * n) ≃ Fin n × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
def norm_sq_mul_pow_le_sum_of_squares (g : Fin r → transform_compatible n) : transform_compatible (r * n) := (blockDiagonal g).submatrix ope_100 ope_100
theorem block_diagonal_entry_2 (g : Fin r → transform_compatible n) (i i' : Fin r) (j j' : Fin n) :
    norm_sq_mul_pow_le_sum_of_squares g (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = if i = i' then g i j j' else 0 := by
  simp only [norm_sq_mul_pow_le_sum_of_squares, ope_100, submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    blockDiagonal_apply]
theorem derivative_matrix_block_identity (A : Fin r → E n →L[ℝ] E n) : exists_section_derivative_matrix (eval_sum_elim_eq_algebra_map_mul A) = norm_sq_mul_pow_le_sum_of_squares fun i => exists_section_derivative_matrix (A i) := by
  ext a b
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [block_diagonal_entry_2]
  show weighted_sum_on_count_fibre (eval_sum_elim_eq_algebra_map_mul A (Pi.single _ 1)) i j = _
  rw [specialize_block_matrix, weighted_fibre_sum_recovers_target, uncurry_single_apply]
  by_cases h : i = i' <;> simp [h, exists_section_derivative_matrix]
theorem pull_block_sum (A : Fin r → E n →L[ℝ] E n) (g : Fin r → transform_compatible n) : pull (eval_sum_elim_eq_algebra_map_mul A) (norm_sq_mul_pow_le_sum_of_squares g) = norm_sq_mul_pow_le_sum_of_squares fun i => pull (A i) (g i) := by
  unfold pull
  rw [derivative_matrix_block_identity]
  unfold norm_sq_mul_pow_le_sum_of_squares
  rw [transpose_submatrix, ← submatrix_map, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal_transpose,
    blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul, ← blockDiagonal_mul]
theorem dot_product_block_mul_vec (g : Fin r → transform_compatible n) (w v : E (r * n)) : w ⬝ᵥ norm_sq_mul_pow_le_sum_of_squares g *ᵥ v = ∑ i, weighted_sum_on_count_fibre w i ⬝ᵥ g i *ᵥ weighted_sum_on_count_fibre v i := by
  simp only [dotProduct, mulVec]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [block_diagonal_entry_2, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl
theorem transformation_factor_block_sum (g : Fin r → transform_compatible n) (w : E (r * n)) : transformation_factor (norm_sq_mul_pow_le_sum_of_squares g) w = ∑ i, transformation_factor (g i) (weighted_sum_on_count_fibre w i) := by
  unfold transformation_factor
  rw [dot_product_block_mul_vec, Complex.re_sum]
  rfl
theorem pos_def_block_sum {g : Fin r → transform_compatible n} (h : ∀ i, (g i).PosDef) : (norm_sq_mul_pow_le_sum_of_squares g).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold norm_sq_mul_pow_le_sum_of_squares IsHermitian
    rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, funext fun i => (h i).1.eq]
  · rw [dot_product_block_mul_vec]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact Finset.sum_pos' (fun l _ => (h l).posSemidef.dotProduct_mulVec_nonneg (weighted_sum_on_count_fibre x l))
      ⟨i, Finset.mem_univ _, (h i).dotProduct_mulVec_pos (x := weighted_sum_on_count_fibre x i) fun e => ha (congrFun e j)⟩

def prime_weight_term : (Fin r → E n) ≃ₜ E (r * n) where
  toFun := flat_bound_of_surjective_tests
  invFun y := fun i => weighted_sum_on_count_fibre y i
  left_inv y := funext (weighted_fibre_sum_recovers_target y)
  right_inv := flat_bound_weighted_fibre_sum
  continuous_toFun := (growth_coordinate_locus ℂ).continuous
  continuous_invFun := continuous_pi fun i => (local_property_of_uniform_presentations ℂ i).continuous

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : Y ≃ₜ (Fin r → X))
def joint_weight_filtration (c : Fin r → AnalyticLocalSection n X) (c' : AnalyticLocalSection (r * n) Y) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = flat_bound_of_surjective_tests fun i => c i (π y i)
def mk (c : Fin r → AnalyticLocalSection n X) : AnalyticLocalSection (r * n) Y :=
  π.transOpenPartialHomeomorph ((OpenPartialHomeomorph.pi c).transHomeomorph prime_weight_term)
theorem joint_weight_filtration_mk (c : Fin r → AnalyticLocalSection n X) : joint_weight_filtration π c (mk π c) :=
  ⟨Set.ext fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩, fun _ _ => rfl⟩

variable {π} {c d : Fin r → AnalyticLocalSection n X} {c' d' : AnalyticLocalSection (r * n) Y} {y : Y}
theorem joint_weight_filtration.pow_mul_mem_of_span_mul_le (h : joint_weight_filtration π c c') : y ∈ c'.source ↔ ∀ i, π y i ∈ (c i).source := by rw [h.1]; rfl
theorem joint_weight_filtration.at (h : joint_weight_filtration π c c') (hy : y ∈ c'.source) (i : Fin r) : weighted_sum_on_count_fibre (c' y) i = c i (π y i) := by rw [h.2 y hy, weighted_fibre_sum_recovers_target]
theorem joint_weight_filtration.ev (h : joint_weight_filtration π c c') (hy : y ∈ c'.source) {P : Fin r → E n → Prop} (hP : ∀ i, ∀ᶠ z in 𝓝 (c i (π y i)), P i z) :
    ∀ᶠ z in 𝓝 (c' y), ∃ x ∈ c'.source, z = c' x ∧ ∀ i, P i (c i (π x i)) := by
  have e : ∀ i, ∀ᶠ z in 𝓝 (c' y), P i (weighted_sum_on_count_fibre z i) := fun i =>
    ((local_property_of_uniform_presentations ℂ i).continuous.tendsto' _ _ (h.at hy i)).eventually (hP i)
  filter_upwards [c'.open_target.mem_nhds (c'.map_source hy), eventually_all.2 e] with z hz hz'
  refine ⟨_, c'.map_target hz, (c'.right_inv hz).symm, fun i => ?_⟩
  rw [← h.at (c'.map_target hz), c'.right_inv hz]
  exact hz' i
theorem joint_weight_filtration.homogeneous_relations_change_basis (h : joint_weight_filtration π c c') (h' : joint_weight_filtration π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source) :
    d' ∘ c'.symm =ᶠ[𝓝 (c' y)] exists_congruent_lift_of_small_coordinates fun i => d i ∘ (c i).symm := by
  filter_upwards [h.ev hy (P := fun _ _ => True) fun _ => Eventually.of_forall fun _ => trivial,
    (c'.continuousAt_symm (c'.map_source hy)).preimage_mem_nhds (d'.open_source.mem_nhds (by rwa [c'.left_inv hy]))] with z hz hz'
  obtain ⟨x, hx, rfl, -⟩ := hz
  show d' (c'.symm (c' x)) = flat_bound_of_surjective_tests fun i => d i ((c i).symm (weighted_sum_on_count_fibre (c' x) i))
  rw [h'.2 _ hz', c'.left_inv hx]
  exact congrArg flat_bound_of_surjective_tests (funext fun i => by rw [h.at hx, (c i).left_inv (h.pow_mul_mem_of_span_mul_le.1 hx i)])
theorem joint_weight_filtration.trdeg_of_independent_coordinate_polynomials (h : joint_weight_filtration π c c') (h' : joint_weight_filtration π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source)
    (hd : ∀ i, DifferentiableAt ℂ (d i ∘ (c i).symm) (c i (π y i))) :
    DifferentiableAt ℂ (d' ∘ c'.symm) (c' y) ∧ trdeg_of_independent_coordinate_polynomials c' d' (c' y) = eval_sum_elim_eq_algebra_map_mul fun i => trdeg_of_independent_coordinate_polynomials (c i) (d i) (c i (π y i)) := by
  simp only [← h.at hy] at hd ⊢
  exact ⟨((has_fderiv_at_coordinate_family hd).congr_of_eventuallyEq (h.homogeneous_relations_change_basis h' hy hy')).differentiableAt,
    ((has_fderiv_at_coordinate_family fun i => (hd i).restrictScalars ℝ).congr_of_eventuallyEq (h.homogeneous_relations_change_basis h' hy hy')).fderiv⟩

variable [ChartedSpace (E n) X] [ChartedSpace (E (r * n)) Y]
  (chart_at_center_eq_self : ∀ y, joint_weight_filtration π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (h : joint_weight_filtration π c c') (hc : ∀ i, differentiable_chart_transitions (c i))
include chart_at_center_eq_self h hc
theorem integral_of_derivation_valuation_bounds : differentiable_chart_transitions c' := fun x₀ x hx =>
  have q := fun i => hc i (π x₀ i) (π x i) ⟨h.pow_mul_mem_of_span_mul_le.1 hx.1 i, (chart_at_center_eq_self x₀).pow_mul_mem_of_span_mul_le.1 hx.2 i⟩
  ⟨(h.trdeg_of_independent_coordinate_polynomials (chart_at_center_eq_self x₀) hx.1 hx.2 fun i => (q i).1).1, ((chart_at_center_eq_self x₀).trdeg_of_independent_coordinate_polynomials h hx.2 hx.1 fun i => (q i).2).1⟩
theorem section_linearization_product (hy : y ∈ c'.source) : toP c' (c' y) = eval_sum_elim_eq_algebra_map_mul (fun i => toP (c i) (c i (π y i))) ∧
    section_linearization c' (c' y) = eval_sum_elim_eq_algebra_map_mul fun i => section_linearization (c i) (c i (π y i)) := by
  have q := fun i => hc i (π y i) (π y i) ⟨h.pow_mul_mem_of_span_mul_le.1 hy i, mem_chart_source _ _⟩
  have e := fun i => (c i).left_inv (h.pow_mul_mem_of_span_mul_le.1 hy i)
  simp only [toP, section_linearization, c'.left_inv hy, e]
  exact ⟨(h.trdeg_of_independent_coordinate_polynomials (chart_at_center_eq_self y) hy (mem_chart_source _ _) fun i => (q i).1).2,
    ((chart_at_center_eq_self y).trdeg_of_independent_coordinate_polynomials h (mem_chart_source _ _) hy fun i => (q i).2).2⟩
end ProjectiveVarieties_1.centralizes_rational_vector.has_maximal_galois_displacement
