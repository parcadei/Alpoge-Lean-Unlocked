module

public import P.EquivariantVectorCovectorFamily_M37070
public import P.FlatConditionTranspose_M29062
import P.PartialAddInterchange_M65867
import P.ExistsBoundedIntegralRealization_M33384
import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeContinuity_1
open MetricCone EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K}
variable {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} {X Y : EquivariantVectorCovectorFamily a}

theorem action_smul {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.adjoint_sub_eq_smul_imaginary_unit g (t • x) = t • a.adjoint_sub_eq_smul_imaginary_unit g x := map_cone_smul _ _ t x

theorem shadow_map_add_pair {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) (x y : M.F) :
    a.adjoint_sub_eq_smul_imaginary_unit g (x ⊞₂ y) = a.adjoint_sub_eq_smul_imaginary_unit g x ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g y := map_binary_sum _ _ x y

theorem continuous_subobject_action {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) : Continuous (a.adjoint_sub_eq_smul_imaginary_unit g) :=
  (induced_map_isometry _ _).continuous

theorem exists_computable_monotone_filtration_bound {v : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (h : φ v ≠ 0) :
    ∃ g : residue_linear_subgroup p, ∀ X : EquivariantVectorCovectorFamily a, X.F v = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 0) ∧ X.H φ = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 0) := by
  obtain ⟨g, wed_100, hg⟩ := fraction_ring_product_criterion hφ h
  refine ⟨g, fun X => ⟨?_, ?_⟩⟩
  · rw [← wed_100]; exact (X.equivariant_on_nonzero g _ (exponent_ne_zero_1 0)).symm
  · rw [← X.h_smul _ φ (inv_ne_zero h), ← hg]; exact (X.dual_equivariant g _ (coordinate_functional_condition 0)).symm

theorem coordinate_functional_basis_ne_zero (i : ℕ) : indexed_coordinate_functional p i (e p i) ≠ 0 := by simp

theorem compatible_pair_at (X : EquivariantVectorCovectorFamily a) (i : ℕ) : Mri_100.compatible_ring_filtrations (X.f i) (X.h i) :=
  X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (coordinate_functional_basis_ne_zero i)

theorem weighted_matrix_of_scale_le (h : theta_transformation_law X Y) (i j : ℕ) : Y.local_height_condition_on_valuation_subring i (X.f j) :=
  h.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (coordinate_functional_basis_ne_zero i) (exponent_ne_zero_1 j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij]))

theorem theta_transform_mem (h : theta_transformation_law X Y) (i j : ℕ) : Y.local_height_condition_on_valuation_subring i (X.h j) :=
  h.weighted_matrix_of_theta_law (coordinate_functional_condition i) (coordinate_functional_basis_ne_zero i) (coordinate_functional_condition j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij.symm]))

theorem bilinear_form_eq_zero_of_ne_1 (h : theta_transformation_law X Y) {i j : ℕ} (hij : i ≠ j) : matrix_family_bilinear_form (X.f i) (Y.h j) = 0 := by
  rw [h.theta_pairing_eq_ite (coordinate_functional_condition j) (exponent_ne_zero_1 i)]; simp [hij.symm]

theorem bilinear_form_eq_zero_of_ne_2 (h : theta_transformation_law X Y) {i j : ℕ} (hij : i ≠ j) : matrix_family_bilinear_form (X.h i) (Y.f j) = 0 := by
  rw [matrix_family_pairing_comm, h.symm.theta_pairing_eq_ite (coordinate_functional_condition i) (exponent_ne_zero_1 j)]; simp [hij]

theorem bilinear_form_eq_zero_of_ne (h : theta_transformation_law X Y) {i j : ℕ} (hij : i ≠ j) : matrix_family_bilinear_form (X.f i) (Y.f j) = 0 :=
  h.pairing_eq_zero_of_independent <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij] using congrArg (indexed_coordinate_functional p i) hst,
      by simpa [hij.symm] using congrArg (indexed_coordinate_functional p j) hst⟩

theorem bilinear_form_eq_zero_of_ne_3 (h : theta_transformation_law X Y) {i j : ℕ} (hij : i ≠ j) : matrix_family_bilinear_form (X.h i) (Y.h j) = 0 :=
  h.pairing_eq_zero_of_linear_independent (coordinate_functional_condition i) (coordinate_functional_condition j) <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij.symm] using LinearMap.congr_fun hst (e p i),
      by simpa [hij] using LinearMap.congr_fun hst (e p j)⟩

section Two
variable {L : Type*} [CompleteValuedLattice L] {n n' m m' x y : Mri_100 L} (hn : Mri_100.compatible_ring_filtrations n n') (hm : Mri_100.compatible_ring_filtrations m m')
  (exi_136 : Mri_100.weighted_witt_matrix_condition m m' n) (mem_succ_of_bounded_iteration : Mri_100.weighted_witt_matrix_condition n n' x) (ny : Mri_100.weighted_witt_matrix_condition n n' y) (homogeneous_relation_matrix : Mri_100.weighted_witt_matrix_condition m m' x)
  (my : Mri_100.weighted_witt_matrix_condition m m' y)
include hn hm exi_136 mem_succ_of_bounded_iteration ny homogeneous_relation_matrix my
theorem bounded_parameter_comparison_1 : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [binary_sum_comm (n ⊞₂ m), binary_sum_comm n x, binary_sum_comm m y]
  exact (HomogeneousEliminationData.partial_add_interchange hn hm (hn.exists_bounded_integral_realization mem_succ_of_bounded_iteration) (hn.exists_bounded_integral_realization ny) (hm.exists_bounded_integral_realization homogeneous_relation_matrix) (hm.exists_bounded_integral_realization my) (hm.exists_bounded_integral_realization exi_136)).symm

theorem pairing_add_eq_zero (h₁ : matrix_family_bilinear_form n x = 0) (h₂ : matrix_family_bilinear_form n y = 0) (h₃ : matrix_family_bilinear_form m x = 0)
    (h₄ : matrix_family_bilinear_form m y = 0) : matrix_family_bilinear_form (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [matrix_family_pairing_comm, hm.pairing_box_add_of_opposite exi_136 (hm.weighted_matrix_condition_add_2 homogeneous_relation_matrix my), matrix_family_pairing_comm _ n, matrix_family_pairing_comm _ m,
    hn.pairing_add_of_complementary mem_succ_of_bounded_iteration ny, hm.pairing_add_of_complementary homogeneous_relation_matrix my, h₁, h₂, h₃, h₄, add_zero, add_zero]
end Two

theorem vector_sum_interchange (h : theta_transformation_law X Y) {u v : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ)
    (hu : φ u ≠ 0) (wed_100 : v ≠ 0) (h₀ : φ v = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) := by
  have k := fun {Z W : EquivariantVectorCovectorFamily a} (c : theta_transformation_law Z W) => c.weighted_condition_of_kernel_or_span hφ hu wed_100 (.inl h₀)
  exact bounded_parameter_comparison_1 (X.compatible_pair_of_eval_ne_zero hφ hu) (Y.compatible_pair_of_eval_ne_zero hφ hu) (h.weighted_condition_of_kernel_or_span hφ hu (fun e => hu (by simp [e]))
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.theta_transformation_refl) (k h.symm) (k h) (k Y.theta_transformation_refl)

theorem covector_sum_interchange (h : theta_transformation_law X Y) {u : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ)
    (hu : φ u ≠ 0) (hψ : etale_chart_condition p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) := by
  have k := fun {Z W : EquivariantVectorCovectorFamily a} (c : theta_transformation_law Z W) => (c.weighted_matrix_of_theta_law hφ hu hψ (.inl h₀)).symm
  exact bounded_parameter_comparison_1 (X.compatible_pair_of_eval_ne_zero hφ hu).symm (Y.compatible_pair_of_eval_ne_zero hφ hu).symm (h.weighted_matrix_of_theta_law hφ hu hφ
    (.inr ⟨1, (one_smul _ _).symm⟩)).symm (k X.theta_transformation_refl) (k h.symm) (k h) (k Y.theta_transformation_refl)

theorem sum_interchange (h : theta_transformation_law X Y) {u : finite_coordinate_space p} {ψ : CommonFormallyEtaleHypersurfaceChart p} (hu : u ≠ 0)
    (hψ : etale_chart_condition p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero_1 hu
  have hφ := coordinate_functional_condition (p := p) i
  have k := fun {Z W : EquivariantVectorCovectorFamily a} (c : theta_transformation_law Z W) => c.weighted_matrix_of_theta_law hφ hi hψ (.inl h₀)
  exact bounded_parameter_comparison_1 (X.compatible_pair_of_eval_ne_zero hφ hi) (Y.compatible_pair_of_eval_ne_zero hφ hi) (h.weighted_condition_of_kernel_or_span hφ hi hu
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.theta_transformation_refl) (k h.symm) (k h) (k Y.theta_transformation_refl)

theorem initial_dist_eq (h : theta_transformation_law X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.adj_100.galois_family_estimate Y.adj_100 h.2.1 h.symm.1

section MeasurePreservingSubmoduleMap
variable (d : EquivariantSubobjectMap a b) (hX : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (X.f 0)) (d.adjoint_sub_eq_smul_imaginary_unit (X.h 0)))
include hX
theorem adjoint_pairing_compatibility {v : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (h : φ v ≠ 0) :
    Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (X.F v)) (d.adjoint_sub_eq_smul_imaginary_unit (X.H φ)) := by
  obtain ⟨g, hg⟩ := exists_computable_monotone_filtration_bound (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.map_action_1, d.map_action_1]
  exact (compatible_pair_map_iff _ _).2 hX

theorem action_preserves_binary_sum {v : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : Mri_100.weighted_witt_matrix_condition (X.F v) (X.H φ) z) : d.adjoint_sub_eq_smul_imaginary_unit (z ⊞₂ X.F v) = d.adjoint_sub_eq_smul_imaginary_unit z ⊞₂ d.adjoint_sub_eq_smul_imaginary_unit (X.F v) :=
  map_sum_of_pairing_le d.toMeasurePreservingSubmoduleMap (transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap (adjoint_pairing_compatibility d hX hφ h) hz).2.1.le

theorem adjoint_map_add_period {v : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : Mri_100.weighted_witt_matrix_condition (X.F v) (X.H φ) z) : d.adjoint_sub_eq_smul_imaginary_unit (z ⊞₂ X.H φ) = d.adjoint_sub_eq_smul_imaginary_unit z ⊞₂ d.adjoint_sub_eq_smul_imaginary_unit (X.H φ) :=
  map_sum_of_pairing_le d.toMeasurePreservingSubmoduleMap (transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap (adjoint_pairing_compatibility d hX hφ h).symm hz.symm).2.1.le
end MeasurePreservingSubmoduleMap

section TwoPointTestFunction
variable {S : ℕ → EquivariantVectorCovectorFamily a}
theorem exists_vector_limit_of_initial_value {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : finite_coordinate_space p}
    (wed_100 : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : EquivariantVectorCovectorFamily a, X.f 0 = x → X.F v = y := by
  obtain ⟨g, hg⟩ := exists_computable_monotone_filtration_bound (a := a) (coordinate_functional_condition _) (exists_coordinate_ne_zero_1 wed_100).choose_spec
  exact ⟨a.adjoint_sub_eq_smul_imaginary_unit g x, (((continuous_subobject_action a g).tendsto x).comp h).congr fun n => (hg (S n)).1.symm,
    fun X hX => by rw [(hg X).1, hX]⟩

theorem exists_covector_limit_of_initial_value {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : CommonFormallyEtaleHypersurfaceChart p}
    (hφ : etale_chart_condition p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : EquivariantVectorCovectorFamily a, X.h 0 = x → X.H φ = y := by
  obtain ⟨g, hg⟩ := exists_computable_monotone_filtration_bound (a := a) hφ (exists_nonzero_of_etale hφ).choose_spec
  exact ⟨a.adjoint_sub_eq_smul_imaginary_unit g x, (((continuous_subobject_action a g).tendsto x).comp h).congr fun n => (hg (S n)).2.symm,
    fun X hX => by rw [(hg X).2, hX]⟩

theorem theta_transformation_law_of_tendsto (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, theta_transformation_law (S n) Y) :
    theta_transformation_law X Y := by
  have closed : IsClosed {z | Y.local_height_condition_on_valuation_subring 0 z} := by
    simp only [local_height_condition_on_valuation_subring, Y.adj_100.weighted_condition_iff_elimination]; exact is_closed_homogeneous_elimination_locus _ _
  obtain ⟨y, hy, hX⟩ := exists_vector_limit_of_initial_value hf (exponent_ne_zero_1 1)
  obtain ⟨y', hy', hX'⟩ := exists_covector_limit_of_initial_value hh (coordinate_functional_condition 1)
  have k₃ := closed.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1)
  have k₄ := closed.mem_of_tendsto hy' (.of_forall fun n => (h n).2.2.2)
  rw [← hX X rfl] at k₃; rw [← hX' X rfl] at k₄
  exact ⟨closed.mem_of_tendsto hf (.of_forall fun n => (h n).1),
    closed.mem_of_tendsto hh (.of_forall fun n => (h n).2.1), k₃, k₄⟩
end TwoPointTestFunction
section Cont
variable {E : Type*} [MetricSpace E] [MetricCone E] {x y : ℕ → E} {x' y' : E}
theorem tendsto_bilinear_form_1 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => matrix_family_bilinear_form (x n) (y n)) atTop (𝓝 (matrix_family_bilinear_form x' y')) := by
  have hc : Continuous fun q : E × E => matrix_family_bilinear_form q.1 q.2 := by unfold matrix_family_bilinear_form isi_100; fun_prop
  exact ((hc.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)

theorem bilinear_orthogonality_of_tendsto (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y'))
    (h : ∀ n, matrix_family_bilinear_form (x n) (y n) = 0) : matrix_family_bilinear_form x' y' = 0 :=
  tendsto_nhds_unique (tendsto_bilinear_form_1 hx hy) (by simp only [h]; exact tendsto_const_nhds)

theorem tendsto_cone_add [Had_100 E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) :=
  ((continuous_pair_add.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)
end Cont

end Ari_102.PrimeLocalAnalysis.PrimeContinuity_1
