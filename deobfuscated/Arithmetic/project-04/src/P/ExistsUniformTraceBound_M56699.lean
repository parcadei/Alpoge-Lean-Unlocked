module

public import P.ExistsResidueSpecialization_M66984
public import P.MemAugmentedSequenceSubspace_M90736
public import P.ExistsConstantStepBounds_M81629

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.weighted_atlas_transform
open MetricCone
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{0} K} {M' : Fin_101.{0} K}
  {U : Fin_101.UltraproductQuotient 𝒰 M M'} {C : ℝ}

theorem ultralimit_step_eq_infi {x : ∀ i, (M i).F} {y : M'.F} :
    represents_ultralimit U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.exists_multiple_of_eigenvalue_mem fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => int_102.coordinatewise_product_submodule fun i => (x i).step b) fun _ _ => int_102.product_submodule_mem_iff, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => int_102.coordinatewise_product_submodule (M := fun i => (M i).toint_102) fun i => (x i).step b :=
    funext fun b => int_102.Sub.ext fun w => (hA b w).trans int_102.product_submodule_mem_iff.symm
  exact h a

theorem represents_ultralimit.plane_interpolation_bound {x : ∀ i, (M i).F} {y y' : M'.F} (h : represents_ultralimit U x y) (h' : represents_ultralimit U x y') : y = y' :=
  Mri_100.ext (funext fun a => (ultralimit_step_eq_infi.1 h a).trans (ultralimit_step_eq_infi.1 h' a).symm)

theorem ultrafilter_condition_of_bounded_filtration {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).BoundedFiltration R) : ultrafilter_family_condition 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).truncate_normalized_eq, dist_self]; exact hε.le⟩

theorem eventually_dist_le_of_finite {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, ultrafilter_family_condition 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).prime_weight_bound_of_uniform_estimate A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [Mri_100.dist_projection_le_twice_of_le (x j i) (Finset.le_sup (f := A) hj)]

theorem ultrafilter_family_condition.exi_114 {x y : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε ∧ dist (y i) ((y i).prime_weight_bound_of_uniform_estimate A) ≤ ε := by
  obtain ⟨A, hA⟩ := eventually_dist_le_of_finite Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem ultrafilter_family_condition.exists_uniform_weight_power_bound (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), isi_100 (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).prime_weight_bound_of_uniform_estimate A) _).trans (add_le_add hi ?_)⟩
  exact ((Mri_100.bounded_filtration_truncate (x i) A).norm_bound_of_bounded_steps A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem ultrafilter_family_condition.exists_ultralimit_representative (U : Fin_101.UltraproductQuotient 𝒰 M M') (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) :
    ∃ y, represents_ultralimit U x y := by
  obtain ⟨lim, h⟩ := (U.ultraproduct_subobject_quotient hC).exists_computable_monotone_filtration_bound C hC
  exact ⟨lim x, ultralimit_step_eq_infi.2 (h x x (hx.exi_114 hx)).2.2⟩

theorem represents_ultralimit.tendsto_bilinear_form_1 (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x x' : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) (hx' : ultrafilter_family_condition 𝒰 x')
    {y y' : M'.F} (h : represents_ultralimit U x y) (h' : represents_ultralimit U x' y') :
    Tendsto (fun i => matrix_family_bilinear_form (x i) (x' i)) 𝒰 (𝓝 (matrix_family_bilinear_form y y')) := by
  obtain ⟨lim, hlim⟩ := (U.ultraproduct_subobject_quotient hC).exists_computable_monotone_filtration_bound C hC
  rw [h.plane_interpolation_bound (ultralimit_step_eq_infi.2 (hlim x x (hx.exi_114 hx)).2.2), h'.plane_interpolation_bound (ultralimit_step_eq_infi.2 (hlim x' x' (hx'.exi_114 hx')).2.2),
    (hlim x x' (hx.exi_114 hx')).1]
  obtain ⟨B, hB⟩ := hx.exists_uniform_weight_power_bound hC
  obtain ⟨B', hB'⟩ := hx'.exists_uniform_weight_power_bound hC
  refine tendsto_ultrafilter_of_bounded_1 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (abs_bilinear_form_le_1 _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (matrix_norm_nonneg _) ((matrix_norm_nonneg _).trans hi.1)

theorem represents_ultralimit.dist_le_of_approx_minimizers (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x x' : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) (hx' : ultrafilter_family_condition 𝒰 x')
    {y y' : M'.F} (h : represents_ultralimit U x y) (h' : represents_ultralimit U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.tendsto_bilinear_form_1 hC hx hx h).add (h'.tendsto_bilinear_form_1 hC hx' hx' h')).sub
    ((h.tendsto_bilinear_form_1 hC hx hx' h').const_mul 2)).sqrt
  simp only [pairing_self_eq_norm_sq, ← dist_sq_eq_symm_integral, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem represents_ultralimit.smul {x : ∀ i, (M i).F} {y : M'.F} (h : represents_ultralimit U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    represents_ultralimit U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine ultralimit_step_eq_infi.2 fun a => ?_
  simp only [Mri_100.smul_step_bounds hc]
  rw [ultralimit_step_eq_infi.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem ultralimit_of_step_equalities {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.exists_multiple_of_eigenvalue_mem fun i => (x i).step a) = y.step a) :
    represents_ultralimit U x y := ultralimit_step_eq_infi.2 fun a => by simpa only [h] using y.left a

theorem represents_ultralimit.projection_step_eq {x : ∀ i, (M i).F} {y : M'.F} (h : represents_ultralimit U x y) {R : ℕ} (hx : ∀ i, is_bounded_integral_filtration (x i) R) (a : ℝ) :
    (U.exists_multiple_of_eigenvalue_mem fun i => (x i).step a) = y.step a := by
  rw [ultralimit_step_eq_infi.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.witt_list_bound_mono fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.witt_list_bound_mono fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem represents_ultralimit.integral_filtration_double_weight {x : ∀ i, (M i).F} {y : M'.F} (h : represents_ultralimit U x y) {R : ℕ} (hx : ∀ i, is_bounded_integral_filtration (x i) R) :
    is_bounded_integral_filtration y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.projection_step_eq hx, ← h.projection_step_eq hx]
    exact congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (hx i).1 a)
  · rw [← h.projection_step_eq hx, ← U.class_top]
    exact congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (hx i).2.1)
  · rw [← h.projection_step_eq hx, ← U.closure_bot]
    exact congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (hx i).2.2)

section CMFieldProperties_1
variable {k : ℕ} {D : ∀ i, Data_1 (M i) k} {D' : Data_1 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.exists_multiple_of_eigenvalue_mem fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem ultralimit_commutes_with_sum {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.exists_multiple_of_eigenvalue_mem fun i => deriv_eq_sum_of_weighted_sum fun j => A j i) = deriv_eq_sum_of_weighted_sum fun j => U.exists_multiple_of_eigenvalue_mem (A j) := by
  simp only [deriv_eq_sum_of_weighted_sum, U.ultralimit_iinf]
  exact iInf_congr fun j => U.matrix_map_commutes_with_family _ (A j)

include hg hR hz
theorem ultralimit_degree_filtration (e : ℕ) : (U.exists_multiple_of_eigenvalue_mem fun i => (D i).map_111 e) = D'.map_111 e := by
  simp only [Data_1.map_111, hg, hR, U.ultralimit_iinf, U.submodule_family_map, ultralimit_commutes_with_sum, hz]
theorem ultralimit_product_map (e e' : ℕ) : (U.exists_multiple_of_eigenvalue_mem fun i => (D i).map_product_le_add_degree e e') = D'.map_product_le_add_degree e e' := by
  simp only [Data_1.map_product_le_add_degree, U.ultralimit_finite_sup, U.submodule_family_map, ultralimit_degree_filtration hg hR hz]
theorem ultralimit_shifted_product_map (e e' : ℕ) : (U.exists_multiple_of_eigenvalue_mem fun i => (D i).map_product_le_add_degree_1 e e') = D'.map_product_le_add_degree_1 e e' := by
  have key : ∀ i, (D i).map_product_le_add_degree_1 e e' = ((D i).map_product_le_add_degree (min e (2 * D'.arithmetic_compatibility_of_three_comparisons + 1)) (e' + 2 * D'.arithmetic_compatibility_of_three_comparisons)).exi_108
      (rectangular_polynomial_matrix D'.composite_factor_eq_mul e' (e' + 2 * D'.arithmetic_compatibility_of_three_comparisons)) := fun i => by
    have h₁ : (D i).arithmetic_compatibility_of_three_comparisons = D'.arithmetic_compatibility_of_three_comparisons := by rw [Data_1.arithmetic_compatibility_of_three_comparisons, hR, Data_1.arithmetic_compatibility_of_three_comparisons]
    have h₂ : (D i).composite_factor_eq_mul = D'.composite_factor_eq_mul := by rw [Data_1.composite_factor_eq_mul, hg, hR, Data_1.composite_factor_eq_mul]
    rw [Data_1.map_product_le_add_degree_1, h₂, h₁]
  simp only [key, U.matrix_map_commutes_with_family, ultralimit_product_map hg hR hz]
  rfl
theorem ultralimit_fiber_step [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.exists_multiple_of_eigenvalue_mem fun i => ((D i).exi_107.exi_113 p).step a) = (D'.exi_107.exi_113 p).step a := by
  have idx : ∀ i, (D i).exists_common_coordinate_indexing a = D'.exists_common_coordinate_indexing a := fun i => by rw [Data_1.exists_common_coordinate_indexing, Data_1.arithmetic_compatibility_of_three_comparisons, hR, Data_1.exists_common_coordinate_indexing, Data_1.arithmetic_compatibility_of_three_comparisons]
  simp only [Data_1.binary_monomial_pushforward, idx, Data_1.fiber_eq_map_binary_monomial_1 _ _ hp, U.submodule_family_map, ultralimit_shifted_product_map hg hR hz]
end CMFieldProperties_1

end Ari_102.weighted_atlas_transform
