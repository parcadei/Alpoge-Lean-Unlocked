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
  refine ⟨fun h a => h (fun b => int_102.product_subobject_1 fun i => (x i).step b) (fun _ _ => int_102.mem_pi_submodule_iff) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (int_102.Sub.ext fun w => int_102.mem_pi_submodule_iff.trans (hA b w).symm)
theorem represents_ultralimit.plane_interpolation_bound {x : ∀ i, (M i).F} {y y' : M'.F} (h : represents_ultralimit U x y) (h' : represents_ultralimit U x y') : y = y' :=
  Mri_100.ext (funext fun a => (ultralimit_step_eq_infi.1 h a).trans (ultralimit_step_eq_infi.1 h' a).symm)
theorem ultrafilter_condition_of_bounded_filtration {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).BoundedFiltration R) : ultrafilter_family_condition 𝒰 x :=
  Mri_100.ultrafilter_family_condition.complete_filtration_of_local_constancy R (.of_forall fun i => (h i).truncate_normalized_eq)
theorem eventually_dist_le_of_finite {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, ultrafilter_family_condition 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).prime_weight_bound_of_uniform_estimate A) ≤ ε := by
  choose! A hA using fun j (hj : j ∈ s) => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  exact (Mri_100.dist_projection_le_twice_of_le _ (Finset.le_sup hj)).trans (by linarith)
theorem ultrafilter_family_condition.exi_114 {x y : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε ∧ dist (y i) ((y i).prime_weight_bound_of_uniform_estimate A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i hi => ⟨?_, ?_⟩⟩
  · exact (Mri_100.dist_projection_le_twice_of_le _ (le_max_left A B)).trans (by linarith [hi.1])
  · exact (Mri_100.dist_projection_le_twice_of_le _ (le_max_right A B)).trans (by linarith [hi.2])
theorem ultrafilter_family_condition.exists_uniform_weight_power_bound (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), isi_100 (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √(max C 0), hA.mono fun i hi => ?_⟩
  have hm : Ari_102.paired_integrals_eq_diagonal ((M i).Sub Unit) ≤ max C 0 := by
    rw [Fin_101.paired_diagonal_sub_eq, Fintype.card_unit, Nat.cast_one, one_mul]
    exact (hC i).trans (le_max_left _ _)
  have h₁ := ((Mri_100.bounded_filtration_truncate (x i) A).norm_bound_of_bounded_steps A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) A.2)
  have h₂ : dist (x i) 0 ≤ dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) + dist ((x i).prime_weight_bound_of_uniform_estimate A) 0 := dist_triangle _ _ _
  exact h₂.trans (by unfold isi_100 at h₁; linarith)
private theorem limit_eq_of_eventually_eq (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) {y : M'.F}
    (h : represents_ultralimit U x y) : y = (U.ultraproduct_subobject_quotient hC).uniform_bound_of_projective_generators x :=
  Mri_100.ext (funext fun a => (ultralimit_step_eq_infi.1 h a).trans ((U.ultraproduct_subobject_quotient hC).ultrafilter_step hx a).symm)
theorem ultrafilter_family_condition.exists_ultralimit_representative (U : Fin_101.UltraproductQuotient 𝒰 M M') (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) :
    ∃ y, represents_ultralimit U x y :=
  ⟨(U.ultraproduct_subobject_quotient hC).uniform_bound_of_projective_generators x, ultralimit_step_eq_infi.2 fun a => (U.ultraproduct_subobject_quotient hC).ultrafilter_step hx a⟩
theorem represents_ultralimit.tendsto_bilinear_form_1 (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x x' : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) (hx' : ultrafilter_family_condition 𝒰 x')
    {y y' : M'.F} (h : represents_ultralimit U x y) (h' : represents_ultralimit U x' y') :
    Tendsto (fun i => matrix_family_bilinear_form (x i) (x' i)) 𝒰 (𝓝 (matrix_family_bilinear_form y y')) := by
  rw [limit_eq_of_eventually_eq hC hx h, limit_eq_of_eventually_eq hC hx' h']
  exact (U.ultraproduct_subobject_quotient hC).tendsto_bilinear_form_1 hx hx'
theorem represents_ultralimit.dist_le_of_approx_minimizers (hC : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) {x x' : ∀ i, (M i).F} (hx : ultrafilter_family_condition 𝒰 x) (hx' : ultrafilter_family_condition 𝒰 x')
    {y y' : M'.F} (h : represents_ultralimit U x y) (h' : represents_ultralimit U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  rw [limit_eq_of_eventually_eq hC hx h, limit_eq_of_eventually_eq hC hx' h']
  exact le_of_tendsto ((U.ultraproduct_subobject_quotient hC).tendsto_dist_lift hx hx') hε
theorem represents_ultralimit.smul {x : ∀ i, (M i).F} {y : M'.F} (h : represents_ultralimit U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    represents_ultralimit U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  refine ultralimit_step_eq_infi.2 fun a => ?_
  rw [Mri_100.smul_step_bounds hc, ultralimit_step_eq_infi.1 h]
  simp only [Mri_100.smul_step_bounds hc]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · exact biInf_le (fun b => U.exists_multiple_of_eigenvalue_mem fun i => (x i).step b) (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le (fun b => U.exists_multiple_of_eigenvalue_mem fun i => (x i).step (b / c))
      (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
    simp only [mul_div_cancel_right₀ _ hc'.ne']
theorem ultralimit_of_step_equalities {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.exists_multiple_of_eigenvalue_mem fun i => (x i).step a) = y.step a) :
    represents_ultralimit U x y :=
  ultralimit_step_eq_infi.2 fun a => by simp only [h]; exact y.left a
theorem represents_ultralimit.projection_step_eq {x : ∀ i, (M i).F} {y : M'.F} (h : represents_ultralimit U x y) {R : ℕ} (hx : ∀ i, is_bounded_integral_filtration (x i) R) (a : ℝ) :
    (U.exists_multiple_of_eigenvalue_mem fun i => (x i).step a) = y.step a := by
  rw [ultralimit_step_eq_infi.1 h a]
  refine le_antisymm (le_iInf₂ fun b hb => U.witt_list_bound_mono fun i => (x i).anti hb.le) ?_
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.le_ceil a
  have hb : ((⌈a⌉ : ℝ) - 1 + a) / 2 < a := by linarith
  have hc : ⌈((⌈a⌉ : ℝ) - 1 + a) / 2⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine (biInf_le (fun b => U.exists_multiple_of_eigenvalue_mem fun i => (x i).step b)
    (Set.mem_Iio.2 hb)).trans_eq (congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => ?_))
  rw [(hx i).1, hc, ← (hx i).1]
theorem represents_ultralimit.integral_filtration_double_weight {x : ∀ i, (M i).F} {y : M'.F} (h : represents_ultralimit U x y) {R : ℕ} (hx : ∀ i, is_bounded_integral_filtration (x i) R) :
    is_bounded_integral_filtration y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [← h.projection_step_eq hx]
  · exact congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (hx i).1 a)
  · exact (congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (hx i).2.1)).trans U.class_top
  · exact (congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (hx i).2.2)).trans U.closure_bot
private theorem binary_monomial_pushforward [Infinite K] {N : Fin_101.{0} K} {k : ℕ} (E : Data_1 N k) {p : K × K} (hp : p ≠ 0)
    (a : ℝ) : (E.exi_107.exi_113 p).step a = (E.map_product_le_add_degree_1 (E.exists_common_coordinate_indexing a) (E.exists_common_coordinate_indexing a)).map (binary_monomial_row p _) := by
  rw [FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
  exact E.fiber_eq_map_binary_monomial_1 _ hp
section CMFieldProperties_1
variable {k : ℕ} {D : ∀ i, Data_1 (M i) k} {D' : Data_1 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.exists_multiple_of_eigenvalue_mem fun i => ((D i).z v).step a) = (D'.z v).step a)
theorem ultralimit_commutes_with_sum {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.exists_multiple_of_eigenvalue_mem fun i => deriv_eq_sum_of_weighted_sum fun j => A j i) = deriv_eq_sum_of_weighted_sum fun j => U.exists_multiple_of_eigenvalue_mem (A j) := by
  simp only [deriv_eq_sum_of_weighted_sum]
  rw [U.ultralimit_iinf]
  exact iInf_congr fun j => U.matrix_map_commutes_with_family _ _
include hg hR hz
theorem ultralimit_degree_filtration (e : ℕ) : (U.exists_multiple_of_eigenvalue_mem fun i => (D i).map_111 e) = D'.map_111 e := by
  simp only [Data_1.map_111, hg, hR]
  rw [U.ultralimit_iinf]
  refine iInf_congr fun v => ?_
  rw [U.submodule_family_map, ultralimit_commutes_with_sum]
  exact congrArg _ (congrArg deriv_eq_sum_of_weighted_sum (funext fun j => hz v _))
theorem ultralimit_product_map (e e' : ℕ) : (U.exists_multiple_of_eigenvalue_mem fun i => (D i).map_product_le_add_degree e e') = D'.map_product_le_add_degree e e' := by
  simp only [Data_1.map_product_le_add_degree]
  rw [U.ultralimit_finite_sup]
  exact iSup_congr fun j => by rw [U.submodule_family_map, ultralimit_degree_filtration hg hR hz]
theorem ultralimit_shifted_product_map (e e' : ℕ) : (U.exists_multiple_of_eigenvalue_mem fun i => (D i).map_product_le_add_degree_1 e e') = D'.map_product_le_add_degree_1 e e' := by
  have h_loc_4634 : ∀ i, (D i).arithmetic_compatibility_of_three_comparisons = D'.arithmetic_compatibility_of_three_comparisons := fun i => by simp only [Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have hl : ∀ i, (D i).composite_factor_eq_mul = D'.composite_factor_eq_mul := fun i => by simp only [Data_1.composite_factor_eq_mul, hg, hR]
  have h : ∀ i, (D i).map_product_le_add_degree_1 e e' = ((D i).map_product_le_add_degree (min e (2 * D'.arithmetic_compatibility_of_three_comparisons + 1)) (e' + 2 * D'.arithmetic_compatibility_of_three_comparisons)).exi_108
      (rectangular_polynomial_matrix D'.composite_factor_eq_mul e' (e' + 2 * D'.arithmetic_compatibility_of_three_comparisons)) := fun i => by simp only [Data_1.map_product_le_add_degree_1]; rw [hl i, h_loc_4634 i]
  rw [funext h, U.matrix_map_commutes_with_family, ultralimit_product_map hg hR hz]; rfl
theorem ultralimit_fiber_step [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.exists_multiple_of_eigenvalue_mem fun i => ((D i).exi_107.exi_113 p).step a) = (D'.exi_107.exi_113 p).step a := by
  have hidx : ∀ i, (D i).exists_common_coordinate_indexing a = D'.exists_common_coordinate_indexing a := fun i => by simp only [Data_1.exists_common_coordinate_indexing, Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have h : ∀ i, ((D i).exi_107.exi_113 p).step a = ((D i).map_product_le_add_degree_1 (D'.exists_common_coordinate_indexing a) (D'.exists_common_coordinate_indexing a)).map (binary_monomial_row p _) :=
    fun i => by rw [binary_monomial_pushforward _ hp, hidx]
  rw [funext h, U.submodule_family_map, ultralimit_shifted_product_map hg hR hz, binary_monomial_pushforward _ hp]
end CMFieldProperties_1
end Ari_102.weighted_atlas_transform
