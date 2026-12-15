module
public import P.DataReindexShift_M26028
import P.ExistsFieldExtensionOfIntegral_M21307
import P.PowUnit_M60539
import P.AnnihilatorComparisonBound_M83693

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M N : Fin_101.{0} K}

structure FiniteRankMeasureHom (M N : Fin_101.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  app_sup : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  map_polynomial_action : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  exists_eval_growth_lipschitz : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → Fin_101.eta_100 (app ι A) - Fin_101.eta_100 (app ι B) ≤ Fin_101.eta_100 A - Fin_101.eta_100 B
  app_bot : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem FiniteRankMeasureHom.map_comap_le_comap_map (π : FiniteRankMeasureHom M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.exi_108 t) ≤ (π.app κ B).exi_108 t :=
  int_102.Sub.map_le_iff_le_comap_2.1 ((π.map_polynomial_action t _).symm.trans_le ((π.app κ).mono (int_102.Sub.map_comap_le_1 t B)))
private theorem FiniteRankMeasureHom.app_finite_sup (π : FiniteRankMeasureHom M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, Finset.sup_empty, π.app_bot]) ?_
  intro j s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, π.app_sup, ih]
private theorem FiniteRankMeasureHom.map_coordinate_sum_le (π : FiniteRankMeasureHom M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (deriv_eq_sum_of_weighted_sum A) ≤ deriv_eq_sum_of_weighted_sum A' := by
  unfold deriv_eq_sum_of_weighted_sum
  exact le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans
    ((π.map_comap_le_comap_map _ _).trans (int_102.Sub.monotone_setoid_comap _ (h j)))
private theorem FiniteRankMeasureHom.map_weighted_filtration_le (π : FiniteRankMeasureHom M N) {k : ℕ} {D : Data_1 M k} {D' : Data_1 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.map_product_le_add_degree_1 e e') ≤ D'.map_product_le_add_degree_1 e e' := by
  have hl : D'.composite_factor_eq_mul = D.composite_factor_eq_mul := by simp only [Data_1.composite_factor_eq_mul, hg, hR]
  have h_loc_4634 : D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons := by simp only [Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  unfold Data_1.map_product_le_add_degree_1
  rw [hl, h_loc_4634]
  refine (π.map_comap_le_comap_map _ _).trans (int_102.Sub.monotone_setoid_comap _ ?_)
  unfold Data_1.map_product_le_add_degree
  rw [π.app_finite_sup]
  refine iSup_mono fun i => ?_
  rw [π.map_polynomial_action]
  refine int_102.Sub.map_monomial_1 _ ?_
  unfold Data_1.map_111
  refine le_iInf fun v => ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.map_polynomial_action, hg, hR]
  exact int_102.Sub.map_monomial_1 _ (π.map_coordinate_sum_le fun j => hz v _)
private theorem exists_common_small_range_bound [Infinite K] {k : ℕ} (D : Data_1 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data_1 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.exi_107.exi_113 p = D.exi_107.exi_113 p := by
  have hi : ∀ v, is_bounded_integral_filtration (D.z v) (R v) := fun v => ⟨(D.int v).1,
    top_unique ((D.int v).2.1.ge.trans ((D.z v).anti (by simp [hR v]))),
    eq_bot_iff.2 (((D.z v).anti (by simp [hR v])).trans (D.int v).2.2.le)⟩
  refine ⟨⟨D.g, D.det, D.exists_uniform_weight_relation, D.z, R, hi⟩, rfl, rfl, rfl, fun p => ?_⟩
  have e := data_reindex_shift D ⟨D.g, D.det, D.exists_uniform_weight_relation, D.z, R, hi⟩ (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => Mri_100.ext (funext fun a => by simp))
    (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  rw [one_smul] at e
  rw [e]
  exact Mri_100.ext (funext fun a => by simp)
theorem FiniteRankMeasureHom.projection_app_unit [Infinite K] (π : FiniteRankMeasureHom M N) {k : ℕ} (D : Data_1 M k) (D' : Data_1 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.exi_107.exi_113 p).step a) ≤ (D'.exi_107.exi_113 p).step a := by
  obtain ⟨D₁, g₁, z₁, R₁, f₁⟩ := exists_common_small_range_bound D (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_left _ _
  obtain ⟨D₂, g₂, z₂, R₂, f₂⟩ := exists_common_small_range_bound D' (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_right _ _
  have hi : D₂.exists_common_coordinate_indexing a = D₁.exists_common_coordinate_indexing a := by simp only [Data_1.exists_common_coordinate_indexing, Data_1.arithmetic_compatibility_of_three_comparisons, R₁, R₂]
  rw [← f₁, ← f₂, Data_1.binary_monomial_pushforward, Data_1.binary_monomial_pushforward, Data_1.fiber_eq_map_binary_monomial_1 _ _ hp, Data_1.fiber_eq_map_binary_monomial_1 _ _ hp, hi,
    π.map_polynomial_action]
  exact int_102.Sub.map_monomial_1 _ (π.map_weighted_filtration_le (by rw [g₁, g₂, hg]) (R₂.trans R₁.symm)
    (by simp only [z₁, z₂]; exact hz) _ _)

private theorem constant_family_eq_pow (ι : Type) [Fintype ι] (A : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : ι => A) = A.pow ι :=
  int_102.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans int_102.Sub.aeval_mem_submodule_pow.symm

abbrev sq_le_sum_norm_pow_sq (A B : M.Sub Unit) (h : B ≤ A) : Fin_101.{0} K := M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B h (Fin_101.rel_ne_top_of_generic_fiberwise _ _)
private theorem mem_inf_sup_constant_subspaces {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ int_102.lift_quotient_submodule A B (Fin_101.interval_subspace_map h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ deriv_eq_sum_of_weighted_sum fun _ => A) ⊔ deriv_eq_sum_of_weighted_sum fun _ => B).1 := by
  rw [constant_family_eq_pow, constant_family_eq_pow]
  exact (congrArg (x ∈ ·.1) (FiniteMatrices_1.product_index_induced_up h S)).to_iff.trans FiniteMatrices_1.map_mem_up_iff
theorem exists_subquotient_order_hom (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (sq_le_sum_norm_pow_sq A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ int_102.lift_quotient_submodule A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ deriv_eq_sum_of_weighted_sum fun _ => A) ⊔ deriv_eq_sum_of_weighted_sum fun _ => B).1 :=
  ⟨fun ι _ => Fin_101.interval_subspace_map h ι, fun _ _ S x => mem_inf_sup_constant_subspaces h S x⟩
def exists_residue_specialization (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (sq_le_sum_norm_pow_sq A B h).Sub ι :=
  (exists_subquotient_order_hom A B h).choose ι
theorem frame_reciprocal_identity (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : exists_residue_specialization A B h ι = Fin_101.interval_subspace_map h ι :=
  OrderHom.ext _ _ <| funext fun S => CompleteStrictRank.linear_disjointness_of_preserves_independence <| int_102.Sub.ext fun x =>
    ((exists_subquotient_order_hom A B h).choose_spec ι S x).trans (mem_inf_sup_constant_subspaces h S x).symm
theorem exists_restricted_matrix_bounds (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : Fin_101.eta_100 (exists_residue_specialization A B h ι S) =
    Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => A) - Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => B) := by
  rw [frame_reciprocal_identity]
  exact (Fin_101.measure_inf_pow_difference h S).trans (by rw [constant_family_eq_pow, constant_family_eq_pow])
theorem residue_specialization_surjective_1 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (exists_residue_specialization A B h ι) :=
  frame_reciprocal_identity A B h ι ▸ Fin_101.interval_subspace_surjective h
theorem complete_specialized_filtration (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : IsCompleteFiltration fun a => exists_residue_specialization A B h Unit (x.step a) := by
  rw [frame_reciprocal_identity]
  exact (Fin_101.interval_rank_projection h x).step_is_complete_filtration
def constant_coeff_mem_range_of_expansion (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (sq_le_sum_norm_pow_sq A B h).F := (complete_specialized_filtration A B h x).adjoint_sub_eq_smul_imaginary_unit
theorem expansion_map_eq_inclusion (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : constant_coeff_mem_range_of_expansion A B h x = Fin_101.interval_rank_projection h x :=
  Mri_100.ext (funext fun a => by rw [constant_coeff_mem_range_of_expansion, IsCompleteFiltration.step_eq_1, frame_reciprocal_identity]; rfl)
theorem pairing_difference_formula (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (constant_coeff_mem_range_of_expansion A B h x).mul_volume_ball_le_lintegral_of_circle_average = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) x - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [expansion_map_eq_inclusion]
  exact (congrArg Mri_100.mul_volume_ball_le_lintegral_of_circle_average (FiniteMatrices_1.induced_map_eq_ultraproduct_map x)).trans
    ((Mri_100.map_filtration_value _ _ _ _).trans (Mri_100.specialization_value_eq_pairing_sub B A x))
private theorem dist_specialized_filtrations (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (constant_coeff_mem_range_of_expansion A B h.out x) (constant_coeff_mem_range_of_expansion A B h.out y) = dist (Mri_100.exists_residue_specialization B A x) (Mri_100.exists_residue_specialization B A y) := by
  rw [expansion_map_eq_inclusion, expansion_map_eq_inclusion]
  exact (congrArg₂ dist (FiniteMatrices_1.induced_map_eq_ultraproduct_map x) (FiniteMatrices_1.induced_map_eq_ultraproduct_map y)).trans
    (Mri_100.dist_ultraproduct_transfer _ _ _ (FiniteMatrices_1.interval_subobject_order_iso h.out).map_inf _ _)
theorem dist_projection_le (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (constant_coeff_mem_range_of_expansion A B h x) (constant_coeff_mem_range_of_expansion A B h y) ≤ dist x y := by
  rw [expansion_map_eq_inclusion, expansion_map_eq_inclusion]
  exact ((Fin_101.interval_map_lipschitz h).dist_le_mul x y).trans_eq (by simp)
theorem exists_quotient_projection (B : M.Sub Unit) :
    ∃ π : FiniteRankMeasureHom M (sq_le_sum_norm_pow_sq ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = exists_residue_specialization ⊤ B le_top ι := by
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ int_102.Sub.pow ι ⊤ := fun S => by
    rw [int_102.Sub.mul_pow_factorization]
    exact le_top
  refine ⟨⟨fun ι _ => exists_residue_specialization ⊤ B le_top ι, fun S T => ?_, fun t S => ?_, fun {ι} _ _ _ hST => ?_, fun ι _ => ?_⟩,
    fun _ _ => rfl⟩
  · simp only [frame_reciprocal_identity]
    exact Fin_101.interval_subspace_map_sup _ (top T)
  · simp only [frame_reciprocal_identity]
    exact Fin_101.interval_map_commutes _ t (top S)
  · simp only [exists_restricted_matrix_bounds, constant_family_eq_pow, int_102.Sub.mul_pow_factorization, inf_top_eq]
    linarith [Fin_101.ratio_multiplier_mono (inf_le_inf_right (int_102.Sub.pow ι B) hST)]
  · simp only [frame_reciprocal_identity]
    exact Fin_101.interval_map_bot _ ι
theorem lift_specialization_eq_inf (A : M.Sub Unit) : ∃ π : FiniteRankMeasureHom (sq_le_sum_norm_pow_sq A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (exists_residue_specialization A ⊥ bot_le ι S) = S ⊓ deriv_eq_sum_of_weighted_sum fun _ => A := by
  have ratio_multiplier_sub_bound : ∀ {ι : Type} [Fintype ι] (T : (sq_le_sum_norm_pow_sq A ⊥ bot_le).Sub ι),
      Fin_101.eta_100 (FiniteMatrices_1.exists_field_extension_of_integral (h := bot_le) T) = Fin_101.eta_100 T := fun T => by
    conv_rhs => rw [← FiniteMatrices_1.interval_subspace_map_lift T]
    refine Eq.symm ((Fin_101.measure_inf_pow_difference _ _).trans ?_)
    rw [int_102.Sub.bot_pow_1, inf_bot_eq, Fin_101.bottom_weight_eq_zero, sub_zero, inf_eq_left.2 (FiniteMatrices_1.extension_le_pow T)]
  refine ⟨⟨fun ι _ => ⟨FiniteMatrices_1.exists_field_extension_of_integral (h := bot_le), fun _ _ => FiniteMatrices_1.valuation_algebra_map_le_one_of_mem.2⟩,
    fun S T => FiniteMatrices_1.transfer_sup_1 S T, fun t S => ?_, fun _ => ?_, fun ι _ => ?_⟩, fun ι _ S => ?_⟩
  · exact (FiniteMatrices_1.map_submodule_eq_sup_of_surjective t S).trans (by rw [int_102.Sub.bot_pow_1, sup_bot_eq]; rfl)
  · exact (congrArg₂ (· - ·) (ratio_multiplier_sub_bound _) (ratio_multiplier_sub_bound _)).le
  · have e := FiniteMatrices_1.lift_quotient_eq_inf_sup (h := (bot_le : (⊥ : M.Sub Unit) ≤ A)) (⊥ : M.Sub ι)
    rwa [Fin_101.interval_map_bot, bot_inf_eq, int_102.Sub.bot_pow_1, sup_bot_eq] at e
  · rw [frame_reciprocal_identity]
    exact (FiniteMatrices_1.lift_quotient_eq_inf_sup _).trans (by rw [int_102.Sub.bot_pow_1, sup_bot_eq, constant_family_eq_pow])
theorem pairing_le_projected_pairing_add_error (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, Fin_101.eta_100 O ≤ δ →
    dist x y ≤ dist (constant_coeff_mem_range_of_expansion ⊤ O le_top x) (constant_coeff_mem_range_of_expansion ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := FilteredRingEstimates.dist_approx_of_small_valuation x y hε
  refine ⟨δ, hδ, fun O hO => ?_⟩
  have : Fact (O ≤ ⊤) := ⟨le_top⟩
  rw [dist_specialized_filtrations]
  exact h O ((Fin_101.val_eq_ratio_multiplier O).trans_le hO)
theorem expansion_map_smul (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : constant_coeff_mem_range_of_expansion A B h (c • x) = c • constant_coeff_mem_range_of_expansion A B h x :=
  Mri_100.ext <| funext fun a => by
    simp only [constant_coeff_mem_range_of_expansion, IsCompleteFiltration.step_eq_1, Mri_100.smul_eq_left_mul_matrix, Mri_100.unitriangular_reduction_step]
    split_ifs
    · simp only [Mri_100.const_step]
      split_ifs <;> simp only [frame_reciprocal_identity] <;>
        first | exact Fin_101.interval_subspace_map_top h Unit | exact Fin_101.interval_map_bot h Unit
    · rfl
theorem projection_add_dist_le (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, Fin_101.eta_100 O ≤ δ →
    dist (constant_coeff_mem_range_of_expansion ⊤ O le_top (x ⊞₂ y)) (constant_coeff_mem_range_of_expansion ⊤ O le_top x ⊞₂ constant_coeff_mem_range_of_expansion ⊤ O le_top y) ≤ ε := by
  have hd : 0 < 2 * dist x y + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := pairing_le_projected_pairing_add_error x y (div_pos (pow_pos hε 2) hd)
  refine ⟨δ, hδ, fun O hO => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  have hb := FilteredRingEstimates.cone_midpoint_dist_bound (dist_projection_le ⊤ O le_top) (expansion_map_smul ⊤ O le_top) x y
  have h1 := h O hO
  have h2 := dist_projection_le ⊤ O le_top x y
  have h4 := div_mul_cancel₀ (ε ^ 2) hd.ne'
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h1 : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (constant_coeff_mem_range_of_expansion ⊤ O le_top x) (constant_coeff_mem_range_of_expansion ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def ultrafilter_family_condition {I : Type} (𝒰 : Ultrafilter I) {M : I → Fin_101.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε
def represents_ultralimit {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{0} K} {N : Fin_101.{0} K} (U : Fin_101.UltraproductQuotient 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (int_102.wei_100 fun i => (M i).toint_102).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end weighted_atlas_transform
end Ari_102
