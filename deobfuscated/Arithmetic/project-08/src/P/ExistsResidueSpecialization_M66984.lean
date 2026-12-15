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
  int_102.Sub.map_le_iff_le_comap_2.1 ((π.map_polynomial_action t _).ge.trans ((π.app κ).mono (int_102.Sub.map_comap_le_1 t B)))
private theorem FiniteRankMeasureHom.app_finite_sup (π : FiniteRankMeasureHom M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.app_sup (π.app_bot ι)
private theorem FiniteRankMeasureHom.map_coordinate_sum_le (π : FiniteRankMeasureHom M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (deriv_eq_sum_of_weighted_sum A) ≤ deriv_eq_sum_of_weighted_sum A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.map_comap_le_comap_map _ _).trans (int_102.Sub.monotone_setoid_comap _ (h j)))
private theorem FiniteRankMeasureHom.map_weighted_filtration_le (π : FiniteRankMeasureHom M N) {k : ℕ} {D : Data_1 M k} {D' : Data_1 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.map_product_le_add_degree_1 e e') ≤ D'.map_product_le_add_degree_1 e e' := by
  have recursive_weight_bound : ∀ e, π.app _ (D.map_111 e) ≤ D'.map_111 e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.map_polynomial_action _ _).trans_le ?_)
    rw [hg, hR]
    exact int_102.Sub.map_monomial_1 _ (π.map_coordinate_sum_le fun j => hz v _)
  have h_loc_2634 : ∀ e e', π.app _ (D.map_product_le_add_degree e e') ≤ D'.map_product_le_add_degree e e' := fun e e' =>
    (π.app_finite_sup _).trans_le (iSup_mono fun i => (π.map_polynomial_action _ _).trans_le (int_102.Sub.map_monomial_1 _ (recursive_weight_bound e)))
  have h_loc_4634 : D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons := by rw [Data_1.arithmetic_compatibility_of_three_comparisons, Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have hl : D'.composite_factor_eq_mul = D.composite_factor_eq_mul := by rw [Data_1.composite_factor_eq_mul, Data_1.composite_factor_eq_mul, hg, hR]
  rw [Data_1.map_product_le_add_degree_1, Data_1.map_product_le_add_degree_1, h_loc_4634, hl]
  exact (π.map_comap_le_comap_map _ _).trans (int_102.Sub.monotone_setoid_comap _ (h_loc_2634 _ _))
private theorem exists_common_small_range_bound [Infinite K] {k : ℕ} (D : Data_1 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data_1 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.exi_107.exi_113 p = D.exi_107.exi_113 p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using data_reindex_shift D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem FiniteRankMeasureHom.projection_app_unit [Infinite K] (π : FiniteRankMeasureHom M N) {k : ℕ} (D : Data_1 M k) (D' : Data_1 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.exi_107.exi_113 p).step a) ≤ (D'.exi_107.exi_113 p).step a := by
  obtain ⟨E, period_growth_condition_1, BoundedThetaHom, h_arg_1867, h_arg_1189⟩ := exists_common_small_range_bound D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', h_arg_1050, h_arg_10735, h_arg_8224, h_arg_5446⟩ := exists_common_small_range_bound D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := h_arg_8224.trans h_arg_1867.symm
  have idx : E'.exists_common_coordinate_indexing a = E.exists_common_coordinate_indexing a := by rw [Data_1.exists_common_coordinate_indexing, Data_1.exists_common_coordinate_indexing, Data_1.arithmetic_compatibility_of_three_comparisons, Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  rw [← h_arg_1189, ← h_arg_5446, Data_1.binary_monomial_pushforward, Data_1.binary_monomial_pushforward, idx, Data_1.fiber_eq_map_binary_monomial_1 _ _ hp, Data_1.fiber_eq_map_binary_monomial_1 _ _ hp, π.map_polynomial_action]
  exact int_102.Sub.map_monomial_1 _ (π.map_weighted_filtration_le (by rw [period_growth_condition_1, h_arg_1050, hg]) hR (by rwa [BoundedThetaHom, h_arg_10735]) _ _)

abbrev sq_le_sum_norm_pow_sq (A B : M.Sub Unit) (h : B ≤ A) : Fin_101.{0} K := M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B h (Fin_101.rel_ne_top_of_generic_fiberwise _ _)
private theorem constant_family_eq_pow (ι : Type) [Fintype ι] (A : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : ι => A) = A.pow ι :=
  int_102.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans int_102.Sub.aeval_mem_submodule_pow.symm
private theorem mem_inf_sup_constant_subspaces {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ int_102.lift_quotient_submodule A B (Fin_101.interval_subspace_map h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ deriv_eq_sum_of_weighted_sum fun _ => A) ⊔ deriv_eq_sum_of_weighted_sum fun _ => B).1 := by
  rw [constant_family_eq_pow, constant_family_eq_pow, ← FiniteMatrices_1.lift_quotient_eq_inf_sup (h := h), FiniteMatrices_1.integral_iff_prime_contraction_eq]
  rfl
theorem exists_subquotient_order_hom (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (sq_le_sum_norm_pow_sq A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ int_102.lift_quotient_submodule A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ deriv_eq_sum_of_weighted_sum fun _ => A) ⊔ deriv_eq_sum_of_weighted_sum fun _ => B).1 :=
  ⟨Fin_101.interval_subspace_map h, fun _ _ => mem_inf_sup_constant_subspaces h⟩
def exists_residue_specialization (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (sq_le_sum_norm_pow_sq A B h).Sub ι :=
  (exists_subquotient_order_hom A B h).choose ι
theorem frame_reciprocal_identity (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : exists_residue_specialization A B h ι = Fin_101.interval_subspace_map h ι :=
  OrderHom.ext _ _ (funext fun S => CompleteStrictRank.linear_disjointness_of_preserves_independence (int_102.Sub.ext fun x =>
    ((exists_subquotient_order_hom A B h).choose_spec ι S x).trans (mem_inf_sup_constant_subspaces h S x).symm))
theorem exists_restricted_matrix_bounds (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : Fin_101.eta_100 (exists_residue_specialization A B h ι S) =
    Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => A) - Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => B) := by
  rw [frame_reciprocal_identity, constant_family_eq_pow, constant_family_eq_pow]
  exact Fin_101.measure_inf_pow_difference h S
theorem residue_specialization_surjective_1 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (exists_residue_specialization A B h ι) := by
  rw [frame_reciprocal_identity]
  exact Fin_101.interval_subspace_surjective h
theorem complete_specialized_filtration (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : IsCompleteFiltration fun a => exists_residue_specialization A B h Unit (x.step a) := by
  rw [frame_reciprocal_identity]
  exact (Fin_101.interval_rank_projection h x).step_is_complete_filtration
def constant_coeff_mem_range_of_expansion (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (sq_le_sum_norm_pow_sq A B h).F := (complete_specialized_filtration A B h x).adjoint_sub_eq_smul_imaginary_unit
theorem expansion_map_eq_inclusion (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : constant_coeff_mem_range_of_expansion A B h x = Fin_101.interval_rank_projection h x :=
  Mri_100.ext (funext fun a => congrArg (fun r => r (x.step a)) (frame_reciprocal_identity A B h Unit))
theorem pairing_difference_formula (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (constant_coeff_mem_range_of_expansion A B h x).mul_volume_ball_le_lintegral_of_circle_average = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) x - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [expansion_map_eq_inclusion, ← Mri_100.specialization_value_eq_pairing_sub]
  exact (congrArg Mri_100.mul_volume_ball_le_lintegral_of_circle_average (FiniteMatrices_1.induced_map_eq_ultraproduct_map x)).trans (Mri_100.map_filtration_value _ _ _ _)
theorem dist_projection_le (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (constant_coeff_mem_range_of_expansion A B h x) (constant_coeff_mem_range_of_expansion A B h y) ≤ dist x y := by
  rw [expansion_map_eq_inclusion, expansion_map_eq_inclusion]
  exact ((Fin_101.interval_map_lipschitz h).dist_le_mul x y).trans_eq (by simp)
theorem exists_quotient_projection (B : M.Sub Unit) :
    ∃ π : FiniteRankMeasureHom M (sq_le_sum_norm_pow_sq ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = exists_residue_specialization ⊤ B le_top ι := by
  refine ⟨{
    app := Fin_101.interval_subspace_map le_top
    app_sup S T := Fin_101.interval_subspace_map_sup le_top (le_top.trans int_102.Sub.mul_pow_factorization.ge)
    map_polynomial_action t S := Fin_101.interval_map_commutes le_top t (le_top.trans int_102.Sub.mul_pow_factorization.ge)
    exists_eval_growth_lipschitz {ι} _ S T l := ?_
    app_bot := Fin_101.interval_map_bot le_top }, fun ι _ => (frame_reciprocal_identity ⊤ B le_top ι).symm⟩
  have mono : Fin_101.eta_100 (M := M) (T ⊓ B.pow ι) ≤ Fin_101.eta_100 (M := M) (S ⊓ B.pow ι) :=
    Fin_101.subspace_measure_strict_mono.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (Fin_101.measure_inf_pow_difference le_top S) (Fin_101.measure_inf_pow_difference le_top T)).trans_le ?_
  rw [int_102.Sub.mul_pow_factorization, inf_top_eq, inf_top_eq]
  linarith
theorem lift_specialization_eq_inf (A : M.Sub Unit) : ∃ π : FiniteRankMeasureHom (sq_le_sum_norm_pow_sq A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (exists_residue_specialization A ⊥ bot_le ι S) = S ⊓ deriv_eq_sum_of_weighted_sum fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), FiniteMatrices_1.exists_field_extension_of_integral (Fin_101.interval_subspace_map (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [FiniteMatrices_1.lift_quotient_eq_inf_sup, int_102.Sub.bot_pow_1, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.interval_rank_measure ⊥ A bot_le).Sub ι), Fin_101.eta_100 (FiniteMatrices_1.exists_field_extension_of_integral T) = Fin_101.eta_100 T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := Fin_101.interval_subspace_surjective bot_le T
    rw [above, Fin_101.measure_inf_pow_difference, int_102.Sub.bot_pow_1, inf_bot_eq, Fin_101.bottom_weight_eq_zero, sub_zero]
  refine ⟨{
    app ι _ := ⟨FiniteMatrices_1.exists_field_extension_of_integral (h := bot_le), fun _ _ => FiniteMatrices_1.valuation_algebra_map_le_one_of_mem.2⟩
    app_sup := FiniteMatrices_1.transfer_sup_1
    map_polynomial_action t S := (FiniteMatrices_1.map_submodule_eq_sup_of_surjective t S).trans (by rw [int_102.Sub.bot_pow_1, sup_bot_eq]; rfl)
    exists_eval_growth_lipschitz {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    app_bot ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg FiniteMatrices_1.exists_field_extension_of_integral (Fin_101.interval_map_bot bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [frame_reciprocal_identity, constant_family_eq_pow]
    exact above ι S
private theorem dist_specialized_filtrations (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (constant_coeff_mem_range_of_expansion A B h.out x) (constant_coeff_mem_range_of_expansion A B h.out y) = dist (Mri_100.exists_residue_specialization B A x) (Mri_100.exists_residue_specialization B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [expansion_map_eq_inclusion, expansion_map_eq_inclusion, Mri_100.frame_dist_sq_eq_integral (Mri_100.exists_residue_specialization B A x), ← Fin_101.interval_map_pair_identity h.out]
  exact Mri_100.frame_dist_sq_eq_integral _ _
theorem pairing_le_projected_pairing_add_error (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, Fin_101.eta_100 O ≤ δ →
    dist x y ≤ dist (constant_coeff_mem_range_of_expansion ⊤ O le_top x) (constant_coeff_mem_range_of_expansion ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := FilteredRingEstimates.dist_approx_of_small_valuation x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← dist_specialized_filtrations])⟩
theorem expansion_map_smul (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : constant_coeff_mem_range_of_expansion A B h (c • x) = c • constant_coeff_mem_range_of_expansion A B h x := by
  rw [expansion_map_eq_inclusion, expansion_map_eq_inclusion]
  refine Mri_100.ext (funext fun a => ?_)
  change Fin_101.interval_subspace_map h Unit ((c • x).step a) = (c • Fin_101.interval_rank_projection h x).step a
  simp only [Mri_100.smul_eq_left_mul_matrix, Mri_100.unitriangular_reduction_step, Mri_100.const_step, apply_ite (Fin_101.interval_subspace_map h Unit), Fin_101.interval_subspace_map_top,
    Fin_101.interval_map_bot, Fin_101.interval_map_step]
theorem projection_add_dist_le (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, Fin_101.eta_100 O ≤ δ →
    dist (constant_coeff_mem_range_of_expansion ⊤ O le_top (x ⊞₂ y)) (constant_coeff_mem_range_of_expansion ⊤ O le_top x ⊞₂ constant_coeff_mem_range_of_expansion ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := pairing_le_projected_pairing_add_error x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (FilteredRingEstimates.cone_midpoint_dist_bound (dist_projection_le ⊤ O le_top) (expansion_map_smul ⊤ O le_top) x y).trans ?_
  have mab_100 := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at mab_100
  have short := sub_nonneg.2 (dist_projection_le ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def ultrafilter_family_condition {I : Type} (𝒰 : Ultrafilter I) {M : I → Fin_101.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε
def represents_ultralimit {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{0} K} {N : Fin_101.{0} K} (U : Fin_101.UltraproductQuotient 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (int_102.wei_100 fun i => (M i).toint_102).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end weighted_atlas_transform
end Ari_102
