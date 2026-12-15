module

public import P.EventuallyExistsAlgebraicModel_M21017
public import P.ExistsBoundedLocalIdealExpansion_M65247
public import P.FgAdjoinAndIsTranscendenceBasis_M46146
import P.MapPreservesBilinearForm_M69934
import P.PowUnit_M60539

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Eqv
export _root_.Ari_102.PrimeLocalAnalysis.Eqv (exists_base_coordinates_of_galois_stable_line)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Eqv
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (uniformizations_equivalent reindex_inv_cancel)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (parameter_condition_of_local exists_common_exceptional_integer)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1
export _root_.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1 (mul_volume_ball_le_lintegral_of_circle_average smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
export _root_.Ari_102.PrimeLocalAnalysis.Indep (periodic_relation_of_coefficients mono)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (finite_prime_integrable_all_steps bilinear_form_eq_zero_of_indep prime_condition_of_surjective smul_finset_sum_character_1 algebraic_independent_of_adjoin_eq_top bilinear_form_nonneg_of_equivariant)
export _root_.Ari_102.PrimeLocalAnalysis (ker_reindex_eq_move valuation_measure_eq_gaussian joint_iff_marginals_and_independence)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6 (int_101)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
export _root_.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (H prime_power_lift_condition_reindex)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

section siegel_uniformization_1

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → Γ}

theorem siegel_uniformization_1.tendsto_of_flat_valuation_transfer (hE : siegel_uniformization_1 fun ω α => E α ω) (α : σ) : siegel_uniformization_1 (E α) := (joint_iff_marginals_and_independence.mp hE).1 α

theorem siegel_uniformization_1.exists_integral_reindexing [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : siegel_uniformization_1 fun ω α => E α ω)
    {i : τ → σ} (hi : Function.Injective i) : siegel_uniformization_1 fun ω t => E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t => x (i t), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact siegel_uniformization_1.comp hE (prime_condition_of_surjective f fun y =>
    ⟨Function.extend i y 0, funext fun t => hi.extend_apply y 0 t⟩)

theorem siegel_uniformization_1.indep_of_distinct_indices (hE : siegel_uniformization_1 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  Indep.mono (uniform_pair_iff.mp (FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.funSplitAt a Γ) :
      siegel_uniformization_1 (exi_114 (E a) fun ω (b : {b // b ≠ a}) => E b ω))).2.2 (fun _ _ hω => hω)
    fun _ _ hω => funext fun t => congrFun hω ⟨i t, hi t⟩

theorem exists_uniform_residue_family (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → characteristic_locus → ZMod p, siegel_uniformization_1 fun ω α => E α ω :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, uniformization_row_sum (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem siegel_uniformization_1.exists_disjoint_reindexing {E' : σ → characteristic_locus → Γ} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hle_121 : siegel_uniformization_1 fun ω α => E' α ω) : ∃ g : residue_coordinate_space, ∀ α, PrimeLocalAnalysis.prime_power_lift_condition_reindex g (E α) = E' α :=
  (conj' hE.1 hle_121.1 (FiniteMeasureModels.uniformizations_equivalent hE hle_121)).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α

end siegel_uniformization_1

theorem rep_finset_sum {L : Type} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {Φ : Mri_100.Flat L ν} {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → Mri_100 L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (prime_power_fiber_scaling_finset_sum s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω => (l.map fun α => X α ω).sum)
      (List.foldr (fun u v => MetricCone.box u v) 0 (l.map x)) := fun l => by
    induction l with
    | nil => simpa using Mri_100.Flat.exists_bounded_local_ideal_expansion Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [prime_power_fiber_scaling_finset_sum, Finset.sum_toList] using key s.toList

section h_arg_8475

variable {K : Type} [Field K] {M N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ S : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit S) = Fin_101.eta_100 S)

theorem map_finset_sum_character_1 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ hφ (prime_power_fiber_scaling_finset_sum s x) = prime_power_fiber_scaling_finset_sum s fun α => Fin_101.map_mem_cone_of_maps_generators φ hφ (x α) := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => exact Fin_101.cone_map_zero φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, Fin_101.map_binary_sum, ih]

theorem map_preserves_theta_level (x : M.F) : (Fin_101.map_mem_cone_of_maps_generators φ hφ x).exists_computable_theta_level = x.exists_computable_theta_level := Fin_101.map_preserves_theta_level φ hφ x

theorem mapped_pairing_integrand (x y : M.F) (a : ℝ) :
    Mri_100.filtration_pairing_integrand (Fin_101.map_mem_cone_of_maps_generators φ hφ x) (Fin_101.map_mem_cone_of_maps_generators φ hφ y) a = Mri_100.filtration_pairing_integrand x y a := by
  unfold Mri_100.filtration_pairing_integrand Fin_101.map_mem_cone_of_maps_generators
  rw [Mri_100.pairing_transfer_transfer _ _ _ φ.app_inf]

theorem filtration_compatibility_map {J : Type} {x x' : J → M.F} (h : Mri_100.Pai_100 x x') :
    Mri_100.Pai_100 (fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (x j)) fun j => Fin_101.map_mem_cone_of_maps_generators φ hφ (x' j) :=
  ⟨fun j => Fin_101.compatible_pair_map_iff φ hφ (h.adj_100 j), fun i j =>
    ⟨Fin_101.map_weighted_matrix_condition φ hφ (h.adj_100 i) (h.the_104 i j).1,
      Fin_101.map_weighted_matrix_condition φ hφ (h.adj_100 i) (h.the_104 i j).2⟩⟩

end h_arg_8475

section Model

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type}

theorem pairing_integrand_smul (g : residue_coordinate_space) (x y : W.M.F) (a : ℝ) :
    Mri_100.filtration_pairing_integrand (g • x) (g • y) a = Mri_100.filtration_pairing_integrand x y a :=
  mapped_pairing_integrand (W.act.hom g) (W.ratio_multiplier_eq g Unit) x y a

theorem bou_100.residual_sup_step_compatibility {Z : characteristic_locus → Γ} {y z : W.M.F} (hy : bou_100 Z y) (hz : bou_100 Z z) (a b : ℝ) :
    bou_100 Z (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a ⊓ z.step b) : W.M.F) ∧
      bou_100 Z (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a ⊔ z.step b) : W.M.F) := by
  have exists_square_parameter_configuration : ∀ {x : W.M.F}, bou_100 Z x → ∀ g : ↥residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← NormalizedMeasureAction.action_step, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, hx g hg]
  constructor <;> intro g hg <;>
  · rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
    unfold NormalizedMeasureAction.aeval_preserves_congruence Fin_101.map_mem_cone_of_maps_generators
    rw [Mri_100.residual_map_apply]
    simp only [OrderHom.coe_mk, int_102.Hom.app_inf, int_102.Hom.app_sup, exists_square_parameter_configuration hy g hg, exists_square_parameter_configuration hz g hg]

theorem val_inf_eq_mul_of_dense [W.IsDense] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : bou_100 Z y) (a b : ℝ) :
    val ((witt_lift_matrix_condition W E).step a ⊓ y.step b) = val ((witt_lift_matrix_condition W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.periodic_relation_of_coefficients h
  have h_loc_2395 : finite_prime_integrable_all_steps W B.I (B.g⁻¹ • y) := bou_100.exists_common_exceptional_integer hy hoff
  have hY : RelationTerm.power_series_evaluation_condition (Setoid.ker (prime_power_lift_condition_reindex B.g⁻¹ E)) B.I := by
    unfold RelationTerm.power_series_evaluation_condition
    rw [← RelationTerm.move_le_move_iff (B.g : Equiv.Perm characteristic_locus), ← ker_reindex_eq_move, FiniteMeasureModels.reindex_inv_cancel]
    exact hon
  have hF : B.g⁻¹ • witt_lift_matrix_condition W E = witt_lift_matrix_condition W (prime_power_lift_condition_reindex B.g⁻¹ E) := smul_local_observable B.g⁻¹ h.1
  have exists_square_parameter_configuration : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ => rfl
  have hU : (witt_lift_matrix_condition W (prime_power_lift_condition_reindex B.g⁻¹ E)).step a ∈ configuration_subspaces configuration_space.EventualResidueModel W.F B.I :=
    ⟨configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex B.g⁻¹ E)), a, ⟨B.I, configuration_space.filtration_of_evaluation_condition hY⟩, configuration_space.filtration_of_evaluation_condition hY, rfl⟩
  have key := algebraic_independent_of_adjoin_eq_top hU (ι := Unit) (h_loc_2395 b)
  rw [int_102.Sub.pow_unit_1] at key
  calc val ((witt_lift_matrix_condition W E).step a ⊓ y.step b)
      = Fin_101.eta_100 ((B.g⁻¹ • y).step b ⊓ (witt_lift_matrix_condition W (prime_power_lift_condition_reindex B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← exists_square_parameter_configuration, ← exists_square_parameter_configuration, ← int_102.Hom.app_inf, W.ratio_multiplier_eq]
        rfl
    _ = val ((witt_lift_matrix_condition W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← exists_square_parameter_configuration, ← exists_square_parameter_configuration, W.ratio_multiplier_eq, W.ratio_multiplier_eq]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)

namespace CommonMeasureFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod p} {e : characteristic_locus → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem finite_model_measure : IsFiniteMeasure D.m := (CommonMeasureFamily.fundamental_measure_spec D).1

theorem measure_compl_ico_eq_zero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (CommonMeasureFamily.fundamental_measure_spec D).2.1

theorem indicator_transform_congr (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (he : siegel_uniformization_1 e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.indicator_transform_at_six γ e = D.indicator_transform_at_six γ' e := by
  refine CommonMeasureFamily.congr D hγ hγ' he ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem => hμ (h μ hmem)) (CommonMeasureFamily.fundamental_measure_spec D).2.1

theorem indicator_transform_invariant (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √q) e = D.indicator_transform_at_six γ e := by
  have scaled_root_bound : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [scaled_root_bound]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.indicator_transform_congr (measurable_bounded_on_fundamental_interval.eventually_exists_algebraic_model hγ hpos) hγ he fun μ hμ => by
    simp only [Function.comp_apply, specialization_pow_1 n hμ]

theorem frame_dist_sq_eq_integral (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (he : siegel_uniformization_1 e) :
    dist (D.indicator_transform_at_six γ e) (D.indicator_transform_at_six γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := CommonMeasureFamily.fundamental_measure_spec D
  have : IsFiniteMeasure D.m := hm.1
  have ist_101 := PrimeMeasureBounds_6.int_101 hm.2.1 hγ hγ
  have ite_101 := PrimeMeasureBounds_6.int_101 hm.2.1 hγ' hγ'
  have ite_102 := PrimeMeasureBounds_6.int_101 hm.2.1 hγ hγ'
  rw [MetricCone.dist_sq_eq_symm_integral, ← MetricCone.pairing_self_eq_norm_sq, ← MetricCone.pairing_self_eq_norm_sq, CommonMeasureFamily.independent_sum_matrix_estimate D hγ hγ he,
    CommonMeasureFamily.independent_sum_matrix_estimate D hγ' hγ' he, CommonMeasureFamily.independent_sum_matrix_estimate D hγ hγ' he, ← integral_add ist_101 ite_101,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact ist_101.add ite_101
  · exact ite_102.const_mul 2

def polynomial_sum_bound (γ : σ → ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod p) : W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α)

omit [W.IsDense] in
theorem bounded_indicator_transform_of_uniformization (hγ : measurable_bounded_on_fundamental_interval p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) (α : σ) :
    bou_100 (fun ω α => E α ω) (D.indicator_transform_at_six γ (E α)) :=
  bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line (D.eqv γ hγ) (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE α)) fun _ _ hω => congrFun hω α

omit [W.IsDense] in
theorem bounded_polynomial_sum {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    bou_100 (fun ω α => E α ω) (D.polynomial_sum_bound γ E) := fun g hg => by
  unfold CommonMeasureFamily.polynomial_sum_bound; rw [smul_finset_sum_character_1]
  exact congrArg _ (funext fun α => D.bounded_indicator_transform_of_uniformization (hγ α) hE α g hg)

omit [W.IsDense] in
theorem polynomial_sum_bound_reindex (g : residue_coordinate_space) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α))
    (hE : siegel_uniformization_1 fun ω α => E α ω) : g • D.polynomial_sum_bound γ E = D.polynomial_sum_bound γ fun α => prime_power_lift_condition_reindex g (E α) := by
  unfold CommonMeasureFamily.polynomial_sum_bound; rw [smul_finset_sum_character_1]
  exact congrArg _ (funext fun α => D.eqv (γ α) (hγ α) g (E α) (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE α))

theorem indicator_pairing_eq_zero (hγ : measurable_bounded_on_fundamental_interval p γ) (hE : siegel_uniformization_1 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y : W.M.F} (hy : bou_100 (fun ω t => E (i t) ω) y) :
    matrix_family_bilinear_form (D.indicator_transform_at_six γ (E a)) y = 0 :=
  bilinear_form_eq_zero_of_indep (siegel_uniformization_1.indep_of_distinct_indices hE hi) ((CommonMeasureFamily.equivariant_filtration_assignment_of_approx D hγ).preserved_under_nonneg_shift _ (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE a))
    (Eqv.exists_base_coordinates_of_galois_stable_line (D.eqv γ hγ) (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE a)) hy

theorem exists_finite_measure_representation (hE : siegel_uniformization_1 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, measurable_bounded_on_fundamental_interval p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Mri_100.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.indicator_transform_at_six (γ j) (E (a j))) := by
  obtain ⟨E', hle_121⟩ := exists_uniform_residue_family p ((α : σ) × Fin ((fun _ : σ => 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    CommonMeasureFamily.exists_joint_modular_model D (fun _ => 1) (fun _ => Nat.one_pos) hE hle_121
  have hc' : Mri_100.Pai_100 (fun j => x (a j, ⟨γ j, hγ j⟩)) fun j => x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ => hc.adj_100 _, fun _ _ => hc.the_104 _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := Mri_100.Pai_100.exists_finite_measure_representation (filtration_compatibility_map φ hφ hc')
  exact ⟨ν, hν, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem indicator_bilinear_nonneg {γ : ℝ → ℝ≥0} {e : characteristic_locus → ZMod p} (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e)
    {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) {u : W.M.F} (hu : bou_100 Z u) : 0 ≤ matrix_family_bilinear_form (D.indicator_transform_at_six γ e) u :=
  bilinear_form_nonneg_of_equivariant (CommonMeasureFamily.equivariant_filtration_assignment_of_approx D hγ) (CommonMeasureFamily.le D hγ hγ fun _ _ => le_rfl) he
    (bou_100.parameter_condition_of_local hu int_109)

omit [W.IsDense] in
private theorem bounded_step_residual {Δ : Type} {Z : characteristic_locus → Δ} {y : W.M.F} (hy : bou_100 Z y) (a : ℝ) :
    bou_100 Z (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a) : W.M.F) := by
  simpa using (bou_100.residual_sup_step_compatibility hy hy a a).1

private theorem step_pairing_of_orthogonal {γ : ℝ → ℝ≥0} {e : characteristic_locus → ZMod p} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (he : siegel_uniformization_1 e) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) {y : W.M.F} (hy : bou_100 Z y)
    (h0 : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) y = 0) (a : ℝ) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a) : W.M.F) (D.indicator_transform_at_six γ e) = 0 :=
  Mri_100.bilinear_form_step_eq_zero (mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average ((CommonMeasureFamily.equivariant_filtration_assignment_of_approx D hγ).preserved_under_nonneg_shift e he))
    (fun b => by rw [MetricCone.matrix_family_pairing_comm]; exact indicator_bilinear_nonneg D hγ he int_109 (bounded_step_residual hy b))
    (by rw [MetricCone.matrix_family_pairing_comm]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Mri_100.Flat (W.M.Sub Unit) ν}

theorem indicator_pairing_vanishes (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    {y z : W.M.F} (exists_map_of_commuting_action : bou_100 Z y) (finite_of_separating_valuations : bou_100 Z z) (h_mem_2506 : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) y = 0)
    (smul_aeval_mem_of_integral : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) z = 0) {f g h : Ω → ℝ} (reindex_sum_matrix : Φ.Rep f (D.indicator_transform_at_six γ e)) (ry : Φ.Rep g y)
    (sum_mul_vec_smul : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := bou_100.residual_sup_step_compatibility exists_map_of_commuting_action finite_of_separating_valuations
  exact Mri_100.Flat.indicator_pairing_vanishes reindex_sum_matrix ry sum_mul_vec_smul
    (fun a b => by rw [MetricCone.matrix_family_pairing_comm]; exact indicator_bilinear_nonneg D hγ he int_109 (hfix a b).1)
    (fun a b => by rw [MetricCone.matrix_family_pairing_comm]; exact indicator_bilinear_nonneg D hγ he int_109 (hfix a b).2)
    (step_pairing_of_orthogonal D hγ he int_109 exists_map_of_commuting_action h_mem_2506) (step_pairing_of_orthogonal D hγ he int_109 finite_of_separating_valuations smul_aeval_mem_of_integral) hF int

theorem pairing_zero_comparison (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    {y z : W.M.F} (exists_map_of_commuting_action : bou_100 Z y) (finite_of_separating_valuations : bou_100 Z z) (h_mem_2506 : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) y = 0)
    (smul_aeval_mem_of_integral : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) z = 0) {f g h : Ω → ℝ} (reindex_sum_matrix : Φ.Rep f (D.indicator_transform_at_six γ e)) (ry : Φ.Rep g y)
    (sum_mul_vec_smul : Φ.Rep h z) (a : ℝ) :
    Mri_100.filtration_pairing_integrand (D.indicator_transform_at_six γ e ⊞₂ y) z a = Mri_100.filtration_pairing_integrand (D.indicator_transform_at_six γ e) z a + Mri_100.filtration_pairing_integrand y z a := by
  refine Mri_100.Flat.pairing_zero_comparison reindex_sum_matrix ry sum_mul_vec_smul a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.mea_102 sum_mul_vec_smul measurableSet_Ici
  have h_loc_24996 : (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) =
      fun ω => f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, h_loc_24996]
  exact D.indicator_pairing_vanishes hγ he int_109 exists_map_of_commuting_action finite_of_separating_valuations h_mem_2506 smul_aeval_mem_of_integral reindex_sum_matrix ry sum_mul_vec_smul
    (F := fun q => if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (h_loc_24996 ▸ ((Φ.memLp reindex_sum_matrix).integrable_mul (Φ.memLp ry)).indicator hA)

theorem integrable_abs_pow (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.indicator_transform_at_six γ e).exists_computable_theta_level := by
  obtain ⟨ρ, hle⟩ := hγ.det_imaginary_part_transform
  have hγ' : measurable_bounded_on_fundamental_interval p (fun μ => ρ - γ μ) := (measurable_bounded_on_fundamental_interval.const ρ).fg_adjoin_and_is_transcendence_basis hγ.1
  have bounded_field_representation_one : measurable_bounded_on_fundamental_interval p (1 : ℝ → NNReal) := measurable_bounded_on_fundamental_interval.const 1
  have height_bound_scaled_monomial : MetricCone.box (D.indicator_transform_at_six γ e) (D.indicator_transform_at_six (fun μ => ρ - γ μ) e) = ρ • witt_lift_matrix_condition W e := by
    rw [← CommonMeasureFamily.add D hγ hγ' he,
      D.indicator_transform_congr (hγ.add hγ') (bounded_field_representation_one.smul ρ) he
        (fun μ hμ => by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      CommonMeasureFamily.smul D bounded_field_representation_one he, D.one e he]
  have hfix : bou_100 e (D.indicator_transform_at_six γ e) := fun g hg => by rw [D.eqv γ hγ g e he, hg]
  have co_mul_vec_eq_map_of_real_mul_vec := Mri_100.positive_part_integral_le (x := D.indicator_transform_at_six γ e) (y := D.indicator_transform_at_six (fun μ => ρ - γ μ) e)
    (fun a => by rw [MetricCone.matrix_family_pairing_comm]; exact indicator_bilinear_nonneg D hγ' he he.1 (bounded_step_residual hfix a))
  rw [height_bound_scaled_monomial] at co_mul_vec_eq_map_of_real_mul_vec
  have h_loc_11455 := valuation_measure_eq_gaussian (W := W) he.1
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (W.M.Sub Unit) = 1 := by rw [← Mri_100.measure_real_univ (witt_lift_matrix_condition W e), h_loc_11455]; simp
  have h_loc_7596 : ∀ x : W.M.F, IsProbabilityMeasure x.exists_computable_theta_level := fun x =>
    isProbabilityMeasure_iff_real.2 (by rw [Mri_100.measure_real_univ, h_loc_18941])
  have h_loc_21451 : ∀ x : W.M.F, mem_polar_cone_1 x → ∫ t, t ∂x.exists_computable_theta_level = 0 := fun x hx => mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average hx
  refine integral_comparison_of_call_bounds (μ := (D.indicator_transform_at_six γ e).exists_computable_theta_level) (μ' := (ρ • witt_lift_matrix_condition W e).exists_computable_theta_level) ?_ ?_ ?_
    co_mul_vec_eq_map_of_real_mul_vec n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (Mri_100.integrable_fst_joint_measure _ _)
  · intro s
    rw [Mri_100.distribution_smul, h_loc_11455, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [h_loc_21451 _ ((CommonMeasureFamily.equivariant_filtration_assignment_of_approx D hγ).preserved_under_nonneg_shift e he), h_loc_21451 _ (mem_polar_cone_1.smul (mem_polar_cone_of_local he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem integrable_of_indicator_rep (hγ : measurable_bounded_on_fundamental_interval p γ) (he : siegel_uniformization_1 e) {f : Ω → ℝ} (reindex_sum_matrix : Φ.Rep f (D.indicator_transform_at_six γ e)) :
    HasAllAbsoluteMoments ν f :=
  ⟨Φ.mea_102 reindex_sum_matrix, fun n => (Mri_100.Flat.integrable_iff_comp_rep reindex_sum_matrix (F := fun t => |t| ^ n)
    (by fun_prop)).1 (D.integrable_abs_pow hγ he n)⟩

end CommonMeasureFamily

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
