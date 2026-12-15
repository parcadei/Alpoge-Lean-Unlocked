module

public import P.ExistsSiegelCombinationMatrix_M16707
public import P.FlatConditionTranspose_M10269
public import P.PlaneMeasureUpperRectangle_M00392
import P.HomCongruenceOfTraceNondegenerate_M62702
import P.IntegrableOnWeightedTail_M82246

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMeasureMatrices

theorem integral_coordinate_mul_plane_measure (p q s : ℝ) : ∫ z, z.1 * z.2 ∂plane_measure p q s = p * q := by
  have sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have form : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) := fun z => by ring
  rw [integral_plane_measure p q s (f := fun z => z.1 * z.2) (by fun_prop)]
  simp only [form]
  rw [integral_add ((sq.comp_fst _).const_mul _) ((one.mul_prod one).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun t : ℝ => t) fun t : ℝ => t, integral_fun_fst fun t : ℝ => t ^ 2, second]
  simp

variable {C R J : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} {ρ : MonotoneSubspacePair r} {c₀ : C} {r₀ : R}

theorem equivariant_factor_comparison (ρ : MonotoneSubspacePair r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.K k₀ ≤ ρ.mat_100 k₀ γ c b :=
  (ρ.is_glb_ray_sup k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem path_subspace_le_sup (ρ : MonotoneSubspacePair r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.is_glb_ray_sup k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero, h]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : regular_function_pairing r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem relative_join_eq_one (ρ : MonotoneSubspacePair r) (j : J) : ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  have one := h.gauge_eq_exp_sq_dist hc hr j le_rfl 0 0
  rw [hc] at one
  simp [ρ.M.rel_sup_right_1, ρ.eval_relations_eq_zero_iff, one]

variable (W : SubobjectIntervalQuotient ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem unit_subobject_integral_eq_one (j : J) : W.N.paired_integrals_eq_diagonal = 1 := by
  rw [← Fin_101.weight_integral_eq_double_sum, IntegrableFunctions_3.subobject_mass_eq_rel W le_sup_right, relative_join_eq_one h hc hr ρ j, ENNReal.toReal_one]

theorem truncated_filtration (j : J) : IsCompleteFiltration fun b => W.read Unit (ρ.mat_100 ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine ExtendedMeasureBounds.antitone_second_moment_bound (fun _ _ hb => (W.read Unit).mono (ρ.local_mean_square_mono _ _ le_rfl hb))
    ((gaussianReal 0 1).map fun z => √(G j j) * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ((memLp_id_gaussianReal 2).const_mul _)
  · rw [IntegrableFunctions_3.relative_read_value W (equivariant_factor_comparison ρ _ _ _ _) (path_subspace_le_sup ρ _ (hc j) _ _), h.relative_measure_eq_exp_mul_scale hc hr, Real.exp_zero, one_mul,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [Fin_101.weight_integral_eq_double_sum, unit_subobject_integral_eq_one h hc hr W j, probReal_univ]

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem finite_rank_ratio_estimate_1 (a b : ℝ) : Fin_101.eta_100 (M := W.N) (W.read Unit (ρ.mat_100 ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.mat_100 ⟨r₀, 0⟩ (pc j') 0 b)) = local_factor p q s a b := by
  rw [← IntegrableFunctions_3.read_inf W (equivariant_factor_comparison ρ _ _ _ _) (path_subspace_le_sup ρ _ (hc j) _ _) (equivariant_factor_comparison ρ _ _ _ _) (path_subspace_le_sup ρ _ (hc j') _ _),
    ← Fin_101.val_eq_ratio_multiplier, IntegrableFunctions_3.relative_read_value W (le_inf (equivariant_factor_comparison ρ _ _ _ _) (equivariant_factor_comparison ρ _ _ _ _))
      (inf_le_left.trans (path_subspace_le_sup ρ _ (hc j) _ _)), h.local_measure_eq_factor hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem cone_pairing_eq_gram_entry {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.mat_100 ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.mat_100 ⟨r₀, 0⟩ (pc j') 0 b)) : MetricCone.matrix_family_bilinear_form x y = G j j' := by
  have law : Mri_100.theta_add_two_smul x y = plane_measure p q s := Mri_100.joint_measure_eq_of_upper_rectangles x y fun a b => by
    rw [plane_measure_upper_rectangle, hx, hy, Fin_101.val_eq_ratio_multiplier, finite_rank_ratio_estimate_1 h hc hr W hp hq hs]
  rw [Mri_100.independent_sum_matrix_estimate, law, integral_coordinate_mul_plane_measure, hq]

end Ari_102.FiniteConfigurations.FiniteMeasureMatrices
