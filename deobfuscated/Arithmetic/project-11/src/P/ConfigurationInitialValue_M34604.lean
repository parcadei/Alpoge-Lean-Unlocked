module

public import P.FlatConditionTranspose_M42797
public import P.UpZero_M03842

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.polynomial_specialization_condition

variable {F F' : Flat} {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)}

theorem configuration_initial_value (x : configuration_space indexed_three_by_three_matrix) : configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion := ite_eq_left le_rfl

theorem configuration_weight_sq_eq_pairing (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : configuration_weight_3 I x ^ 2 = configuration_space.pairing_eq_weighted_sum I x x :=
  Real.sq_sqrt (configuration_pairing_nonnegative I x)

theorem configuration_filtration_bound (h : preserves_flat F r) (hx : configuration_constraint I x)
    (one : ∀ y ≥ (0 : ℝ), r.tendsto_of_flat_valuation_transfer ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ ⟨configuration_condition_transform x y, 0⟩ = Real.exp (y ^ 2 * configuration_weight_3 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.filtered_matrix_bound (fun _ : Unit => ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
      (fun o : Bool => if o then ⟨configuration_condition_transform x y, β⟩ else ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) = complex_auxiliary_function_2 (y * configuration_weight_3 I x) β 0) :
    GaussianMomentLimit F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun _ : Unit => ⟨configuration_condition_transform x y, 0⟩) 1 (fun _ => configuration_constraint_local_ideal_expansion I)
      fun _ => hx.configuration_condition_transform y).congr fun j => ?_
    simp only [neg_zero, up_zero]
    rw [unit_trace_pairing_eq]
    exact trace_exponent_independent one_pos configuration_integral_poly_data (valuation_transfer_equiv_refl _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun o : Bool => if o then ⟨configuration_condition_transform x y, β⟩ else ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
      (fun _ _ => 1) (fun _ => configuration_constraint_local_ideal_expansion I) fun o => ?_).congr fun j => ex_congr one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [configuration_constraint_local_ideal_expansion I, hx.configuration_condition_transform y]
    · rw [neg_zero, up_zero]
      exact configuration_integral_poly_data
    · cases o
      · change ((configuration_valuation_transfer I j configuration_space.exists_bounded_local_ideal_expansion).up 0).Int_103
        rw [up_zero]
        exact configuration_integral_poly_data
      · exact valuation_transfer_equiv_refl _

theorem configuration_pairing_condition (h0 : MatrixMoveCompatibility r) (hx : configuration_constraint I x) :
    regular_function_pairing r (fun _ : Bool => configuration_condition_transform x) (fun _ : Bool => configuration_condition_transform x) fun _ _ => configuration_space.pairing_eq_weighted_sum I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.configuration_agree_self

theorem gaussian_moment_limit (h : preserves_flat F r) (h0 : MatrixMoveCompatibility r) (hx : configuration_constraint I x) : GaussianMomentLimit F I x := by
  have hf := configuration_pairing_condition h0 hx
  refine configuration_filtration_bound h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.gauge_eq_exp_sq_dist (fun _ => configuration_initial_value x) (fun _ => configuration_initial_value x) true hy, configuration_weight_sq_eq_pairing, sub_zero, zero_add]
  · exact hf.auxiliary_function_pair_eq (fun _ => configuration_initial_value x) (fun _ => configuration_initial_value x) true hy β 0

theorem gaussian_moment_limit_alt (hm : flat_compatible F F') (h : preserves_flat F r) (h0 : MatrixMoveCompatibility r) (hx : configuration_constraint I x) : GaussianMomentLimit F' I x := by
  have hf := configuration_pairing_condition h0 hx
  refine configuration_filtration_bound (h.flat_condition_transpose hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [valuation_pair_symm, hf.valuation_projection_eq_exp (fun _ => configuration_initial_value x) (fun _ => configuration_initial_value x) true hy, configuration_weight_sq_eq_pairing, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.auxiliary_function_diagonal (fun _ => configuration_initial_value x) (fun _ => configuration_initial_value x) true hy β 0)
    refine congrArg NNReal.toReal ((r.dual_norm_eq_transpose _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.exi_106]

theorem norm_scale_le_one_sub_neg {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : norm_scale σ b ≤ 1 - norm_scale σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : norm_scale σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), norm_scale]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc norm_scale σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - norm_scale σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, norm_scale]

end Ari_102.FiniteConfigurations.polynomial_specialization_condition
