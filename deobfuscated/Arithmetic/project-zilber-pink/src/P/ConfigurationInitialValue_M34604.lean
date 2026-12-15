module

public import P.FlatConditionTranspose_M42797
public import P.UpZero_M03842

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.polynomial_specialization_condition

variable {F F' : Flat} {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)}

theorem configuration_initial_value (x : configuration_space indexed_three_by_three_matrix) : configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion := if_pos le_rfl

theorem configuration_weight_sq_eq_pairing (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : configuration_weight_3 I x ^ 2 = configuration_space.pairing_eq_weighted_sum I x x :=
  Real.sq_sqrt (configuration_pairing_nonnegative I x)

theorem configuration_filtration_bound (h : preserves_flat F r) (hx : configuration_constraint I x)
    (one : ∀ y ≥ (0 : ℝ), r.tendsto_of_flat_valuation_transfer ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ ⟨configuration_condition_transform x y, 0⟩ = Real.exp (y ^ 2 * configuration_weight_3 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.filtered_matrix_bound (fun _ : Unit => ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
      (fun o : Bool => if o then ⟨configuration_condition_transform x y, β⟩ else ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) = complex_auxiliary_function_2 (y * configuration_weight_3 I x) β 0) :
    GaussianMomentLimit F I x := by
  refine ⟨fun y hy => ?_, fun y hy β => ?_⟩
  · rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun _ : Unit => ⟨configuration_condition_transform x y, 0⟩) 1
      (fun _ => configuration_constraint_local_ideal_expansion I) fun _ => hx.configuration_condition_transform y).congr fun j => ?_
    simp only [neg_zero, up_zero, unit_trace_pairing_eq]
    exact trace_exponent_independent one_pos configuration_integral_poly_data (valuation_transfer_equiv_refl _)
  · rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
      (fun o : Bool => if o then ⟨configuration_condition_transform x y, β⟩ else ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun _ _ => 1)
      (fun _ => configuration_constraint_local_ideal_expansion I) fun o => by cases o; exacts [configuration_constraint_local_ideal_expansion I, hx.configuration_condition_transform y]).congr
      fun j => ex_congr one_pos
        (fun _ => by simpa [up_zero, Moc_101.Int_103] using configuration_integral_poly_data) (fun o => ?_) _
    cases o
    · simpa [up_zero, Moc_101.Int_103] using configuration_integral_poly_data
    · exact valuation_transfer_equiv_refl _

theorem configuration_pairing_condition (h0 : MatrixMoveCompatibility r) (hx : configuration_constraint I x) :
    regular_function_pairing r (fun _ : Bool => configuration_condition_transform x) (fun _ : Bool => configuration_condition_transform x) fun _ _ => configuration_space.pairing_eq_weighted_sum I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.configuration_agree_self

theorem gaussian_moment_limit (h : preserves_flat F r) (h0 : MatrixMoveCompatibility r) (hx : configuration_constraint I x) : GaussianMomentLimit F I x :=
  have e := configuration_pairing_condition h0 hx
  have z : ∀ _ : Bool, configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion := fun _ => configuration_initial_value x
  configuration_filtration_bound h hx (fun y hy => by rw [e.gauge_eq_exp_sq_dist z z true hy, configuration_weight_sq_eq_pairing]; simp)
    fun y hy β => e.auxiliary_function_pair_eq z z true hy β 0

theorem gaussian_moment_limit_alt (hm : flat_compatible F F') (h : preserves_flat F r) (h0 : MatrixMoveCompatibility r) (hx : configuration_constraint I x) :
    GaussianMomentLimit F' I x :=
  have e := configuration_pairing_condition h0 hx
  have z : ∀ _ : Bool, configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion := fun _ => configuration_initial_value x
  configuration_filtration_bound (h.flat_condition_transpose hm) hx
    (fun y hy => by rw [valuation_pair_symm, e.valuation_projection_eq_exp z z true hy, configuration_weight_sq_eq_pairing]; simp)
    fun y hy β => Eq.trans (congrArg NNReal.toReal <| (r.dual_norm_eq_transpose _ _ _).trans <| by
      congr 1 <;> funext o <;> cases o <;> first | rfl | simp [Tag.exi_106])
      (e.auxiliary_function_diagonal z z true hy β 0)

theorem norm_scale_le_one_sub_neg {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : norm_scale σ b ≤ 1 - norm_scale σ (-b) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hS : MeasurableSet {z : ℝ | -b ≤ σ * z} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have h1 : (gaussianReal 0 1).real {-b / σ} = 0 := by simp [Measure.real]
  unfold norm_scale
  conv_lhs => rw [← hm]
  rw [map_measureReal_apply (f := fun x : ℝ => -x) (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {z : ℝ | b ≤ σ * z}),
    ← probReal_compl_eq_one_sub hS]
  refine (measureReal_mono (s₂ := {z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (by rw [h1, add_zero]))
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_le, mul_neg] at hz ⊢
  rcases (show σ * z ≤ -b by linarith).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ((eq_div_iff hσ.ne').2 (by rw [mul_comm]; exact h))

end Ari_102.FiniteConfigurations.polynomial_specialization_condition
