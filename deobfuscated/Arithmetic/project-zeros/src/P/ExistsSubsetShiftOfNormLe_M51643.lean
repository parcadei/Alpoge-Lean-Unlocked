module
public import P.NumField_Finset_M67439

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.NumberFieldResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem exists_subset_shift_of_norm_le {j : ℕ} (hj : j < G.N) : ∃ g : residue_coordinate_space,
    (∀ k < G.n, prime_power_lift_condition_reindex g (G.X k) = fun ω => translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))) ∧ prime_power_lift_condition_reindex g G.Z = G.hypersurface_coefficient_family j := by
  classical
  let IntegralMatrixLift : characteristic_locus → ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) := fun ω k => G.X k ω
  let W : characteristic_locus → mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀ := fun ω => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω)
  obtain ⟨h_loc_4551, h_loc_1019, hI⟩ := uniform_pair_iff.mp G.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨int_109, h_arg_2892, -⟩ := uniform_pair_iff.mp h_loc_1019
  obtain ⟨-, hCs, -⟩ := uniform_pair_iff.mp h_arg_2892
  have hW : siegel_uniformization_1 W :=
    ((joint_iff_marginals_and_independence (E := fun i : Fin G.N => fun ω => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω))).mp hCs).1 ⟨j, hj⟩
  have hXZ : Indep IntegralMatrixLift G.Z :=
    hI.mono (FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' h => congrArg Prod.fst h
  have h_le_2645 : Indep IntegralMatrixLift W :=
    hI.mono (FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' h => congrArg (fun p => p.2.2 ⟨j, hj⟩) h
  have hV : siegel_uniformization_1 fun ω => (IntegralMatrixLift ω, G.Z ω) := uniform_pair_iff.mpr ⟨h_loc_4551, int_109, hXZ⟩
  obtain ⟨hS, hSI⟩ := Indep.finite_polynomial_system_estimate h_loc_4551 h_le_2645 fun w : mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀ =>
    Equiv.addRight (fun k : Fin G.n => basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b w.1))
  have hZc : siegel_uniformization_1 (G.hypersurface_coefficient_family j) := FiniteMeasureModels.uniformization_right hW
  have h_loc_8328 := hSI.mono (FiniteMeasureModels.random_variable_relation_refl _)
    (show observable_relation (G.hypersurface_coefficient_family j) W from fun ω ω' h => congrArg Prod.snd h)
  have hV' := uniform_pair_iff.mpr ⟨hS, hZc, h_loc_8328⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (FiniteMeasureModels.uniformizations_equivalent hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end com_125.Field.NumberFieldResidues
