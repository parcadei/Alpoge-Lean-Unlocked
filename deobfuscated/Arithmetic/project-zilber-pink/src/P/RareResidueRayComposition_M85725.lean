module
public import P.NumField_Finset_M67439
public import P.LiftSumIdentity_M08314
public import P.UniformBasisCoordinates_M00621

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.NumberFieldResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem rare_residue_ray_composition {j : ℕ} (hj : j < G.N) : siegel_uniformization_1 (top G j) := by
  classical
  let sec_103 : Fin G.N := ⟨j, hj⟩
  have h1 := (uniform_pair_iff (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω)))).mp G.eventually_norm_sub_fderiv_le_second_variable
  have h2 := (uniform_pair_iff (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω)))).mp h1.2.1
  have h3 := (uniform_pair_iff (E := G.R) (E' := fun ω (i : Fin G.N) => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω))).mp h2.2.1
  have hW : siegel_uniformization_1 fun ω => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω) :=
    ((joint_iff_marginals_and_independence (E := fun (i : Fin G.N) ω => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω))).mp h3.2.1).1 sec_103
  have h_le_2645 : Indep (fun ω (k : Fin G.n) => G.X k ω) (fun ω => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω)) :=
    h1.2.2.mono (FiniteMeasureModels.random_variable_relation_refl _) (fun ω ω' h => congrArg (fun p => p.2.2 sec_103) h)
  have hP : siegel_uniformization_1 fun ω => ((fun k : Fin G.n => G.X k ω), (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω)) :=
    uniform_pair_iff.mpr ⟨h1.1, hW, h_le_2645⟩
  have hQ : siegel_uniformization_1 fun ω => (((fun k : Fin G.n => G.X k ω), G.hypersurface_coefficient_family j ω), G.admissible_parameter_pair j ω) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hP
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  obtain ⟨h_arg_10629, -, h_loc_10636⟩ := uniform_pair_iff.mp hQ
  have hXZ : siegel_uniformization_1 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
    uniform_pair_iff.mpr ⟨h1.1, h2.1, h1.2.2.mono (FiniteMeasureModels.random_variable_relation_refl _) (fun ω ω' h => congrArg Prod.fst h)⟩
  obtain ⟨g, hg⟩ := conj' hXZ.1 h_arg_10629.1 (FiniteMeasureModels.uniformizations_equivalent hXZ h_arg_10629)
  have h_le_6348 : ∀ ω, ∀ k < G.n, G.X k (g.1.symm ω) = G.X k ω := fun ω k hk =>
    congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  have h_lt_599 : ∀ ω, G.Z (g.1.symm ω) = G.hypersurface_coefficient_family j ω := fun ω => congrArg Prod.snd (congrFun hg ω)
  have homogeneous_pred : ∀ ω, lam G (g.1.symm ω) = lam G ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by rw [h_le_6348 ω k (Finset.mem_range.mp hk)]
  have hB := G.uniform_basis_coordinates (Nat.zero_le _)
  have hB' : (fun ω => basis_coordinates_mod b (G.M 0) (G.exi_138 0 ω)) =
      fun ω => basis_coordinates_mod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.Z ω)) :=
    funext fun ω => by rw [lift_sum_identity G ω, basis_coordinates_mod_lift_1]
  rw [hB'] at hB
  have hT : siegel_uniformization_1 fun ω => basis_coordinates_mod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω)) := by
    have h := hB.prime_power_lift_condition_reindex g
    have he : prime_power_lift_condition_reindex g (fun ω => basis_coordinates_mod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.Z ω))) =
        fun ω => basis_coordinates_mod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω)) := by
      funext ω
      show basis_coordinates_mod b (G.M 0) (lam G (g.1.symm ω) + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.Z (g.1.symm ω))) = _
      rw [homogeneous_pred, h_lt_599]
    rwa [he] at h
  have h_loc_20356 : Indep (fun ω => basis_coordinates_mod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω))) (G.admissible_parameter_pair j) :=
    h_loc_10636.mono (fun ω ω' h => by
      have hx : ∀ k < G.n, G.X k ω = G.X k ω' := fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩
      have hz : G.hypersurface_coefficient_family j ω = G.hypersurface_coefficient_family j ω' := congrArg Prod.snd h
      have hl : lam G ω = lam G ω' :=
        Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.mp hk)]
      show basis_coordinates_mod b _ (lam G ω + _ * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω)) = basis_coordinates_mod b _ (lam G ω' + _ * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω'))
      rw [hl, hz]) (FiniteMeasureModels.random_variable_relation_refl _)
  have hS := (Indep.finite_polynomial_system_estimate hT h_loc_20356 fun r => Equiv.addRight (basis_coordinates_mod b (G.M 0) (G.loc_100 * exists_uniform_adjoint_residual_bound b r))).1
  have htop : top G j = fun ω => Equiv.addRight (basis_coordinates_mod b (G.M 0) (G.loc_100 * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)))
      (basis_coordinates_mod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.hypersurface_coefficient_family j ω))) := by
    funext ω
    simp only [top, Equiv.coe_addRight, basis_coordinates_mod_add]
    abel
  rw [htop]
  exact hS

end com_125.Field.NumberFieldResidues
