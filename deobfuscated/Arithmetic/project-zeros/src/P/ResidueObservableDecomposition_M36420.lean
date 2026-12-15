module

public import P.MeasureFinsetUnionLeSum_M09482
public import P.ZmodPairMapApply_M29121
public import P.MinpolyEqOfMonicIrreducible_M68951

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.NumberFieldResidues_2
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

def level_product_equiv (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n) × mem_of_coordinate_extension D M' ≃ mem_of_coordinate_extension D (G.M 0) :=
  FiniteResidueRings.coordinate_extension_equiv _ _ _ hM.symm

def prime_power_coordinate_map (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    characteristic_locus → mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n) :=
  fun ω => ((level_product_equiv G M' hM).symm (NumberFieldResidues.top G 0 ω)).1

def reduced_coordinate_observable (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) :
    characteristic_locus → mem_of_coordinate_extension D M' :=
  fun ω => ((level_product_equiv G M' hM).symm (NumberFieldResidues.top G j ω)).2

namespace ResidueFieldReduction_1

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem modular_product_equiv_apply (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : characteristic_locus) :
    NumberFieldResidues.top G j ω = level_product_equiv G M' hM (assemble_modular_levels G (fun k => G.X k ω),
      tot_100 G M' (fun k => G.X k ω) + lifting_relation_term G M' (G.admissible_parameter_pair j ω) (G.hypersurface_coefficient_family j ω)) := by
  funext d
  rw [top_residue_eq_coordinate_add_mul G hπ, level_product_equiv, FiniteResidueRings.zmod_pair_map_apply]
  simp only [assemble_modular_levels, tot_100, lifting_relation_term, Pi.add_apply, ← Nat.cast_add, ZMod.val_natCast]
  obtain ⟨w, h_arg_5646⟩ : ∃ w, w = coordinate_level G (fun k => G.X k ω) d / (G.q₀ : ℕ) ^ G.n +
      (normalized_inverse_data_of_eval G * (G.admissible_parameter_pair j ω d).val + (G.q₀ : ℕ) ^ minpoly_eq_of_monic_irreducible G * (G.hypersurface_coefficient_family j ω d).val) := ⟨_, rfl⟩
  rw [← h_arg_5646]
  have hL := Nat.mod_add_div (coordinate_level G (fun k => G.X k ω) d) ((G.q₀ : ℕ) ^ G.n)
  have hw := Nat.mod_add_div w M'
  have key : coordinate_level G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * normalized_inverse_data_of_eval G * (G.admissible_parameter_pair j ω d).val + G.S * (G.hypersurface_coefficient_family j ω d).val =
      coordinate_level G (fun k => G.X k ω) d % (G.q₀ : ℕ) ^ G.n + (G.q₀ : ℕ) ^ G.n * (w % M') + G.M 0 * (w / M') := by
    rw [hM, size_eq_prime_power_product]
    zify at hL hw h_arg_5646 ⊢
    linear_combination -hL - ((G.q₀ : ℕ) : ℤ) ^ G.n * hw - ((G.q₀ : ℕ) : ℤ) ^ G.n * h_arg_5646
  rw [key, Nat.cast_add _ (G.M 0 * (w / M')), Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem residue_eq_assemble_levels (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (ω : characteristic_locus) : prime_power_coordinate_map G M' hM ω = assemble_modular_levels G (fun k => G.X k ω) := by
  unfold prime_power_coordinate_map
  rw [modular_product_equiv_apply G hπ M' hM 0 ω, Equiv.symm_apply_apply]

theorem modular_lift_decomposition (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : characteristic_locus) :
    reduced_coordinate_observable G M' hM j ω = tot_100 G M' (fun k => G.X k ω) + lifting_relation_term G M' (G.admissible_parameter_pair j ω) (G.hypersurface_coefficient_family j ω) := by
  unfold reduced_coordinate_observable
  rw [modular_product_equiv_apply G hπ M' hM j ω, Equiv.symm_apply_apply]

end ResidueFieldReduction_1

theorem residue_observable_decomposition (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    siegel_uniformization_1 (fun ω => (prime_power_coordinate_map G M' hM ω, reduced_coordinate_observable G M' hM 0 ω, reduced_coordinate_observable G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) := by
  classical
  have hM' := ResidueFieldReduction_1.modulus_eq_prime_power_mul_base G hM
  have h1 := (uniform_pair_iff (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω)))).mp G.eventually_norm_sub_fderiv_le_second_variable
  have h2 := (uniform_pair_iff (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω)))).mp h1.2.1
  have h3 := (uniform_pair_iff (E := G.R) (E' := fun ω (i : Fin G.N) => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω))).mp h2.2.1
  have lie_103 : 0 < G.N := by omega
  have hN1 : 1 < G.N := by omega
  let project_tail_blocks : (Fin G.N → mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀) → (mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀) × (mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀) :=
    fun f => (f ⟨0, lie_103⟩, f ⟨1, hN1⟩)
  have hbij : Function.Bijective project_tail_blocks := by
    constructor
    · intro f g hfg
      funext i
      obtain ⟨v, wed_100⟩ := i
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · exact congrArg Prod.fst hfg
      · exact congrArg Prod.snd hfg
    · intro q
      refine ⟨fun i => if i.1 = 0 then q.1 else q.2, ?_⟩
      simp [project_tail_blocks]
  have hcp : siegel_uniformization_1 (exi_114 (fun ω => (G.admissible_parameter_pair 0 ω, G.hypersurface_coefficient_family 0 ω)) (fun ω => (G.admissible_parameter_pair 1 ω, G.hypersurface_coefficient_family 1 ω))) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h3.2.1 (Equiv.ofBijective project_tail_blocks hbij)
  obtain ⟨hc0, hc1, h_le_3672⟩ := uniform_pair_iff.mp hcp
  have hV0 := ResidueFieldReduction_1.lifting_term_uniform G hn hM'.symm (R := G.admissible_parameter_pair 0) (Z := G.hypersurface_coefficient_family 0) hc0
  have hV1 := ResidueFieldReduction_1.lifting_term_uniform G hn hM'.symm (R := G.admissible_parameter_pair 1) (Z := G.hypersurface_coefficient_family 1) hc1
  have h_loc_1312 : Indep (fun ω => ResidueFieldReduction_1.lifting_relation_term G M' (G.admissible_parameter_pair 0 ω) (G.hypersurface_coefficient_family 0 ω))
      (fun ω => ResidueFieldReduction_1.lifting_relation_term G M' (G.admissible_parameter_pair 1 ω) (G.hypersurface_coefficient_family 1 ω)) :=
    h_le_3672.mono (fun ω ω' e => by obtain ⟨complex_linear_part_basis, antilinear_part_eq⟩ := Prod.mk.inj e; simp only [complex_linear_part_basis, antilinear_part_eq])
      (fun ω ω' e => by obtain ⟨complex_linear_part_basis, antilinear_part_eq⟩ := Prod.mk.inj e; simp only [complex_linear_part_basis, antilinear_part_eq])
  have h_le_4700 := uniform_pair_iff.mpr ⟨hV0, hV1, h_loc_1312⟩
  have h_loc_2253 : Indep (fun ω (k : Fin G.n) => G.X k ω) (exi_114 (fun ω => ResidueFieldReduction_1.lifting_relation_term G M' (G.admissible_parameter_pair 0 ω) (G.hypersurface_coefficient_family 0 ω))
      (fun ω => ResidueFieldReduction_1.lifting_relation_term G M' (G.admissible_parameter_pair 1 ω) (G.hypersurface_coefficient_family 1 ω))) :=
    h1.2.2.mono (FiniteMeasureModels.random_variable_relation_refl _) (fun ω ω' e => by
      have spe_100 := congrArg (fun p => p.2.2) e
      have complex_linear_part_basis := congrFun spe_100 ⟨0, lie_103⟩
      have antilinear_part_eq := congrFun spe_100 ⟨1, hN1⟩
      obtain ⟨h_loc_17672, h_loc_7840⟩ := Prod.mk.inj complex_linear_part_basis
      obtain ⟨identity_matrix_embedding, h_loc_20585⟩ := Prod.mk.inj antilinear_part_eq
      simp only at h_loc_17672 h_loc_7840 identity_matrix_embedding h_loc_20585
      simp only [exi_114, h_loc_17672, h_loc_7840, identity_matrix_embedding, h_loc_20585])
  let cF : (∀ k : Fin G.n, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) → mem_of_coordinate_extension D M' :=
    fun x d => ((ResidueFieldReduction_1.orbit_coordinate_index G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')
  have h_loc_20222 := Indep.finite_polynomial_system_estimate h_le_4700 h_loc_2253.symm fun x => Equiv.addRight (cF x, cF x)
  have h_mem_1036 : siegel_uniformization_1 (fun ω => ResidueFieldReduction_1.orbit_coordinate_equiv G (fun k : Fin G.n => G.X k ω)) :=
    h1.1.comp (prime_condition_of_surjective _ (ResidueFieldReduction_1.coordinate_map_surjective_of_pos G hn))
  have hind := h_loc_20222.2.symm.mono (Y := fun ω => ResidueFieldReduction_1.orbit_coordinate_equiv G (fun k : Fin G.n => G.X k ω))
    (fun ω ω' e => congrArg (ResidueFieldReduction_1.orbit_coordinate_equiv G) e) (FiniteMeasureModels.random_variable_relation_refl _)
  have hP := uniform_pair_iff.mpr ⟨h_mem_1036, h_loc_20222.1, hind⟩
  let h_loc_15956 : (mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k.1))) ×
      (mem_of_coordinate_extension D M' × mem_of_coordinate_extension D M') ≃ mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ G.n) × mem_of_coordinate_extension D M' × mem_of_coordinate_extension D M' ×
        (∀ k : {k : Fin G.n // 1 ≤ k.1}, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k.1)) :=
    { toFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hU := FiniteMeasureModels.siegel_uniformization_comp_equiv hP h_loc_15956
  have heq : (fun ω => (prime_power_coordinate_map G M' hM ω, reduced_coordinate_observable G M' hM 0 ω, reduced_coordinate_observable G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) = fun ω => h_loc_15956 (exi_114
        (fun ω => ResidueFieldReduction_1.orbit_coordinate_equiv G (fun k : Fin G.n => G.X k ω))
        (fun ω => (Equiv.addRight (cF fun k : Fin G.n => G.X k ω, cF fun k : Fin G.n => G.X k ω))
          ((exi_114 (fun ω => ResidueFieldReduction_1.lifting_relation_term G M' (G.admissible_parameter_pair 0 ω) (G.hypersurface_coefficient_family 0 ω))
            (fun ω => ResidueFieldReduction_1.lifting_relation_term G M' (G.admissible_parameter_pair 1 ω) (G.hypersurface_coefficient_family 1 ω))) ω)) ω) := by
    funext ω
    have hc : ResidueFieldReduction_1.tot_100 G M' (fun k => G.X k ω) = cF fun k : Fin G.n => G.X k ω := by
      funext d
      simp only [ResidueFieldReduction_1.tot_100, cF, ResidueFieldReduction_1.assembled_level_coordinate]
    have he : ResidueFieldReduction_1.assemble_modular_levels G (fun k => G.X k ω) = (ResidueFieldReduction_1.orbit_coordinate_equiv G fun k : Fin G.n => G.X k ω).1 := by
      funext d
      simp only [ResidueFieldReduction_1.assemble_modular_levels, ResidueFieldReduction_1.assembled_level_coordinate]
      rfl
    rw [ResidueFieldReduction_1.residue_eq_assemble_levels G hπ M' hM, ResidueFieldReduction_1.modular_lift_decomposition G hπ M' hM, ResidueFieldReduction_1.modular_lift_decomposition G hπ M' hM, hc, he]
    simp only [h_loc_15956, Equiv.coe_fn_mk, exi_114, Equiv.coe_addRight, Prod.mk_add_mk, add_comm]
    rfl
  rw [heq]
  exact hU

end ExtendedRiemannHypothesis_1.NumberFieldResidues_2
