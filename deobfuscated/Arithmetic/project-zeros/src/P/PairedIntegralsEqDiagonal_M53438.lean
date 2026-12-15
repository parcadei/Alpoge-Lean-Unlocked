module

public import P.ArithmeticAction_M35644

import P.MapPreservesBilinearForm_M69934

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone

variable {K : Type} [Field K]
structure rooted_direction_relation (W : NormalizedMeasureAction K) where
  M : Fin_101.{0} K
  φ : M.toint_102.Hom W.M.toint_102
  the_104 : Fin_101.is_measure_preserving φ
  F : configuration_space prime_measure_index → M.F
  map_F : ∀ x : configuration_space prime_measure_index, x.EventualResidueModel → Fin_101.map_mem_cone_of_maps_generators φ (the_104 Unit) (F x) = W.F x
  act : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace rooted_direction_relation
variable {W : NormalizedMeasureAction K} (b : rooted_direction_relation W)
theorem map_step_of_residue_model {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem map_injective_1 : Function.Injective (Fin_101.map_mem_cone_of_maps_generators b.φ (b.the_104 Unit)) :=
  (Fin_101.isometry_cone_map _ _).injective
theorem paired_integrals_eq_diagonal : b.M.paired_integrals_eq_diagonal = 1 := b.the_104.paired_integrals_eq_diagonal.symm.trans W.mass
theorem map_step_move (g : configuration_permutation_subgroup prime_measure_index) (x : configuration_space prime_measure_index) (a : ℝ) (h : x.EventualResidueModel) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  Fin_101.is_measure_preserving.fin_cast_injective b.the_104 <| by
    rw [b.map_act, b.map_step_of_residue_model h, W.map_step_move g x a h, b.map_step_of_residue_model (eventual_residue_model_closure.move h g.2)]
theorem eventual_ratio_multiplier {x x' : configuration_space prime_measure_index} (h : x.EventualResidueModel) (h' : x'.EventualResidueModel) (a a' : ℝ) :
    Fin_101.eta_100 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      Fin_101.eta_100 (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.map_step_of_residue_model h, ← b.map_step_of_residue_model h', ← int_102.Hom.app_inf, b.the_104]
theorem value_direct_sum_ge_log_card : configuration_function_condition configuration_space.EventualResidueModel b.F := fun I x x' hx hx' => by
  simpa only [b.eventual_ratio_multiplier hx hx'] using W.chain I x x' hx hx'
theorem exists_invertible_matrix_of_composition (x x' : configuration_space prime_measure_index) (h : x.EventualResidueModel) (h' : x'.EventualResidueModel) : ∃ p q r, ∀ a a',
    Fin_101.eta_100 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = local_factor p q r a a' := by
  simpa only [b.eventual_ratio_multiplier h h'] using W.normal x x' h h'
theorem eval_weighted_homogeneous_scale (ξ : ℝ≥0) (x : configuration_space prime_measure_index) (hξ : ξ ≠ 0) (h : x.EventualResidueModel) :
    b.F (x.eval_weighted_homogeneous_scale ξ) = ξ • b.F x := b.map_injective_1 <| by
  rw [b.map_F _ (eventual_residue_model_closure.scale h (NNReal.coe_pos.2 hξ.bot_lt)), Fin_101.map_cone_smul,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := b.map_injective_1 <| by
  rw [Fin_101.map_binary_sum, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x : configuration_space prime_measure_index) (h : x.FiniteLeftContinuousFiltration I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ b.F x := b.map_injective_1 <| by
  rw [Fin_101.map_binary_sum, Fin_101.map_cone_smul, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, configuration_space.filtration_of_evaluation_condition le_rfl⟩, W.lift ϱ I x h]
theorem dist_sq_eq_integral_sub_sq {x x' : configuration_space prime_measure_index} (h : x.EventualResidueModel) (h' : x'.EventualResidueModel) :
    dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (Fin_101.isometry_cone_map _ _).dist_eq]
theorem dist_lift_eq (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (h : x.FiniteLeftContinuousFiltration I)
    (h' : x'.FiniteLeftContinuousFiltration I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist_sq_eq_integral_sub_sq ⟨I, h.lift ϱ.coe_nonneg⟩ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.dist_lift_eq ϱ I x x' h h',
    b.dist_sq_eq_integral_sub_sq ⟨I, h⟩ ⟨I, h'⟩]
theorem residue_matrix_rank_bound {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → configuration_space prime_measure_index}
    (h : ∀ i, (y i).EventualResidueModel) (a : κ → ℝ) :
    Fin_101.eta_100 (M := b.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((b.F (y i)).step (a i))) =
      Fin_101.eta_100 (M := W.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.the_104 ρ, b.the_104.app_finite_sup]
  simp only [int_102.Hom.map_gradient, b.map_step_of_residue_model (h _)]
theorem exists_joint_modular_model {m : ℕ} (c : DisjointPrimeBlocks m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → configuration_space prime_measure_index) (a : κ → ℝ) (h : ∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) :
    Fin_101.eta_100 (M := b.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      Fin_101.eta_100 (M := b.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i)
        ((b.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i))) :=
  (b.residue_matrix_rank_bound v (fun i => (c.eventual_residue_models_of_filtrations (h i)).1) a).trans <| (W.power c v x a h).trans
    (b.residue_matrix_rank_bound v (fun i => (c.eventual_residue_models_of_filtrations (h i)).2) a).symm
def lifted_constraint_subspace : NormalizedMeasureAction K where
  M := b.M
  mass := b.paired_integrals_eq_diagonal
  F := b.F
  act := b.act.toAdmissibleSubobjectAction
  ratio_multiplier_eq := b.act.eta_100
  map_step_move := b.map_step_move
  chain := b.value_direct_sum_ge_log_card
  normal := b.exists_invertible_matrix_of_composition
  scale := b.eval_weighted_homogeneous_scale
  add := b.add
  lift := b.lift
  dist_lift_eq := b.dist_lift_eq
  power := b.exists_joint_modular_model
theorem cone_map_equivariant (g : configuration_permutation_subgroup prime_measure_index) (y : b.lifted_constraint_subspace.M.F) :
    Fin_101.map_mem_cone_of_maps_generators b.φ (b.the_104 Unit) (g • y) = g • Fin_101.map_mem_cone_of_maps_generators b.φ (b.the_104 Unit) y :=
  Mri_100.ext (funext fun a => b.map_act g Unit (y.step a))
theorem exists_lifted_constraint_preimage : ∀ U ∈ W.arithmetic_bounds_of_common_scale, ∃ V ∈ b.lifted_constraint_subspace.arithmetic_bounds_of_common_scale, b.φ.app Unit V = U :=
  fun _ ⟨x, a, hx, e⟩ => ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.map_step_of_residue_model hx a⟩
theorem arithmetic_bounds_eq_univ {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale ι) :
    b.lifted_constraint_subspace.M.SubspaceDivisorData b.lifted_constraint_subspace.arithmetic_bounds_of_common_scale ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := Fin_101.exists_generated_sublattice_preimage b.φ b.exists_lifted_constraint_preimage hB
    ⟨A', hA', (Fin_101.eventually_bounded_ratio b.φ (b.the_104 ι) A A').symm.trans_lt (e ▸ hd)⟩
end rooted_direction_relation
theorem exists_uniform_section_delta (W : NormalizedMeasureAction K) :
    ∃ b : rooted_direction_relation W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale ι := by
  classical
  have hF (x : configuration_space prime_measure_index) (hx : x.EventualResidueModel) :
      W.F x ∈ Set.range (Fin_101.map_mem_cone_of_maps_generators (W.M.generated_measure_inclusion W.arithmetic_bounds_of_common_scale) (Fin_101.measure_preserving_ultrafilter_map Unit)) := by
    rw [Fin_101.range_eq_stepwise_divisor_data]; exact fun a => Fin_101.mem_divisor_data_of_generated (int_102.GeneratedSublattice.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := Fin_101.AdmissibleSubobjectAction.exists_witt_coefficients_of_support_bound (𝒰 := W.arithmetic_bounds_of_common_scale) (⟨W.act, W.ratio_multiplier_eq⟩ : Fin_101.AdmissibleSubobjectAction _ W.M)
    fun g U hU => Fin_101.mem_divisor_data_of_generated (NormalizedMeasureAction.GeneratedSublattice.arithmeticAction_1 (int_102.GeneratedSublattice.gen hU) g)
  exact ⟨⟨W.M.gen W.arithmetic_bounds_of_common_scale, W.M.generated_measure_inclusion W.arithmetic_bounds_of_common_scale, Fin_101.measure_preserving_ultrafilter_map,
    fun x => if h : x.EventualResidueModel then (hF x h).choose else 0,
    fun x hx => by simpa [hx] using (hF x hx).choose_spec, act, hact⟩,
    fun ι _ => Fin_101.range_generated_measure_inclusion⟩
end Ari_102.PrimeLocalAnalysis
