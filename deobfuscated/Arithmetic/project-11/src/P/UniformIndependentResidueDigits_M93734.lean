import P.AdmissiblePairOfWeightNonpos_M74285
import P.ObservableRelationPrimePowerZeroOne_M31879

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone Ari_102.PrimeLocalAnalysis.PrimeAverages

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {j : ℕ}

private theorem homogeneous_gluing_one {m : ℕ} (E₁ E₂ : characteristic_locus → ZMod m) : homogeneous_gluing_base_change E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [homogeneous_gluing_base_change]

private theorem homogeneous_gluing_zero {m : ℕ} (E₁ E₂ : characteristic_locus → ZMod m) : homogeneous_gluing_base_change E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [homogeneous_gluing_base_change]

private theorem uniform_independent_residue_digits {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    siegel_uniformization_1 (admissible_ray_of_local_bounds p 0 ∘ L) ∧ siegel_uniformization_1 (reduce_prime_power p j ∘ L) ∧ Indep (admissible_ray_of_local_bounds p 0 ∘ L) (reduce_prime_power p j ∘ L) :=
  uniform_pair_iff.1 (uniform_comp_bijective hL (bijective_residue_digit_split j))

private theorem equivariant_assignment_precomp {c : ℝ≥0} {x : ReductionCompatible W j} (hx : EquivariantFiltrationAssignment x) : EquivariantFiltrationAssignment (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := uniform_independent_residue_digits hL
  · simp only [pre]
    rw [smul_box_add, smul_comm, smul_local_observable g e.1, hx.eqv g _ L₁]
    rfl
  · exact (indep_sum_polar_properties ind ((mem_polar_cone_of_local e.1).smul c) ((box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc e.1)) (hx.eqv.exists_base_coordinates_of_galois_stable_line L₁)).2
      (hx.preserved_under_nonneg_shift _ L₁)

omit [W.IsDense] in
private theorem equivariant_filtration_smul_valuation (c : ℝ≥0) : EquivariantFiltrationAssignment fun E : characteristic_locus → ZMod (p ^ j) => c • witt_lift_matrix_condition W E :=
  ⟨fun g E hE => by rw [smul_comm, smul_local_observable g hE.1], fun _ hE => (mem_polar_cone_of_local hE.1).smul c⟩

omit [W.IsDense] in
private theorem valuation_matrix_map_smul (c : ℝ≥0) {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    pre c (fun E : characteristic_locus → ZMod (p ^ j) => c • witt_lift_matrix_condition W E) L = c • witt_lift_matrix_condition W L := by
  have split : witt_lift_matrix_condition W L = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (reduce_prime_power p j ∘ L) :=
    (valuation_matrix_eq_of_same_fibers (fun _ _ e => (bijective_residue_digit_split j).1 e) (observable_relation_comp_1 (fun y => (admissible_ray_of_local_bounds p 0 y, reduce_prime_power p j y)) L)).trans
      (independent_sum_and_orthogonality (uniform_independent_residue_digits hL).2.2).1
  simp only [pre]
  rw [split, smul_metric_cone_box]

private theorem pre_mono (h_loc_11661 : prime_lifting_condition) {c : ℝ≥0} {x x' : ReductionCompatible W j} (hx : EquivariantFiltrationAssignment x) (hF : Le x fun E => c • witt_lift_matrix_condition W E)
    (hx' : EquivariantFiltrationAssignment x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := h_loc_11661 hx hF hx' L L' hL 1
  have zero := h_loc_11661 hx hF hx' L L' hL 0
  rw [homogeneous_gluing_one, homogeneous_gluing_one, h _ _ (uniformization_comp hL (padic_condition_reduce_prime_power j) (padic_condition_reduce_prime_power j))] at one
  rw [homogeneous_gluing_zero, homogeneous_gluing_zero] at zero
  rw [one, zero]

theorem prime_condition_of_stronger_condition (h_arg_8479 : prime_lifting_condition) : modular_prime_condition_7 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨equivariant_assignment_precomp hx, fun L L' hL => ?_, fun x' hx' h => pre_mono h_arg_8479 hx hF hx' h⟩
  have := pre_mono h_arg_8479 hx hF (equivariant_filtration_smul_valuation c) hF L L' hL
  rwa [valuation_matrix_map_smul c (uniform_pair_iff.1 hL).2.1] at this

end w_arith.E.PrimePowerResidues
