import P.AdmissiblePairOfWeightNonpos_M74285
import P.ObservableRelationPrimePowerZeroOne_M31879

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.PrimeAverages MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

private theorem uniformization_of_trace_reduction {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L')) :
    siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ∧ siegel_uniformization_1 (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) ∧
      Indep (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) :=
  uniform_pair_iff.1 ((uniform_comp_bijective hL ((bijective_residue_digit_split j).prodMap (bijective_residue_digit_split j))).comp
    (uniform_fibers_of_equiv (Equiv.prodProdProdComm _ _ _ _)))

private theorem scaled_matrix_sum_identity [W.IsDense] (c : ℝ≥0) {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L'))
    {x y : W.M.F} (hx : bou_100 (reduce_prime_power p j ∘ L) x) (hy : bou_100 (reduce_prime_power p j ∘ L') y) :
    (c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ x) ⊞₂ (c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L') ⊞₂ y) =
      c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := uniformization_of_trace_reduction hL
  obtain ⟨e, e', bounded_decomposition_of_component_bounds⟩ := uniform_pair_iff.1 low
  have hx := hx.mono (observable_relation_prime_power_zero_one _ (reduce_prime_power p j ∘ L'))
  have hy := hy.mono (coordinate_pair_relation (reduce_prime_power p j ∘ L) _)
  have cont_diff_at_smul_fderiv_apply : c • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) =
      c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L') := by
    rw [(independent_sum_and_orthogonality bounded_decomposition_of_component_bounds).1, smul_metric_cone_box]
  refine ⟨?_, (indep_dist_and_assoc ind ((mem_polar_cone_of_local low.1).smul c) (bounded_and_zero_smul (bounded_parameter_set_of_loc low.1) c) hx hy).2⟩
  rw [cont_diff_at_smul_fderiv_apply]
  exact (polar_cone_of_indep ind ((mem_polar_cone_of_local e.1).smul c) ((mem_polar_cone_of_local e'.1).smul c) (cont_diff_at_smul_fderiv_apply ▸ (mem_polar_cone_of_local low.1).smul c)
    (bounded_and_zero_smul ((bounded_parameter_set_of_loc e.1).mono (observable_relation_prime_power_zero_one _ _)) c) (bounded_and_zero_smul ((bounded_parameter_set_of_loc e'.1).mono (coordinate_pair_relation _ _)) c) hx hy).2.2

private theorem prime_power_reduction_correction (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    reduce_prime_power p j (x + (s : ZMod (p ^ (j + 1))) * y) = reduce_prime_power p j x + (s : ZMod (p ^ j)) * reduce_prime_power p j y + κ (admissible_ray_of_local_bounds p 0 x, admissible_ray_of_local_bounds p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := residue_add_carry (p := p) j
  obtain ⟨κ₂, h₂⟩ := reduce_prime_power_mul (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (admissible_ray_of_local_bounds p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, residue_zero_mul, prime_power_reduction_eq_cast_hom (Nat.le_succ j), map_intCast]
  ring

private theorem trace_bound_reduction_compatibility (A₁ A₂ : characteristic_locus → ZMod (p ^ (j + 1))) (s : ℤ) :
    witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ homogeneous_gluing_base_change A₁ A₂ s) (admissible_ray_of_local_bounds p 0 ∘ A₂)) = witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) := by
  refine valuation_matrix_eq_of_same_fibers (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [exi_114, homogeneous_gluing_base_change, Prod.mk.injEq, Function.comp, residue_digit_zero_add, residue_zero_mul] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem prime_lifting_condition_holds : prime_lifting_condition := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := uniformization_shear_3 hA s
  obtain ⟨-, h_arg_10524, -⟩ := uniformization_of_trace_reduction hL
  obtain ⟨h_loc_24651, finite_index_system_data, -⟩ := uniform_pair_iff.1 h_arg_10524
  obtain ⟨low, high, ind⟩ := uniformization_of_trace_reduction hA
  obtain ⟨-, h_loc_22076, -⟩ := uniform_pair_iff.1 high
  obtain ⟨s₁, s₂⟩ := scaled_matrix_sum_identity c hL (hx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) (hx'.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)
  obtain ⟨κ, hκ⟩ := prime_power_reduction_correction (p := p) (j := j) s
  set lie_functional_bound := exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)
  set H := homogeneous_gluing_base_change (reduce_prime_power p j ∘ A₁) (reduce_prime_power p j ∘ A₂) s
  have uH : siegel_uniformization_1 H := (uniform_pair_iff.1 (uniformization_shear_3 high s)).1
  have bounded_degree_functions : observable_relation H (exi_114 (reduce_prime_power p j ∘ A₁) (reduce_prime_power p j ∘ A₂)) := observable_relation_glue (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) s
  have scaled_pairing_coeff_square_bound : reduce_prime_power p j ∘ homogeneous_gluing_base_change A₁ A₂ s = fun ω => H ω + κ (lie_functional_bound ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • witt_lift_matrix_condition W lie_functional_bound ⊞₂ x (fun ω => H ω + κ (lie_functional_bound ω)) = c • witt_lift_matrix_condition W lie_functional_bound ⊞₂ x H := by
    rw [binary_sum_comm, independent_shift_identity hx.eqv hxF uH (ind.symm.mono bounded_degree_functions fun _ _ e => e) κ, binary_sum_comm]
  show (c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ homogeneous_gluing_base_change A₁ A₂ s) ⊞₂ x (reduce_prime_power p j ∘ homogeneous_gluing_base_change A₁ A₂ s)) ⊞₂
      (c • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ A₂) ⊞₂ x' (reduce_prime_power p j ∘ A₂)) = _
  rw [s₁, s₂, trace_bound_reduction_compatibility, scaled_pairing_coeff_square_bound, carry]
  exact (indep_dist_and_assoc ind ((mem_polar_cone_of_local low.1).smul c) (bounded_and_zero_smul (bounded_parameter_set_of_loc low.1) c) ((hx.eqv.exists_base_coordinates_of_galois_stable_line uH).mono bounded_degree_functions)
    ((hx'.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076).mono (coordinate_pair_relation _ _))).2.symm

end w_arith.E.PrimePowerResidues
