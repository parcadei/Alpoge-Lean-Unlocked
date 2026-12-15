import P.AdmissiblePairOfWeightNonpos_M74285
import P.ExistsBoundedAnnihilatorOfAeval_M42762
import P.ObservableRelationPrimePowerZeroOne_M31879

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

private theorem equivariant_assignment_up {x : ReductionCompatible W j} (hx : EquivariantFiltrationAssignment x) : EquivariantFiltrationAssignment (x.up (j + 1)) :=
  ⟨hx.eqv.comp (residue_map_of_le (Nat.le_succ j)), fun _ hE => hx.preserved_under_nonneg_shift _ (hE.comp (residue_map_of_le (Nat.le_succ j)))⟩

private theorem reduction_succ_eq_pre (x : ReductionCompatible W j) : reduction_compatible_succ x = pre 1 x := funext fun L => by simp [reduction_compatible_succ, pre]

private theorem reduction_succ_up_1 (x : ReductionCompatible W j) : (reduction_compatible_succ x).up (j + 1 + 1) = reduction_compatible_succ (x.up (j + 1)) := funext fun L => by
  have low : admissible_ray_of_local_bounds p 0 ∘ dist_le_of_rare_residue_error p (j + 1) ∘ L = admissible_ray_of_local_bounds p 0 ∘ L := funext fun ω => ray_truncate_of_lt (by omega) (by omega) _
  have high : reduce_prime_power p j ∘ dist_le_of_rare_residue_error p (j + 1) ∘ L = dist_le_of_rare_residue_error p j ∘ reduce_prime_power p (j + 1) ∘ L :=
    funext fun ω => (PrimeAverages.reduce_prime_power_succ (Nat.le_succ j) _).symm
  simp only [ReductionCompatible.up, reduction_compatible_succ, low, high]

theorem prime_residue_condition_of_prime_bounds (h_arg_8479 : prime_lifting_condition) (h_loc_3425 : modular_prime_condition_7) : prime_residue_condition_64 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨mem_succ_of_bounded_iteration, h_loc_22008, quadratic_forms_eq_sum_embeddings⟩, ⟨lx, h_arg_805, lq⟩, split⟩ := h
  have one : ∀ {k} {y : ReductionCompatible W k}, Le y (witt_lift_matrix_condition W) → Le y fun E => (1 : ℝ≥0) • witt_lift_matrix_condition W E := fun hy => by simpa using hy
  have h_loc_3758 := h_loc_3425 mem_succ_of_bounded_iteration (one lx)
  have h_loc_17626 := h_loc_3425 h_loc_22008 (one h_arg_805)
  have uniform_pair_independence := h_loc_3425 quadratic_forms_eq_sum_embeddings lq
  have nu := equivariant_assignment_up h_loc_22008
  refine ⟨⟨reduction_succ_eq_pre x ▸ h_loc_3758.1, reduction_succ_eq_pre x' ▸ h_loc_17626.1, uniform_pair_independence.1⟩, ⟨?_, ?_, uniform_pair_independence.2.1⟩, ?_⟩
  · rw [reduction_succ_eq_pre]
    simpa using h_loc_3758.2.1
  · rw [reduction_succ_eq_pre]
    simpa using h_loc_17626.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : siegel_uniformization_1 (exi_114 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂))) :=
    (PrimeAverages.uniform_comp_bijective hA ((bijective_residue_digit_split (j + 1)).prodMap (bijective_residue_digit_split (j + 1)))).comp
      (uniform_fibers_of_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := uniform_pair_iff.1 all
  have h_loc_19273 : Indep (exi_114 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂))) Z :=
    hi.mono (PrimeAverages.observable_relation_comp_1 (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((admissible_ray_of_local_bounds p 0 a.1, admissible_ray_of_local_bounds p 0 a.2), (reduce_prime_power p (j + 1) a.1, reduce_prime_power p (j + 1) a.2))) (exi_114 A₁ A₂)) fun _ _ e => e
  have h_loc_11407 := indep_coordinate_complement hNB h_loc_19273
  have h_mem_481 := ModularMeasure_3.indep_of_observable_left h_loc_19273 (ModularMeasure_3.coordinate_pair_relation _ _)
  have h_loc_17470 : observable_relation (reduce_prime_power p (j + 1) ∘ A₁) (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_loc_25225 : observable_relation (reduce_prime_power p (j + 1) ∘ A₂) (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_loc_16617 : ∀ (y : ReductionCompatible W (j + 1)), EquivariantFiltrationAssignment y → ∀ s : ℤ,
      bou_100 (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z) (y (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hB s)).1).mono (observable_relation_glue h_loc_17470 h_loc_25225 s)
  have h_loc_16954 := (nu.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 hB).2.1).mono h_loc_25225
  have exists_cartan_fixed_pointwise : ∀ v, bou_100 (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (ModularMeasure_3.coordinate_pair_relation _ _)
  have h_loc_710 : ∀ v : Fin 3, bou_100 (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z)
      ((l • x (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1) (reduce_prime_power p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => exists_uniform_witt_bound_1 (exists_uniform_witt_bound_1 (bounded_and_zero_smul (h_loc_16617 x mem_succ_of_bounded_iteration _) l) (bounded_and_zero_smul h_loc_16954 l)) (exists_cartan_fixed_pointwise v)
  have label : ∀ v : Fin 3, (l • reduction_compatible_succ x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (reduction_compatible_succ x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) ⊞₂
        ((l • x (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1) (reduce_prime_power p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [reduction_succ_up_1, reduction_succ_eq_pre, reduction_succ_eq_pre, ← smul_metric_cone_box, h_arg_8479 mem_succ_of_bounded_iteration (one lx) nu A₁ A₂ hA, one_smul, smul_metric_cone_box, smul_metric_cone_box]
    exact (indep_dist_and_assoc h_loc_11407 ((mem_polar_cone_of_local hN.1).smul l) (bounded_and_zero_smul (bounded_parameter_set_of_loc hN.1) l)
      (exists_uniform_witt_bound_1 (bounded_and_zero_smul (h_loc_16617 x mem_succ_of_bounded_iteration _) l) (bounded_and_zero_smul h_loc_16954 l)) (exists_cartan_fixed_pointwise v)).2.symm
  have h_loc_22064 : (weighted_triple_value θ fun v => (l • reduction_compatible_succ x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (reduction_compatible_succ x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) ⊞₂ weighted_triple_value θ fun v =>
        (l • x (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1) (reduce_prime_power p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have com_108 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [weighted_triple_value, independent_parameter_bound_1 (int_cast_injective_of_seven_le hp) hN h_loc_11407 h_loc_710 l 6, Nat.cast_ofNat,
      scaled_projection_difference hN h_loc_11407 (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) h_loc_710 6) weight, com_108]
  have h_loc_23367 : (pre R q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ R • (reduction_compatible_succ x').up (j + 1 + 1) A₂) ⊞₂ weighted_triple_value θ c =
      R • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) ⊞₂
        ((q (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (reduce_prime_power p (j + 1) ∘ A₂)) ⊞₂ weighted_triple_value θ c) := by
    have ideal_height_bound_of_extension : R • reduction_compatible_succ (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [reduction_compatible_succ, pre, smul_metric_cone_box]
    rw [reduction_succ_up_1, ideal_height_bound_of_extension, h_arg_8479 quadratic_forms_eq_sum_embeddings lq (PrimeIndexedMeasures.equivariant_filtration_smul_1 nu R) A₁ A₂ hA 6]
    exact (indep_dist_and_assoc h_loc_11407 ((mem_polar_cone_of_local hN.1).smul R) (bounded_and_zero_smul (bounded_parameter_set_of_loc hN.1) R)
      (exists_uniform_witt_bound_1 (h_loc_16617 q quadratic_forms_eq_sum_embeddings 6) (bounded_and_zero_smul h_loc_16954 R)) (bounded_parameter_combination hp h_loc_11407.2.1 exists_cartan_fixed_pointwise θ)).2.symm
  rw [h_loc_22064, h_loc_23367]
  exact (pow_le_pow_left₀ dist_nonneg (ModularMeasures.uniform_pair_bounded_comparison _ _ _) 2).trans (split _ _ Z c hB h_mem_481 hc)

end w_arith.E.PrimePowerResidues
