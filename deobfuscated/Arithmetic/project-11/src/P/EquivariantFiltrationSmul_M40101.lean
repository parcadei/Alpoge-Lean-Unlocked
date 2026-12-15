import P.AdmissiblePairOfWeightNonpos_M74285
import P.BinarySumComm_M19347
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

private theorem uniformization_comp_equiv {α β : Type} [Fintype α] [Fintype β] {V : characteristic_locus → α} (h : siegel_uniformization_1 V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : siegel_uniformization_1 fun ω => f (V ω) :=
  PrimeAverages.uniform_comp_bijective h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem bounded_parameter_reassociate {Γ Δ : Type} {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hy : bou_100 Z' y) (hy' : bou_100 Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [binary_sum_comm y' (x ⊞₂ y), (indep_dist_and_assoc h hN hx hy hy').2]

theorem modular_residue_condition_holds : modular_residue_condition := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', hle_121, ind⟩ := exists_independent_subset_rank_bound (ZMod (p ^ (j + 1))) hE.1
  have u : siegel_uniformization_1 (exi_114 E E') := uniform_pair_iff.2 ⟨hE, hle_121, ind.symm⟩
  obtain ⟨κ, hκ⟩ := residue_add_carry (p := p) j
  have four : siegel_uniformization_1 fun ω => ((admissible_ray_of_local_bounds p 0 (E ω), admissible_ray_of_local_bounds p 0 (E' ω)), (reduce_prime_power p j (E ω), reduce_prime_power p j (E' ω))) :=
    (PrimeAverages.uniform_comp_bijective u ((bijective_residue_digit_split j).prodMap (bijective_residue_digit_split j))).comp
      (uniform_fibers_of_equiv (Equiv.prodProdProdComm _ _ _ _))
  let N : characteristic_locus → ZMod p := admissible_ray_of_local_bounds p 0 ∘ E
  let N' : characteristic_locus → ZMod p := admissible_ray_of_local_bounds p 0 ∘ E'
  let L : characteristic_locus → ZMod (p ^ j) := reduce_prime_power p j ∘ E
  let L' : characteristic_locus → ZMod (p ^ j) := reduce_prime_power p j ∘ E'
  let S : characteristic_locus → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : siegel_uniformization_1 (exi_114 N (exi_114 N' (exi_114 L' S))) := uniformization_comp_equiv four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : siegel_uniformization_1 (exi_114 N' (exi_114 N (exi_114 S L'))) := uniformization_comp_equiv four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : siegel_uniformization_1 (exi_114 N (exi_114 N' (exi_114 L L'))) := uniformization_comp_equiv four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨hlo_163, hA₁, iA⟩ := uniform_pair_iff.1 hA
  obtain ⟨h_arg_9326, hA₂, h_loc_20611⟩ := uniform_pair_iff.1 hA₁
  obtain ⟨h_loc_1673, uS, -⟩ := uniform_pair_iff.1 hA₂
  obtain ⟨-, hB₁, mem_period_index_set⟩ := uniform_pair_iff.1 hB
  obtain ⟨-, -, iB'⟩ := uniform_pair_iff.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := uniform_pair_iff.1 hC
  obtain ⟨-, h_loc_14999, h_arg_10160⟩ := uniform_pair_iff.1 hC₁
  obtain ⟨h_arg_4467, -, h_loc_21523⟩ := uniform_pair_iff.1 (PrimeAverages.uniformization_add_left u)
  have h_loc_12635 : observable_relation (exi_114 N' fun ω => E ω + E' ω) (exi_114 N' (exi_114 N S)) := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (bijective_residue_digit_split j).1 ?_⟩
    simp only [Prod.mk.injEq, residue_digit_zero_add, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have h_loc_24775 : observable_relation (exi_114 N' (exi_114 N S)) (exi_114 N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (admissible_ray_of_local_bounds p 0) e.2
    have h := congrArg (reduce_prime_power p j) e.2
    rw [residue_digit_zero_add, residue_digit_zero_add, e.1] at d
    have lie_adjoint_matrix := add_right_cancel d
    rw [hκ, hκ, e.1, lie_adjoint_matrix] at h
    exact ⟨e.1, lie_adjoint_matrix, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (prime_power_lift_condition_reindex g E)
    rw [smul_comm, hq.eqv g E hE]
  have h_loc_153 : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (uniform_pair_iff (E := admissible_ray_of_local_bounds p 0 ∘ E) (E' := reduce_prime_power p j ∘ E)).1
      (PrimeAverages.uniform_comp_bijective hE (bijective_residue_digit_split j))
    show g • ρ • pre R q E = ρ • pre R q (prime_power_lift_condition_reindex g E)
    rw [smul_comm, pre, pre, smul_box_add, smul_comm g R, smul_local_observable g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := witt_lift_matrix_condition W N'
  set Q := ρ • q L'
  set F' := l • witt_lift_matrix_condition W fun ω => E ω + E' ω with hF'
  have nonarchimedean_sum_le_one_mul : mem_polar_cone_1 a := mem_polar_cone_of_local h_arg_9326.1
  have fa : bou_100 N' a := bounded_parameter_set_of_loc h_arg_9326.1
  have nb : mem_polar_cone_1 (l • witt_lift_matrix_condition W N) := (mem_polar_cone_of_local hlo_163.1).smul l
  have fb : bou_100 N (l • witt_lift_matrix_condition W N) := (box_cone_and_is_closed_of_bounded_parameters N).1.smul l _ (bounded_parameter_set_of_loc hlo_163.1)
  have trace_mul_nilpotent_eq_zero : bou_100 S (l • witt_lift_matrix_condition W S) := (box_cone_and_is_closed_of_bounded_parameters S).1.smul l _ (bounded_parameter_set_of_loc uS.1)
  have jet_eval : bou_100 L' Q := (box_cone_and_is_closed_of_bounded_parameters L').1.smul ρ _ (hq.eqv.exists_base_coordinates_of_galois_stable_line h_loc_1673)
  have h_loc_20774 : mem_polar_cone_1 F' := (mem_polar_cone_of_local h_arg_4467.1).smul l
  have arithmetic_parameter_bound_3 : bou_100 (fun ω => E ω + E' ω) F' := (box_cone_and_is_closed_of_bounded_parameters _).1.smul l _ (bounded_parameter_set_of_loc h_arg_4467.1)
  have h_loc_19584 : observable_relation N' E' := fun _ _ e => congrArg (admissible_ray_of_local_bounds p 0) e
  have h_loc_5925 : observable_relation L' E' := fun _ _ e => congrArg (reduce_prime_power p j) e
  have h_loc_13959 : ∀ c : ℝ≥0, bou_100 N' (c • a) := fun c => (box_cone_and_is_closed_of_bounded_parameters N').1.smul c _ fa
  have valuation_cutoff_1 : bou_100 E' (Q ⊞₂ s • a) := (box_cone_and_is_closed_of_bounded_parameters E').1.box _ (jet_eval.mono h_loc_5925) _ ((h_loc_13959 s).mono h_loc_19584)
  have key : ρ • pre R q E' ⊞₂ F' = l • witt_lift_matrix_condition W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • witt_lift_matrix_condition W S)) := by
    have h_loc_12939 : Indep N' (exi_114 N S) := mem_period_index_set.mono (FiniteWeights_9.random_variable_relation_refl _) fun _ _ e => by
      simp only [exi_114, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • witt_lift_matrix_condition W N ⊞₂ l • witt_lift_matrix_condition W S) := by
      rw [hF', ← smul_metric_cone_box, ← smul_metric_cone_box, ← smul_metric_cone_box, ← (independent_sum_and_orthogonality (h_loc_21523.symm.mono h_loc_19584 (FiniteWeights_9.random_variable_relation_refl _))).1,
        valuation_matrix_eq_of_same_fibers h_loc_12635 h_loc_24775, (independent_sum_and_orthogonality h_loc_12939).1, (independent_sum_and_orthogonality (iB'.mono (FiniteWeights_9.random_variable_relation_refl _) (FiniteWeights_9.observable_relation_prime_power_zero_one _ _))).1]
    have o₁ : observable_relation S (exi_114 N' (exi_114 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : observable_relation N' (exi_114 N' (exi_114 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have residue_measure_scale : observable_relation L' (exi_114 N' (exi_114 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_loc_11013 : bou_100 (exi_114 N' (exi_114 L' S)) (l • witt_lift_matrix_condition W S ⊞₂ l • a) := (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (trace_mul_nilpotent_eq_zero.mono o₁) _ ((h_loc_13959 l).mono o₂)
    have h_loc_5802 : bou_100 (exi_114 N' (exi_114 L' S)) (Q ⊞₂ s • a) := (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (jet_eval.mono residue_measure_scale) _ ((h_loc_13959 s).mono o₂)
    have prod := (polar_cone_of_indep h_loc_20611 (nonarchimedean_sum_le_one_mul.smul l) (nonarchimedean_sum_le_one_mul.smul s) (by rw [smul_add_smul_same]; exact nonarchimedean_sum_le_one_mul.smul _) (h_loc_13959 l) (h_loc_13959 s)
      (trace_mul_nilpotent_eq_zero.mono (FiniteWeights_9.coordinate_pair_relation _ _)) (jet_eval.mono (FiniteWeights_9.observable_relation_prime_power_zero_one _ _))).2.2
    rw [pre, smul_metric_cone_box, smul_smul, binary_sum_comm _ Q, ← hs, ← ContinuousWeights.add_smul_same_direction,
      binary_sum_comm (Q ⊞₂ s • a ⊞₂ l • a) F', binary_sum_comm (Q ⊞₂ s • a) (l • a),
      ← bounded_parameter_reassociate h_loc_21523 h_loc_20774 arithmetic_parameter_bound_3 ((h_loc_13959 l).mono h_loc_19584) valuation_cutoff_1, binary_sum_comm F' (l • a), split,
      bounded_parameter_reassociate iA nb fb (trace_mul_nilpotent_eq_zero.mono o₁) ((h_loc_13959 l).mono o₂), bounded_parameter_reassociate iA nb fb h_loc_11013 h_loc_5802, binary_sum_comm (l • witt_lift_matrix_condition W S) (l • a),
      binary_sum_comm Q (s • a), prod, smul_add_smul_same, add_comm l s, binary_sum_comm (l • witt_lift_matrix_condition W S) Q]

  have fU : bou_100 (exi_114 L L') (Q ⊞₂ l • witt_lift_matrix_condition W S) := (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (jet_eval.mono (FiniteWeights_9.coordinate_pair_relation _ _)) _
    (trace_mul_nilpotent_eq_zero.mono fun _ _ e => by simp only [exi_114, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_loc_20406 : observable_relation E (exi_114 N L) := fun _ _ e => (bijective_residue_digit_split j).1 e
  have h_loc_18863 : observable_relation (exi_114 N L) E := fun _ _ e => by simp only [exi_114, N, L, Function.comp, e]
  calc bounded_multiplier_of_cell_bounds W l (fun E => ρ • pre R q E) E = filtration_level_condition_bounded_filtration_map E (ρ • pre R q E' ⊞₂ F') := equivariant_transport_eq h_loc_153 l u
    _ = filtration_level_condition_bounded_filtration_map (exi_114 N L) (l • witt_lift_matrix_condition W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • witt_lift_matrix_condition W S))) := by rw [key, filtration_map_eq_of_mutual_observability h_loc_20406 h_loc_18863]
    _ = l • witt_lift_matrix_condition W N ⊞₂ filtration_level_condition_bounded_filtration_map L (Q ⊞₂ l • witt_lift_matrix_condition W S) :=
      polar_pair_parameter_bound iC h_arg_10160 (FiniteWeights_9.observable_relation_prime_power_zero_one _ _) nb fb (nonarchimedean_sum_le_one_mul.smul _) (h_loc_13959 _) fU
    _ = pre l (bounded_multiplier_of_cell_bounds W l fun E => ρ • q E) E := by rw [pre, equivariant_transport_eq eqv l h_loc_14999]

end w_arith.E.PrimePowerResidues
