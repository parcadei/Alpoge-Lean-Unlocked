import P.AdmissiblePairOfWeightNonpos_M74285

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

private theorem equivariant_assignment_up {x : ReductionCompatible W j} (hx : EquivariantFiltrationAssignment x) : EquivariantFiltrationAssignment (x.up (j + 1)) :=
  ⟨hx.eqv.comp (residue_map_of_le (Nat.le_succ j)), fun _ hE =>
      hx.preserved_under_nonneg_shift _ (hE.comp (residue_map_of_le (Nat.le_succ j)))⟩

private theorem reduction_succ_eq_pre (x : ReductionCompatible W j) : reduction_compatible_succ x = pre 1 x := funext fun L => by simp [reduction_compatible_succ, pre]

private theorem reduction_succ_up_1 (x : ReductionCompatible W j) : (reduction_compatible_succ x).up (j + 1 + 1) = reduction_compatible_succ (x.up (j + 1)) :=
  funext fun L => by
  have low : admissible_ray_of_local_bounds p 0 ∘ dist_le_of_rare_residue_error p (j + 1) ∘ L = admissible_ray_of_local_bounds p 0 ∘ L :=
      funext fun ω => ray_truncate_of_lt (by omega) (by omega) _
  have high : reduce_prime_power p j ∘ dist_le_of_rare_residue_error p (j + 1) ∘ L = dist_le_of_rare_residue_error p j ∘ reduce_prime_power p (j + 1) ∘ L :=
    funext fun ω => (PrimeAverages.reduce_prime_power_succ (Nat.le_succ j) _).symm
  simp only [ReductionCompatible.up, reduction_compatible_succ, low, high]

theorem prime_residue_condition_of_prime_bounds (h_arg_8479 : prime_lifting_condition) (h_loc_3425 : modular_prime_condition_7) :
    prime_residue_condition_64 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨mem_succ_of_bounded_iteration, h_loc_22008, quadratic_forms_eq_sum_embeddings⟩, ⟨lx, h_arg_805, lq⟩, split⟩ := h
  have one : ∀ {k} {y : ReductionCompatible W k}, Le y (witt_lift_matrix_condition W) → Le y fun E => (1 : ℝ≥0) • witt_lift_matrix_condition W E := fun hy => by
    simpa using hy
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
  have all : siegel_uniformization_1 (exi_114 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂))
      (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂))) :=
    (PrimeAverages.uniform_comp_bijective hA ((bijective_residue_digit_split (j + 1)).prodMap
        (bijective_residue_digit_split (j + 1)))).comp
      (uniform_fibers_of_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := uniform_pair_iff.1 all
  have h_loc_19273 : Indep (exi_114 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂))
      (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂))) Z :=
    hi.mono (PrimeAverages.observable_relation_comp_1 (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((admissible_ray_of_local_bounds p 0 a.1, admissible_ray_of_local_bounds p 0 a.2), (reduce_prime_power p (j + 1) a.1, reduce_prime_power p (j + 1) a.2)))
          (exi_114 A₁ A₂)) fun _ _ e => e
  have h_loc_11407 := indep_coordinate_complement hNB h_loc_19273
  have h_mem_481 := ModularMeasure_3.indep_of_observable_left h_loc_19273 (ModularMeasure_3.coordinate_pair_relation _ _)
  have h_loc_17470 : observable_relation (reduce_prime_power p (j + 1) ∘ A₁) (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_loc_25225 : observable_relation (reduce_prime_power p (j + 1) ∘ A₂) (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_loc_16617 : ∀ (y : ReductionCompatible W (j + 1)), EquivariantFiltrationAssignment y → ∀ s : ℤ,
      bou_100 (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z)
              (y (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hB s)).1).mono (observable_relation_glue h_loc_17470 h_loc_25225 s)
  have h_loc_16954 := (nu.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 hB).2.1).mono h_loc_25225
  have exists_cartan_fixed_pointwise : ∀ v, bou_100 (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (ModularMeasure_3.coordinate_pair_relation _ _)
  have h_loc_710 : ∀ v : Fin 3, bou_100 (exi_114 (exi_114 (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂)) Z)
      ((l • x (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1)
          (reduce_prime_power p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => exists_uniform_witt_bound_1 (exists_uniform_witt_bound_1 (bounded_and_zero_smul (h_loc_16617 x mem_succ_of_bounded_iteration _) l) (bounded_and_zero_smul h_loc_16954 l)) (exists_cartan_fixed_pointwise v)
  have label : ∀ v : Fin 3, (l • reduction_compatible_succ x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (reduction_compatible_succ x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) ⊞₂
        ((l • x (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1)
            (reduce_prime_power p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [reduction_succ_up_1, reduction_succ_eq_pre, reduction_succ_eq_pre, ← smul_metric_cone_box, h_arg_8479 mem_succ_of_bounded_iteration (one lx) nu A₁ A₂ hA,
        one_smul, smul_metric_cone_box, smul_metric_cone_box]
    exact (indep_dist_and_assoc h_loc_11407 ((mem_polar_cone_of_local hN.1).smul l) (bounded_and_zero_smul (bounded_parameter_set_of_loc hN.1) l)
      (exists_uniform_witt_bound_1 (bounded_and_zero_smul (h_loc_16617 x mem_succ_of_bounded_iteration _) l) (bounded_and_zero_smul h_loc_16954 l)) (exists_cartan_fixed_pointwise v)).2.symm
  have h_loc_22064 : (weighted_triple_value θ fun v => (l • reduction_compatible_succ x (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (reduction_compatible_succ x').up (j + 1 + 1) A₂)
      ⊞₂ c v) =
      R • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) ⊞₂ weighted_triple_value θ fun v =>
        (l • x (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) (polynomial_bound_by_sixth_power v)) ⊞₂ l • x'.up (j + 1)
            (reduce_prime_power p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have com_108 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [weighted_triple_value, independent_parameter_bound_1 (int_cast_injective_of_seven_le hp) hN h_loc_11407 h_loc_710 l 6, Nat.cast_ofNat,
      scaled_projection_difference hN h_loc_11407 (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) h_loc_710 6) weight, com_108]
  have h_loc_23367 : (pre R q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ R • (reduction_compatible_succ x').up (j + 1 + 1) A₂) ⊞₂ weighted_triple_value θ c =
      R • witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ A₁) (admissible_ray_of_local_bounds p 0 ∘ A₂)) ⊞₂
        ((q (homogeneous_gluing_base_change (reduce_prime_power p (j + 1) ∘ A₁) (reduce_prime_power p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1)
            (reduce_prime_power p (j + 1) ∘ A₂)) ⊞₂ weighted_triple_value θ c) := by
    have ideal_height_bound_of_extension : R • reduction_compatible_succ (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [reduction_compatible_succ, pre, smul_metric_cone_box]
    rw [reduction_succ_up_1, ideal_height_bound_of_extension, h_arg_8479 quadratic_forms_eq_sum_embeddings lq (PrimeIndexedMeasures.equivariant_filtration_smul_1 nu R) A₁ A₂ hA 6]
    exact (indep_dist_and_assoc h_loc_11407 ((mem_polar_cone_of_local hN.1).smul R) (bounded_and_zero_smul (bounded_parameter_set_of_loc hN.1) R)
      (exists_uniform_witt_bound_1 (h_loc_16617 q quadratic_forms_eq_sum_embeddings 6) (bounded_and_zero_smul h_loc_16954 R)) (bounded_parameter_combination hp h_loc_11407.2.1 exists_cartan_fixed_pointwise θ)).2.symm
  rw [h_loc_22064, h_loc_23367]
  exact (pow_le_pow_left₀ dist_nonneg (ModularMeasures.uniform_pair_bounded_comparison _ _ _) 2).trans
      (split _ _ Z c hB h_mem_481 hc)

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

private theorem uniformization_comp_equiv {α β : Type} [Fintype α] [Fintype β] {V : characteristic_locus → α} (h : siegel_uniformization_1 V)
    (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : siegel_uniformization_1 fun ω => f (V ω) :=
  PrimeAverages.uniform_comp_bijective h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem bounded_parameter_reassociate {Γ Δ : Type} {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]
    {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hy : bou_100 Z' y)
    (hy' : bou_100 Z' y') :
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
  have hA : siegel_uniformization_1 (exi_114 N (exi_114 N' (exi_114 L' S))) :=
      uniformization_comp_equiv four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : siegel_uniformization_1 (exi_114 N' (exi_114 N (exi_114 S L'))) :=
      uniformization_comp_equiv four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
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
      rw [hF', ← smul_metric_cone_box, ← smul_metric_cone_box, ← smul_metric_cone_box,
          ← (independent_sum_and_orthogonality (h_loc_21523.symm.mono h_loc_19584 (FiniteWeights_9.random_variable_relation_refl _))).1,
        valuation_matrix_eq_of_same_fibers h_loc_12635 h_loc_24775, (independent_sum_and_orthogonality h_loc_12939).1,
            (independent_sum_and_orthogonality (iB'.mono (FiniteWeights_9.random_variable_relation_refl _) (FiniteWeights_9.observable_relation_prime_power_zero_one _ _))).1]
    have o₁ : observable_relation S (exi_114 N' (exi_114 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : observable_relation N' (exi_114 N' (exi_114 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have residue_measure_scale : observable_relation L' (exi_114 N' (exi_114 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_loc_11013 : bou_100 (exi_114 N' (exi_114 L' S)) (l • witt_lift_matrix_condition W S ⊞₂ l • a) :=
        (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (trace_mul_nilpotent_eq_zero.mono o₁) _ ((h_loc_13959 l).mono o₂)
    have h_loc_5802 : bou_100 (exi_114 N' (exi_114 L' S)) (Q ⊞₂ s • a) :=
        (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (jet_eval.mono residue_measure_scale) _ ((h_loc_13959 s).mono o₂)
    have prod := (polar_cone_of_indep h_loc_20611 (nonarchimedean_sum_le_one_mul.smul l) (nonarchimedean_sum_le_one_mul.smul s) (by rw [smul_add_smul_same]; exact nonarchimedean_sum_le_one_mul.smul _)
        (h_loc_13959 l) (h_loc_13959 s)
      (trace_mul_nilpotent_eq_zero.mono (FiniteWeights_9.coordinate_pair_relation _ _)) (jet_eval.mono (FiniteWeights_9.observable_relation_prime_power_zero_one _ _))).2.2
    rw [pre, smul_metric_cone_box, smul_smul, binary_sum_comm _ Q, ← hs, ← ContinuousWeights.add_smul_same_direction,
      binary_sum_comm (Q ⊞₂ s • a ⊞₂ l • a) F', binary_sum_comm (Q ⊞₂ s • a) (l • a),
      ← bounded_parameter_reassociate h_loc_21523 h_loc_20774 arithmetic_parameter_bound_3 ((h_loc_13959 l).mono h_loc_19584) valuation_cutoff_1, binary_sum_comm F' (l • a), split,
      bounded_parameter_reassociate iA nb fb (trace_mul_nilpotent_eq_zero.mono o₁) ((h_loc_13959 l).mono o₂), bounded_parameter_reassociate iA nb fb h_loc_11013 h_loc_5802,
          binary_sum_comm (l • witt_lift_matrix_condition W S) (l • a),
      binary_sum_comm Q (s • a), prod, smul_add_smul_same, add_comm l s, binary_sum_comm (l • witt_lift_matrix_condition W S) Q]

  have fU : bou_100 (exi_114 L L') (Q ⊞₂ l • witt_lift_matrix_condition W S) :=
      (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (jet_eval.mono (FiniteWeights_9.coordinate_pair_relation _ _)) _
    (trace_mul_nilpotent_eq_zero.mono fun _ _ e => by simp only [exi_114, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_loc_20406 : observable_relation E (exi_114 N L) := fun _ _ e => (bijective_residue_digit_split j).1 e
  have h_loc_18863 : observable_relation (exi_114 N L) E := fun _ _ e => by simp only [exi_114, N, L, Function.comp, e]
  calc bounded_multiplier_of_cell_bounds W l (fun E => ρ • pre R q E) E = filtration_level_condition_bounded_filtration_map E (ρ • pre R q E' ⊞₂ F') := equivariant_transport_eq h_loc_153 l u
    _ = filtration_level_condition_bounded_filtration_map (exi_114 N L) (l • witt_lift_matrix_condition W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • witt_lift_matrix_condition W S))) := by
      rw [key, filtration_map_eq_of_mutual_observability h_loc_20406 h_loc_18863]
    _ = l • witt_lift_matrix_condition W N ⊞₂ filtration_level_condition_bounded_filtration_map L (Q ⊞₂ l • witt_lift_matrix_condition W S) :=
      polar_pair_parameter_bound iC h_arg_10160 (FiniteWeights_9.observable_relation_prime_power_zero_one _ _) nb fb (nonarchimedean_sum_le_one_mul.smul _) (h_loc_13959 _) fU
    _ = pre l (bounded_multiplier_of_cell_bounds W l fun E => ρ • q E) E := by rw [pre, equivariant_transport_eq eqv l h_loc_14999]

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

private theorem uniform_independent_residue_digits {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    siegel_uniformization_1 (admissible_ray_of_local_bounds p 0 ∘ L) ∧ siegel_uniformization_1 (reduce_prime_power p j ∘ L) ∧ Indep (admissible_ray_of_local_bounds p 0 ∘ L) (reduce_prime_power p j ∘ L) :=
  uniform_pair_iff.1 (PrimeAverages.uniform_comp_bijective hL (bijective_residue_digit_split j))

private theorem valuation_matrix_reduction_split {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    witt_lift_matrix_condition W L = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (reduce_prime_power p j ∘ L) := by
  rw [← (independent_sum_and_orthogonality (uniform_independent_residue_digits hL).2.2).1]
  exact valuation_matrix_eq_of_same_fibers (fun _ _ e => (bijective_residue_digit_split j).1 e) fun _ _ e => by
    simp only [exi_114, Function.comp, e]

private theorem valuation_matrix_diagonal {D : CommonMeasureFamily W} {η l : ℝ} (L : FiltrationBreakpoints D η l) :
    ∀ j (E : characteristic_locus → ZMod (p ^ j)), siegel_uniformization_1 E → compare_local_measure_profiles L j j E = witt_lift_matrix_condition W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show compare_local_measure_profiles L 0 0 = L.G 0 from rfl, L.zero]
    exact ((valuation_matrix_eq_of_same_fibers (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans
        (valuation_matrix_const ())).symm
  | j + 1, E, hE => by
    rw [valuation_matrix_reduction_split hE, ← valuation_matrix_diagonal L j _ (uniform_independent_residue_digits hE).2.1]
    rfl

theorem compare_local_measure_profiles_same_level : modular_vertex_condition := by
  intro p _ _ W _ j l η D L E hE
  exact valuation_matrix_diagonal L j E hE

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace prime_reduction_compatibility
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} [Fintype Γ]

theorem equivariant_of_eq {x y : (characteristic_locus → Γ) → W.M.F} (h : ∀ E, siegel_uniformization_1 E → x E = y E) (hy : EquivariantFiltrationAssignment y) : EquivariantFiltrationAssignment x where
  eqv g E hE := by rw [h E hE, h _ (hE.prime_power_lift_condition_reindex g), hy.eqv g E hE]
  preserved_under_nonneg_shift E hE := h E hE ▸ hy.preserved_under_nonneg_shift E hE

theorem le_congr_on_uniformizations_1 [AddCommGroup Γ] {x y z : (characteristic_locus → Γ) → W.M.F} (h : ∀ E, siegel_uniformization_1 E → x E = y E)
    (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show siegel_uniformization_1 fun ω => E ω + E' ω from (hE.siegel_uniformization_add_right_function id).exists_level_three_translate), h E hE.exists_level_three_translate,
                      hy E E' hE]

theorem equivariant_filtration_smul_1 {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (c : ℝ≥0) : EquivariantFiltrationAssignment fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  preserved_under_nonneg_shift E hE := (hx.preserved_under_nonneg_shift E hE).smul c

theorem pre_one {j : ℕ} (x : ReductionCompatible W j) : pre 1 x = reduction_compatible_succ x :=
  funext fun L => by simp only [pre, reduction_compatible_succ, one_smul]

theorem pre_smul_eq_smul_succ {j : ℕ} (c : ℝ≥0) (x : ReductionCompatible W j) : pre c (fun E => c • x E) = fun E => c • reduction_compatible_succ x E :=
  funext fun L => by simp only [pre, reduction_compatible_succ, MetricCone.smul_metric_cone_box]

theorem compare_succ_succ {D : CommonMeasureFamily W} {η l : ℝ} (L : FiltrationBreakpoints D η l) (i j : ℕ) :
    compare_local_measure_profiles L (i + 1) (j + 1) = reduction_compatible_succ (compare_local_measure_profiles L i j) := by
  simp only [compare_local_measure_profiles]

theorem galois_estimate_of_dense_family [NeZero p] [W.IsDense] (h_loc_3425 : modular_prime_condition_7) {D : CommonMeasureFamily W} {η l : ℝ}
    (to_homogeneous_elimination_data : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    (L : FiltrationBreakpoints D η l) : ∀ i j, EquivariantFiltrationAssignment (compare_local_measure_profiles L i j) ∧ Le (compare_local_measure_profiles L i j) (witt_lift_matrix_condition W)
  | 0, j => ⟨(L.good j).equivariant_filtration_assignment_of_approx, (L.good j).indicator_transform_le_smul to_homogeneous_elimination_data⟩
  | i + 1, 0 => ⟨(L.good 0).equivariant_filtration_assignment_of_approx, (L.good 0).indicator_transform_le_smul to_homogeneous_elimination_data⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := galois_estimate_of_dense_family h_loc_3425 to_homogeneous_elimination_data L i j
    have h := h_loc_3425 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre_one, one_smul] at h
    rw [compare_succ_succ]
    exact ⟨h.1, h.2.1⟩

end prime_reduction_compatibility

open prime_reduction_compatibility in
theorem prime_reduction_of_residue (h_arg_7878 : prime_reduction_bound) (h_loc_3425 : modular_prime_condition_7)
    (h_arg_7883 : prime_residue_condition_64) (h_arg_4073 : modular_residue_condition) : prime_reduction_compatibility := by
  intro p _ _ W _ n i j l ρ t J η D L hN to_homogeneous_elimination_data hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, h_arg_7878 L hN to_homogeneous_elimination_data hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (nonnegative_scale_3 η l) q, h_arg_7883 hN.place_mul_norm_pow_le_one hN.sum hq, ?_⟩
    have eq := h_arg_4073 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.equivariant_filtration_assignment_of_approx.2.2
    have hu := galois_estimate_of_dense_family h_loc_3425 to_homogeneous_elimination_data L i (j + 1)
    have h := h_loc_3425 hm (relation_coordinate_estimate (hq.equivariant_filtration_assignment_of_approx.2.2.eqv.smul ρ) l)
    refine ⟨equivariant_of_eq eq h.1, le_congr_on_uniformizations_1 eq ?_⟩
    have := h.2.2 _ (equivariant_filtration_smul_1 hu.1 l) hle
    rwa [pre_smul_eq_smul_succ] at this

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace exists_residue_approximation_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Q : ℕ} {Δ : Type}

theorem observable_reindex_eq {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (int_109 : Loc Z) (ha : bou_100 Z a)
    {V : characteristic_locus → ℤ} (hV : Loc V) {g : residue_coordinate_space} (hg : prime_power_lift_condition_reindex g Z = Z) :
    g • scaled_integer_observable Z x a l V = scaled_integer_observable Z x a l (prime_power_lift_condition_reindex g V) := by
  have loc : Loc (valuation_of_directional_difference (x ∘ Z) V) := (int_109.exi_114 hV).smooth_curve_pair_function fun ω ω' h => by
    simp only [exi_114, valuation_of_directional_difference, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [scaled_integer_observable, scaled_integer_observable, smul_bounded_filtration_map, smul_box_add, ha g hg, smul_comm, smul_local_observable g loc]
  have move : prime_power_lift_condition_reindex g (valuation_of_directional_difference (x ∘ Z) V) = valuation_of_directional_difference (x ∘ prime_power_lift_condition_reindex g Z) (prime_power_lift_condition_reindex g V) := rfl
  rw [move, hg]

end exists_residue_approximation_2

open exists_residue_approximation_2 in
theorem residue_approximation_exists : exists_residue_approximation_2 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) hs.loc
  have h_loc_4578 : bou_100 E₀ (scaled_integer_observable Z x a l (exists_uniform_adjoint_residual_bound E₀)) :=
    (bounded_filtration_map_mem (exists_uniform_adjoint_residual_bound E₀) _).mono fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, h]
  obtain ⟨eqv, -⟩ := equivariant_extension_spec h₀ h_loc_4578
  refine ⟨transport_along_observable E₀ (scaled_integer_observable Z x a l (exists_uniform_adjoint_residual_bound E₀)), eqv, fun E hE h_loc_17204 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.exi_114 i₀.2.1) (h_loc_17204.1.exi_114 h_loc_17204.2.1)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep i₀ h_loc_17204 (FiniteMeasureModels.uniformizations_equivalent h₀ hE) fun _ => rfl)
  have pow_mul_pow_mem : prime_power_lift_condition_reindex g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have coordinate_directional_data : prime_power_lift_condition_reindex g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← pow_mul_pow_mem, residue_reindex_eq_smul h_loc_4578, observable_reindex_eq l hs.loc hs.fix
      (i₀.1.smooth_curve_pair_function fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, h]) coordinate_directional_data]
  rfl

end w_arith.E.PrimePowerResidues

end

end
