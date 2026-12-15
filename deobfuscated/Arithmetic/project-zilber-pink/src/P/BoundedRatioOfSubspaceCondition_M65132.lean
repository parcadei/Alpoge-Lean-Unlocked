module

public import P.LargeParameterBoundAdd_M25209

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100 Fin_101

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} [Fintype ι]

section Normal

variable {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem integral_sq_standard_gaussian : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    variance_fun_id_gaussianReal (μ := 0) (v := 1)

private theorem linear_fraction_coefficient_bound (α β : ℝ) : ∫ z, (α * z.1 + β * z.2) ^ 2 ∂γ₂ = α ^ 2 + β ^ 2 := by
  have ite_101 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have ist_101 : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have c : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have e : (fun z : ℝ × ℝ => (α * z.1 + β * z.2) ^ 2) = fun z =>
      α ^ 2 * (z.1 ^ 2 * 1) + (2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) := by
    funext z; ring
  have j : Integrable (fun z : ℝ × ℝ => 2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) γ₂ :=
    ((ist_101.mul_prod ist_101).const_mul _).add ((c.mul_prod ite_101).const_mul _)
  rw [e, integral_add ((ite_101.mul_prod c).const_mul _) j,
    integral_add ((ist_101.mul_prod ist_101).const_mul _) ((c.mul_prod ite_101).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t),
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ 2), integral_sq_standard_gaussian,
    integral_id_gaussianReal]
  simp

theorem val_inf_eq_mul_of_orthogonal (h : ∀ a b, val (x.step a ⊓ y.step b) = local_factor p q r a b)
    (h0 : matrix_family_bilinear_form x y = 0) (a b : ℝ) :
    val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun z => (p * z.1, q * z.1 + r * z.2)
  have : IsProbabilityMeasure (γ₂.map T) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hm : ∀ s, MeasurableSet s → (γ₂.map T).real s = γ₂.real (T ⁻¹' s) := fun s hs => by
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) hs]
  have hl : Mri_100.theta_add_two_smul x y = γ₂.map T := Mri_100.joint_measure_eq_of_upper_rectangles x y fun a b => by
    rw [h, local_factor, hm _ (measurableSet_Ici.prod measurableSet_Ici)]; rfl
  have hpq : p * q = 0 := by
    have e1 : isi_100 x ^ 2 = p ^ 2 := by
      rw [Mri_100.norm_sq_eq_integral_sq, ← Mri_100.map_fst_joint_measure x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      simpa [T] using linear_fraction_coefficient_bound p 0
    have e2 : isi_100 y ^ 2 = q ^ 2 + r ^ 2 := by
      rw [Mri_100.norm_sq_eq_integral_sq, ← Mri_100.coupling_snd_marginal x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      exact linear_fraction_coefficient_bound q r
    have spe_100 : dist x y ^ 2 = (p - q) ^ 2 + r ^ 2 := by
      rw [Mri_100.frame_dist_sq_eq_integral, hl, integral_map (by fun_prop) (by fun_prop)]
      convert linear_fraction_coefficient_bound (p - q) (-r) using 2
      · funext z; simp only [T]; ring
      · ring
    have := h0; rw [matrix_family_bilinear_form, e1, e2, spe_100] at this; linarith
  rw [← Mri_100.real_ici_prod_univ x y a, ← Mri_100.measure_univ_prod_ici x y b, ← Mri_100.measure_upper_rectangle_eq_inf, hl,
    hm _ (measurableSet_Ici.prod measurableSet_Ici),
    hm _ (measurableSet_Ici.prod MeasurableSet.univ),
    hm _ (MeasurableSet.univ.prod measurableSet_Ici)]
  rcases mul_eq_zero.1 hpq with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [T, Set.preimage, ha]
  · have e : ∀ (s t : Set ℝ),
        T ⁻¹' (s ×ˢ t) = ((fun u => p * u) ⁻¹' s) ×ˢ ((fun u => r * u) ⁻¹' t) :=
      fun s t => by ext z; simp [T]
    simp only [e, Set.preimage_univ, Measure.real, Measure.prod_prod, measure_univ,
      ENNReal.toReal_mul, mul_one, one_mul]

end Normal

private theorem exists_move_between_index_sets {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (h : residue_index_sets_compatible g I I') :
    (exists_integral_tuple_of_valuation_bound I).move g.1 = exists_integral_tuple_of_valuation_bound I' ∧ (exists_common_exceptional_integer I).move g.1 = exists_common_exceptional_integer I' := by
  obtain ⟨τ, hg, hinv, h_loc_2541, -⟩ := h
  have key : ∀ n, n ∈ I ↔ permute_prime_index τ n ∈ I' := fun n => by
    rw [← h_loc_2541, Finset.mem_image]
    refine ⟨fun hn => ⟨n, hn, rfl⟩, fun ⟨m, hm, e⟩ => ?_⟩
    have := congrArg (permute_prime_index τ) e
    rw [hinv, hinv] at this
    exact this ▸ hm
  have group_action_of_lie_data : ∀ {J : Finset prime_measure_index} {ω ω' : characteristic_locus}, exists_integral_tuple_of_valuation_bound J ω ω' ↔ ∀ n ∈ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  have mul_vec_mem_ideal_1 : ∀ {J : Finset prime_measure_index} {ω ω' : characteristic_locus}, exists_common_exceptional_integer J ω ω' ↔ ∀ n ∉ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  refine ⟨?_, ?_⟩ <;> ext a b
  · change exists_integral_tuple_of_valuation_bound I (g.1.symm a) (g.1.symm b) ↔ exists_integral_tuple_of_valuation_bound I' a b
    rw [group_action_of_lie_data, group_action_of_lie_data, hg]
    simp only [FiniteMeasureModels.coordinate_perm_symm_apply]
    exact ⟨fun H m hm => hinv m ▸ H (permute_prime_index τ m) ((key _).2 (by rwa [hinv])),
      fun H n hn => H _ ((key n).1 hn)⟩
  · change exists_common_exceptional_integer I (g.1.symm a) (g.1.symm b) ↔ exists_common_exceptional_integer I' a b
    rw [mul_vec_mem_ideal_1, mul_vec_mem_ideal_1, hg]
    simp only [FiniteMeasureModels.coordinate_perm_symm_apply]
    exact ⟨fun H m hm =>
      hinv m ▸ H (permute_prime_index τ m) fun h => hm (by simpa [hinv] using (key _).1 h),
      fun H n hn => H _ fun h => hn ((key n).2 h)⟩

theorem filtration_step_product_estimate {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') (a b : ℝ) :
    eta_100 ((W.F x).step a ⊓ (W.F x').step b) = eta_100 ((W.F x).step a) * eta_100 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact val_inf_eq_mul_of_orthogonal (L := W.M.Sub Unit) hn (W.pairing_eq_zero_of_disjoint_support h h' hd) a b

theorem exists_disjoint_filtration_intervals {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) :
    ∃ (g : ℕ → residue_coordinate_space) (J : ℕ → Finset prime_measure_index), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).FiniteLeftContinuousFiltration (J i) := by
  obtain ⟨σ, J, hc, -⟩ := exists_flat_measure_of_even_prime_power (Finset.disjoint_empty_left I) ∅
  exact ⟨σ, J, hc.disjoint_span_image_1, fun i =>
    h.move (exists_move_between_index_sets (hc.exists_coordinate_basis_extension i)).1 (exists_move_between_index_sets (hc.exists_coordinate_basis_extension i)).2⟩

theorem disjoint_biunion_range_next {J : ℕ → Finset prime_measure_index} (h : Pairwise fun i j => Disjoint (J i) (J j))
    (N : ℕ) : Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.mp hi).ne

theorem polar_of_residue_model {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : mem_polar_cone_1 (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, blo_104, hgx⟩ := exists_disjoint_filtration_intervals hI
  have homogeneous_component_mem_move : ∀ i, g i • W.F x = W.F (configuration_space.move (g i : Equiv.Perm characteristic_locus) x) :=
    fun i => W.configuration_map_equivariant (g i) ⟨I, hI⟩
  have hsum : ∀ n, ∃ y : configuration_space prime_measure_index, y.FiniteLeftContinuousFiltration ((Finset.range n).biUnion J) ∧
      PrimeLocalAnalysis.large_parameter_bound_add (fun i => g i • W.F x) n = W.F y := by
    intro n; induction n with
    | zero => exact ⟨configuration_space.exists_bounded_local_ideal_expansion, configuration_space.empty_configuration_filtration, by rw [W.map_eq_zero_of_condition]; rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (configuration_space.move (g n : Equiv.Perm characteristic_locus) x), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (disjoint_biunion_range_next blo_104 n)
      · rw [W.add _ _ _ _ hy (hgx n) (disjoint_biunion_range_next blo_104 n), ← hy', ← homogeneous_component_mem_move]; rfl
  refine mem_polar_cone_of_orthogonal_sums g fun N => ?_
  obtain ⟨y, hy, hy'⟩ := hsum N
  rw [hy', homogeneous_component_mem_move]
  exact W.pairing_eq_zero_of_disjoint_support hy (hgx N) (disjoint_biunion_range_next blo_104 N)

theorem pairing_eq_zero_of_prime_support {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) {y : W.M.F}
    (hy : finite_prime_integrable_all_steps W I y) : matrix_family_bilinear_form (W.F x) y = 0 := by
  refine pairing_eq_zero_of_prime_support_1 (polar_of_residue_model ⟨I, h⟩) (supported_of_left_continuous h) ?_ hy
  rintro U ⟨I', hd, x', b, -, hx', rfl⟩
  rw [filtration_intersection_factorization fun a => by rw [inf_comm, mul_comm]; exact filtration_step_product_estimate h hx' hd a b,
    (W.eventual_residue_invariants ⟨I, h⟩).1, mul_zero]

def subspace_function (U : W.M.Sub Unit) : W.M.F := (Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action (-eta_100 U)

private theorem product_rank_bound (U V : W.M.Sub Unit) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) (subspace_function V) = eta_100 (U ⊓ V) - eta_100 U * eta_100 V := by
  rw [subspace_function, Mri_100.pairing_translate_right, Mri_100.bilinear_residual_eq_val_inf, Mri_100.residual_total_eq_val]
  change val (U ⊓ V) + -eta_100 V * val U = val (U ⊓ V) - val U * eta_100 V; ring

theorem smul_subspace_function (g : residue_coordinate_space) (U : W.M.Sub Unit) : g • subspace_function U = subspace_function ((W.act.hom g).app Unit U) :=
  Mri_100.ext <| funext fun a => by
    simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_step, subspace_function, Mri_100.shift_step, Mri_100.single_step_apply,
      W.ratio_multiplier_eq g Unit U]
    split_ifs <;> first | rfl | exact int_102.Hom.app_top _ | exact int_102.Hom.app_bot _

theorem subspace_discrepancy_eq (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    subspace_discrepancy (subspace_function U) S = eta_100 (M := W.M) (S ⊓ U.pow ι) - eta_100 S * eta_100 U := by
  rw [subspace_function, discrepancy_scalar_action]; ring

theorem subspace_pairing_eq_sub (U : W.M.Sub Unit) (y : W.M.F) :
    matrix_family_bilinear_form (subspace_function U) y = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) y - eta_100 U * y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [subspace_function, Mri_100.pairing_translate_left]; ring

theorem pairing_eq_zero_of_independent_1 {U V : W.M.Sub Unit} (h : eta_100 (U ⊓ V) = eta_100 U * eta_100 V) :
    matrix_family_bilinear_form (subspace_function U) (subspace_function V) = 0 := by
  rw [subspace_pairing_eq_sub, product_rank_bound, h, subspace_function, Mri_100.first_moment_translate, Mri_100.residual_total_eq_val,
    show Ari_102.paired_integrals_eq_diagonal (W.M.Sub Unit) = 1 from W.mass]
  change eta_100 U * eta_100 V - eta_100 U * eta_100 V - eta_100 U * (eta_100 V + -eta_100 V * 1) = 0
  ring

theorem supported_on_variables_step {I : Finset prime_measure_index} {y : W.M.F} (h : supported_on_variables I y) (a : ℝ) :
    supported_on_variables I (subspace_function (y.step a)) := by
  intro g I' hg hd
  rw [smul_subspace_function, ← smul_step, h g I' hg hd]

theorem step_pairing_add {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (a : ℝ) {y z : W.M.F}
    (hy : finite_prime_integrable_all_steps W I y) (hz : finite_prime_integrable_all_steps W I z) :
    matrix_family_bilinear_form (subspace_function ((W.F x).step a)) (y ⊞₂ z) =
      matrix_family_bilinear_form (subspace_function ((W.F x).step a)) y + matrix_family_bilinear_form (subspace_function ((W.F x).step a)) z := by
  have hF : matrix_family_bilinear_form (W.F x) (y ⊞₂ z) = matrix_family_bilinear_form (W.F x) y + matrix_family_bilinear_form (W.F x) z := by
    rw [pairing_eq_zero_of_prime_support h ((prime_support_closed_box_cone I).1.box y hy z hz), pairing_eq_zero_of_prime_support h hy, pairing_eq_zero_of_prime_support h hz, add_zero]
  rw [subspace_pairing_eq_sub, subspace_pairing_eq_sub, subspace_pairing_eq_sub, Mri_100.filtration_sum_projection, Mri_100.residual_pairing_add hF a]; ring

variable [W.IsDense]

theorem step_mem_polar_cone {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (a : ℝ) :
    mem_polar_cone_1 (subspace_function ((W.F x).step a)) := by
  obtain ⟨g, J, blo_104, hgx⟩ := exists_disjoint_filtration_intervals h
  have hz : ∀ i, g i • subspace_function ((W.F x).step a) = subspace_function ((W.F (configuration_space.move (g i) x)).step a) :=
    fun i => by rw [smul_subspace_function, W.map_step_move (g i) x a ⟨I, h⟩]
  have off : ∀ {N i}, i ≠ N → finite_prime_integrable_all_steps W (J N) (g i • subspace_function ((W.F x).step a)) := fun hi => by
    rw [hz]
    exact supported_on_variables.exists_common_exceptional_integer (supported_on_variables_step (supported_of_finite_filtration (hgx _)) a) (blo_104 hi.symm)
  refine mem_polar_cone_of_orthogonal_sums g fun N => ?_
  rw [matrix_family_pairing_comm, hz N]
  suffices ∀ n ≤ N, matrix_family_bilinear_form (subspace_function ((W.F (configuration_space.move (g N) x)).step a))
      (PrimeLocalAnalysis.large_parameter_bound_add (fun i => g i • subspace_function ((W.F x).step a)) n) = 0 from this N le_rfl
  intro n hn
  induction n with
  | zero => exact bilinear_form_zero_right _
  | succ n ih =>
    rw [PrimeLocalAnalysis.large_parameter_bound_add, step_pairing_add (hgx N) a
      (BoxCone.large_parameter_bound_add (prime_support_closed_box_cone _).1 fun i hi => off (by omega))
      (off (by omega)), ih (by omega), hz n,
      pairing_eq_zero_of_independent_1 (filtration_step_product_estimate (hgx N) (hgx n) (blo_104 (by omega)) a a), add_zero]

theorem bounded_ratio_of_subspace_condition {I : Finset prime_measure_index} {U : W.M.Sub Unit} (hU : U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F I)
    {S : W.M.Sub ι} (hS : finite_prime_integrability_condition W I S) : eta_100 (M := W.M) (S ⊓ U.pow ι) = eta_100 S * eta_100 U := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  set X := int_102.Sub.pow ι ((W.F x).step a)
  set l := eta_100 ((W.F x).step a)
  have word : ∀ B, int_102.GeneratedSublattice (indexed_subobject_set W I) ι B → eta_100 (B ⊓ X) = eta_100 B * l := fun B hB =>
    sub_eq_zero.1 <| (subspace_discrepancy_eq _ B).symm.trans <| discrepancy_generated_eq_zero (step_mem_polar_cone hx a)
      (supported_on_variables_step (supported_of_finite_filtration hx) a) (by
        rintro V ⟨I', hd, x', b, -, hx', rfl⟩
        rw [product_rank_bound, filtration_step_product_estimate hx' hx hd.symm b a, sub_self]) hB
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |eta_100 (S ⊓ X) - eta_100 (B ⊓ X)| ≤ _ :=
    (Con_101.abs_val_sub_le_controlled_product _ _).trans (Con_101.controlled_product_inf_le_1 S B X)
  have h2 : |eta_100 S - eta_100 B| * |l| ≤ _ :=
    mul_le_mul_of_nonneg_right (Con_101.abs_val_sub_le_controlled_product S B) (abs_nonneg l)
  have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + |l|)).1 hd
  nlinarith [abs_sub (eta_100 (S ⊓ X) - eta_100 (B ⊓ X)) ((eta_100 S - eta_100 B) * l), abs_mul (eta_100 S - eta_100 B) l,
    congrArg abs (show eta_100 (S ⊓ X) - eta_100 S * l = eta_100 (S ⊓ X) - eta_100 (B ⊓ X) - (eta_100 S - eta_100 B) * l by
      rw [word B hB]; ring)]

theorem bilinear_form_eq_zero_of_support {I : Finset prime_measure_index} {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x)
    (hy : finite_prime_integrable_all_steps W I y) : matrix_family_bilinear_form x y = 0 := by
  refine pairing_eq_zero_of_prime_support_1 hN hx (fun U hU => ?_) hy
  obtain ⟨I', hd, hU⟩ := hU
  rw [filtration_intersection_factorization (fun a => ?_), polar_projection_eq_zero hN, mul_zero]
  simpa [int_102.Sub.pow_unit_1, inf_comm, mul_comm] using bounded_ratio_of_subspace_condition hU (supported_on_variables.exists_common_exceptional_integer hx hd.symm a)

end Ari_102.PrimeLocalAnalysis
