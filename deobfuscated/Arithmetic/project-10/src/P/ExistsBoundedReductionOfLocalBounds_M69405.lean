module

public import P.CompatibleProjectiveFiltrations_M90152
public import P.EnergyGapLePerturbedNormSq_M20230
public import P.UltraproductOrderHomTransfer_M96664

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMatrixActions
open MetricCone weighted_atlas_transform int_102 Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem independent_subspace_product {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    eta_100 (S ⊓ T) = eta_100 S * eta_100 T := by
  have inj : ∀ x, arithmeticAction_1 M.W (complexity_select_option K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((action_select_eq_comp _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← measure_map_of_injective _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.mem_map_reindex_iff.trans (Iff.trans ⟨?_, fun hx => ?_⟩ mem_product_iff_columns_rows.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem subspace_filtration_bound (U : M.Sub Unit) : is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : M.F) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by norm_num), Mri_100.step_eq_bot_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Mri_100.single_step_apply, h₀, h₁]

theorem symmetric_square_action_constant (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    arithmeticAction_1 M.W (binary_monomial_row (field_range_le_of_ratios_generate v) 2) (arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [matrix_action_comp_1, binary_monomial_row_mul_symmetric_power]
  cases v <;> simp [binary_map_apply_eq_sum, binary_monomial_row, projective_point_matrix, field_range_le_of_ratios_generate]

theorem symmetric_square_filtration_map {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (binary_monomial_row (field_range_le_of_ratios_generate v) 2) ≤ U) :
    X ≤ (deriv_eq_sum_of_weighted_sum fun j : Fin 2 => (Mri_100.algebraic_independent_of_adjoin_eq_top U).step ((1 : ℕ) - j)).map (symmetric_power_matrix (projective_point_matrix v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := symmetric_square_action_constant (M := M) v
  have unit := (det_symmetric_power_ne_zero (g := projective_point_matrix v) (by simp [det_projective_point_matrix]) 2).isUnit
  have e : arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix v) 2) (arithmeticAction_1 M.W (symmetric_power_matrix (projective_point_matrix v) 2)⁻¹ x) = x := by
    rw [matrix_action_comp_1, Matrix.mul_nonsing_inv _ unit, one_matrix_action]
  refine ⟨_, (mem_coordinate_product_iff _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [Mri_100.residual_filtration_step_one, Pi.smul_def, hc] using this
  · simp [Mri_100.step_eq_top_of_nonpos]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem lattice_filtration_compatibility (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (binary_monomial_row (field_range_le_of_ratios_generate v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (binary_monomial_row (field_range_le_of_ratios_generate s) 2) ≤ (finite_point_modification p N (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (Λ v)) s).step (N.card - 1) := by
  set D := projective_filtration_data N (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (Λ v)) 1
  have idx : D.exists_common_coordinate_indexing (N.card - 1) = 2 := by
    have : D.arithmetic_compatibility_of_three_comparisons = N.card := by simp [D, Data_1.arithmetic_compatibility_of_three_comparisons, projective_filtration_data]
    rw [Data_1.exists_common_coordinate_indexing, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [modification_eq_interpolant p N _ s fun v _ => subspace_filtration_bound (Λ v), filtered_interpolant, Data_1.binary_monomial_pushforward, idx, D.fiber_eq_map_binary_monomial_1 2 (one_point_factor_ne_zero s)]
  refine Sub.map_monomial_1 _ (le_trans (le_iInf fun v => ?_) (D.degree_piece_le_of_le le_rfl))
  simpa only [D, projective_filtration_data, (subspace_filtration_bound _).filtration_eq_self_of_bounded] using symmetric_square_filtration_map (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def binary_measure_subspace (M : Fin_101.{0} K) : (energy_gap_le_perturbed_norm_sq M).Sub (Fin 2) :=
  (flat (M := M.toint_102)).symm (Sub.homogeneous_gradient_estimate (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def exists_branched_fibers_and_pullback (M : Fin_101.{0} K) (s : OnePoint K) : (energy_gap_le_perturbed_norm_sq M).Sub Unit := (binary_measure_subspace M).map (binary_monomial_row (field_range_le_of_ratios_generate s) 2)

def exi_110 (s : OnePoint K) : Fin 2 → K := ![(field_range_le_of_ratios_generate s).2, (field_range_le_of_ratios_generate s).1]

theorem mem_kernel_iff_exists_scalar_vector {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (exists_branched_fibers_and_pullback M s).1 ↔ ∃ w : M.W, x = fun _ k => exi_110 s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      arithmeticAction_1 (Fin 2 → M.W) (binary_monomial_row (field_range_le_of_ratios_generate s) 2) y = fun _ k => exi_110 s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [binary_map_apply_eq_sum, binary_monomial_row, exi_110]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.mem_scalar_family_iff.1 (mem_flat_symm_iff.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, mem_flat_symm_iff.2 (Sub.mem_scalar_family_iff.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem determinant_ne_zero_of_distinct_points {s s' : OnePoint K} (h : s ≠ s') : exi_110 s 0 * exi_110 s' 1 - exi_110 s 1 * exi_110 s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [exi_110, field_range_le_of_ratios_generate, sub_eq_zero, eq_comm]

theorem distinct_fibers_inf_eq_bot {s s' : OnePoint K} (h : s ≠ s') : exists_branched_fibers_and_pullback M s ⊓ exists_branched_fibers_and_pullback M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := mem_kernel_iff_exists_scalar_vector.1 hx.1
  obtain ⟨w', e⟩ := mem_kernel_iff_exists_scalar_vector.1 hx.2
  have : (exi_110 s 0 * exi_110 s' 1 - exi_110 s 1 * exi_110 s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (exi_110 s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (determinant_ne_zero_of_distinct_points h)).1 this
  exact Sub.mem_bot_of_empty_variables.2 (funext fun _ => funext fun _ => smul_zero _)

theorem fiber_measure_eq_half (hM : M.paired_integrals_eq_diagonal = 1) (s : OnePoint K) : eta_100 (exists_branched_fibers_and_pullback M s) = 1 / 2 := by
  have e : flat (M := M.toint_102) (κ := Fin 2) (exists_branched_fibers_and_pullback M s) = Sub.homogeneous_gradient_estimate (fun q => exi_110 s q.2) ⊤ := Sub.ext fun x => by
    refine mem_right_pullback_iff.trans (mem_kernel_iff_exists_scalar_vector.trans (Iff.trans ?_ Sub.mem_scalar_family_iff.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (joint_model_multiplier_bound (exists_branched_fibers_and_pullback M s)).trans ?_
  rw [e, Sub.homogeneous_gradient_estimate, measure_map_of_injective, ← Fin_101.paired_integrals_eq_diagonal, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, exi_110 s k ≠ 0 := by cases s <;> simp [exi_110, field_range_le_of_ratios_generate]
  exact funext fun _ => by simpa [binary_map_apply_eq_sum, hk] using congrFun hx ((), k)

theorem energy_gap_preserves_normalization (hM : M.paired_integrals_eq_diagonal = 1) : (energy_gap_le_perturbed_norm_sq M).paired_integrals_eq_diagonal = 1 := by
  rw [Fin_101.paired_integrals_eq_diagonal, ← (weighted_linear_operator M).app_top, eventually_bounded_ratio_subspace, ← Fin_101.paired_integrals_eq_diagonal, hM]

theorem fiber_uniform_test_bounds (f : Module.End K M.W) (s : OnePoint K) : (exists_branched_fibers_and_pullback M s).UniformTestBounds (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_kernel_iff_exists_scalar_vector.1 hx
  exact mem_kernel_iff_exists_scalar_vector.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
