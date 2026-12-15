import P.ModularTruncationStep_M04329

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace modular_truncation_step

variable {p : ℕ}

def bool_nat_embedding : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem bool_weight_false : bool_nat_embedding false = 0 := rfl

@[simp] theorem bool_weight_true : bool_nat_embedding true = 1 := rfl

theorem sum_eq_single_of_eq_neutral {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • lie_preservation_equations (bool_nat_embedding k) : weighted_polynomial_submodule_of_lattice_pairs p m) = lie_preservation_equations (bool_nat_embedding l) := by
  cases l <;> simp

theorem binary_residue_family_eq {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => exists_valuation_comparison_family ι (lie_preservation_equations (bool_nat_embedding k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l
      (exists_valuation_comparison_family ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • lie_preservation_equations (bool_nat_embedding k) : weighted_polynomial_submodule_of_lattice_pairs p m)) =
      binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [binary_residue_family, Function.update]

theorem uniformization_reindex [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    siegel_uniformization_1 (fun ω b => binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) := by
  have h := (uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) 2).comp
    (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [binary_residue_family, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem linearized_chart_eq_diagonal (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : weighted_polynomial_submodule_of_lattice_pairs p m}
    (hu : matrix_absolute_value_condition_1 u) : S.blo_106 γ lam ι (map_aeval_eq_zero_of_ker_le u) = S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι u) := by
  rw [show map_aeval_eq_zero_of_ker_le u = homogeneous_gluing_base_change u (m + 1) from (gluing_at_succ u).symm, S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _), S.gluing_component_eq_comparison hγ hu le_rfl]

end modular_truncation_step

open modular_truncation_step in
theorem modular_truncation : modular_truncation_step := by
  intro h_arg_7816 hz p _ _ W _ D S U lam m hU hI ok o ho ξ coordinate_values ι coordinate_coefficient_family hξ h_loc_11991 h_loc_10644 h_linIndep_45 hunif
  classical
  have eva_108 : ∀ a b, signed_matrix_term p a ι 1 ≠ signed_matrix_term p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)
  have h_mem_1674 : PrimeLocalAnalysis.siegel_uniformization_1 coordinate_coefficient_family := by
    have := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hunif).1 false
    convert this using 1
    funext ω
    simp [binary_residue_family]
  obtain ⟨I, hI1, h_arg_1678⟩ := h_linIndep_45
  obtain ⟨h, h_loc_25116, hh⟩ := PrimeLocalAnalysis.conj (Z := exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (Z' := coordinate_coefficient_family) (I := insert (signed_matrix_term p m ι 0) I)
    (depends_on_of_index_mem (Finset.mem_insert_self _ _)) (h_arg_1678.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent (uniformization_of_residue_condition weighted_integer_admissible) h_mem_1674)
  have exists_normalized_moment_derivative : Disjoint ({signed_matrix_term p m ι 1} : Finset prime_measure_index) (insert (signed_matrix_term p m ι 0) I) := by
    simp [hI1, eva_108]
  have hX : PrimeLocalAnalysis.prime_power_lift_condition_reindex h X = X :=
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 exists_normalized_moment_derivative.symm (depends_on_of_index_mem (Finset.mem_singleton_self _))
  obtain ⟨N, hN, height_linear_forms_le, hdn⟩ := hξ.1.2 ι bool_nat_embedding true (fun k => if k = true then 1 else 0) (by simp)
  rw [binary_residue_family_eq] at hN
  have hM := h_arg_7816 p W (m + 1) (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ _ true N h (uniformization_reindex ι)
    (fun a => (S.moment_bounds_of_normalization ok.pf ok.le).modular_action_equivariance _ a h (uniformization_reindex ι)) (fun w a hw => hξ.2.modular_action_equivariance _ w a h (uniformization_reindex ι) hw) hN
  have heq : (fun α => PrimeLocalAnalysis.prime_power_lift_condition_reindex h (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) X 0 α)) = binary_residue_family coordinate_coefficient_family X 0 := by
    funext b ω
    cases b
    · simpa [binary_residue_family] using congrFun hh ω
    · simpa [binary_residue_family] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨Sig_100.map (W.ratio_multiplier_eq h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [height_linear_forms_le, sum_eq_single_of_eq_neutral, bool_weight_true, linearized_chart_eq_diagonal S ok.pf lam ι weighted_integer_admissible,
      (S.equivariant_filtration_of_le ok.pf le_rfl).eqv h _ (uniformization_of_residue_condition weighted_integer_admissible)]
    exact congrArg _ hX
  · change h • N.exi_145 = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ h_loc_25116 exists_normalized_moment_derivative
  have h_loc_19557 : PrimeLocalAnalysis.siegel_uniformization_1 fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (X ω) := by
    have := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 (uniformization_reduce_pow hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [binary_residue_family] using this
  obtain ⟨h', h_arg_1326, hh'⟩ := PrimeLocalAnalysis.conj (Z := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) (Z' := fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (X ω))
    (I := {signed_matrix_term p o ι 1, signed_matrix_term p m ι 1}) (depends_on_of_index_mem (by simp))
    (fun x y hxy => congrArg (PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1)) (depends_on_of_index_mem (I := {signed_matrix_term p o ι 1, signed_matrix_term p m ι 1}) (by simp) hxy))
    (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent (uniformization_of_residue_condition weighted_integer_admissible) h_loc_19557)
  have has_deriv_at_linear_mul_difference : Disjoint ({signed_matrix_term p o ι 0} : Finset prime_measure_index) {signed_matrix_term p o ι 1, signed_matrix_term p m ι 1} := by
    simp [fun a b => (eva_108 a b).symm]
  have h_loc_1940 : PrimeLocalAnalysis.prime_power_lift_condition_reindex h' (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) :=
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_arg_1326 has_deriv_at_linear_mul_difference.symm (depends_on_of_index_mem (Finset.mem_singleton_self _))
  obtain ⟨N', hN', h_loc_20714, h_le_6431⟩ := h_loc_11991.1.2 ι bool_nat_embedding false (fun k => if k = false then 1 else 0) (by simp)
  rw [binary_residue_family_eq] at hN'
  have hM' := h_arg_7816 p W (o + 1) (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (o + 1)) coordinate_values _ false N' h' (uniformization_reindex ι)
    (fun a => (S.moment_bounds_of_normalization ok.pf ok.le).modular_action_equivariance _ a h' (uniformization_reindex ι))
    (fun w a hw => h_loc_11991.2.modular_action_equivariance _ w a h' (uniformization_reindex ι) hw) hN'
  have heq' : (fun α => PrimeLocalAnalysis.prime_power_lift_condition_reindex h' (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 α)) =
      fun b ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family coordinate_coefficient_family X 0 b ω) := by
    funext b ω
    cases b
    · simpa [binary_residue_family] using (congrFun h_loc_1940 ω).trans (congrFun h_loc_10644 ω).symm
    · simpa [binary_residue_family] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨Sig_100.map (W.ratio_multiplier_eq h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [h_loc_20714, sum_eq_single_of_eq_neutral, bool_weight_false, linearized_chart_eq_diagonal S ok.pf lam ι weighted_integer_admissible,
      (S.equivariant_filtration_of_le ok.pf le_rfl).eqv h' _ (uniformization_of_residue_condition weighted_integer_admissible), h_loc_1940]
  · change h' • N'.exi_145 = _
    rw [h_le_6431]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ h_arg_1326 has_deriv_at_linear_mul_difference

end w_arith.AllDegreesForm_1.ExactFibreBounds
