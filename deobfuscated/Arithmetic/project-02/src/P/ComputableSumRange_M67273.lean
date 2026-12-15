import P.NumberFieldCountingEstimate_M33326
import P.GroupConditionOfCoprime_M24306
import P.ExistsJointModularModel_M44130
import P.PlaneInterpolationBound_M84457
import P.TorusApproximationOfLinearMaps_M59292
import P.ExistsAnalyticInverseAdd_M67294

open ExplicitBounds_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.torsion_conjecture
namespace NumberFieldEmbeddings_1

open Matrix Module NumberField IntermediateField

private theorem exists_integral_matrix_compatibility {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (E : Matrix κ κ ℤ) :
    ∃ t, integral_matrix_compatibility_1 j E t := by
  obtain ⟨s, hs⟩ : (integral_matrix_subring j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (trace_mul_inverse_mul_transpose_mul E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (trace_mul_inverse_mul_transpose_mul E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem weighted_monomial_system_estimate {K : faltings_data} [NumberField K] (A : AbelianVariety_2 K) : abelian_variety_condition_3 A :=
    fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (number_field_ideal_finset K A).1
  obtain ⟨Ω, fac, -⟩ :=
    exists_arithmetic_period_data (finrank ℚ K + faltings_bound A) (n + finrank ℚ K + (discr K).natAbs) K A _ _
    _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.exp_parameter_spec
  obtain ⟨j, eve_101, pr⟩ := exists_flat_frame_of_orbit_approximation fac.1
  obtain ⟨t, span⟩ := exists_integral_matrix_compatibility j (-J _ ℤ)
  replace span :=
    span.mono (le_self_add
    (b := Fintype.card (Fin (8 * faltings_bound A) ⊕ Fin (8 * faltings_bound A))))
  obtain ⟨H, -, f⟩ := valuation_cover_of_finite_data
  obtain ⟨I, -, i⟩ := matrix_condition_of_stronger_condition finite_group_factorial_bound
  obtain ⟨χ, hχ⟩ := (residue_matrix_bound_1 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ complex_structure_condition F.complex d := ⟨_, Nat.factorial_pos _,
    period_subgroup_matrix_condition.graded_frame_lattice_transfer fac F.flat_graded_frame F.kernel eve_101 (IsInvariantCoveringOn.graded_frame_lattice_transfer pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, IsPolarizationOfExponent F.complex E k := ⟨_, by positivity,
    lattice_rank_condition.integral_period_pairing (fac.lattice_representation_of_kernel_condition eve_101 (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.flat_graded_frame F.kernel⟩
  obtain ⟨E', hle_121, inv⟩ :=
    i _ _ F.complex F.law χ E (d + k + Fintype.card (polynomial_map_family_condition (faltings_bound A))) le_add_self
    (dual.integral_condition_of_dvd (Nat.dvd_factorial d₀ (by omega))) (hE.integral_condition_of_dvd (Nat.dvd_factorial k₀ (by omega)))
    (arithmetic_scheme_condition_holds_3 K A e _ F χ hχ E _ hE) fun s a ha => (number_field_matrix_spec K A A e _ F F a ha).1 s
  exact ⟨_, F.uniform_bound_on_compact_flats hχ hle_121 (Nat.factorial_ne_zero _) inv⟩

private theorem computable_sum_range_3 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ →
    ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (IntegerArithmetic_1.computable_list_sum (IntegerArithmetic_1.computable_list_map_2
    (IntegerArithmetic_1.computable_list_range hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_field_bound {M : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (composite_degree_bound M C) := by
  have p : Computable matrix_size_bound_4 := by
    unfold matrix_size_bound_4
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable IdealMatrices.number_field_degree_bound := by
    unfold IdealMatrices.number_field_degree_bound
    fun_prop
  have D := d.comp (IntegerArithmetic_1.computable_pointwise_add_2 p (computable_sum_range_3 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 :=
    IntegerArithmetic_1.computable_pointwise_pow (hM.comp .snd) .snd
  exact IntegerArithmetic_1.computable_pointwise_add_2 D (computable_sum_range_3 n (IntegerArithmetic_1.computable_pointwise_add_2
    (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 q q)
    (IntegerArithmetic_1.computable_mul_3 q q))
    (computable_sum_range_3 (IntegerArithmetic_1.computable_pointwise_add_2 (D.comp .fst) (.const 1))
      (hC.comp (IntegerArithmetic_1.computable_snd .fst) .snd).to₂)).to₂)

end NumberFieldEmbeddings_1
