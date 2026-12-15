import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.MulVecDotTranspose_M90695
import P.OrbitDomainOpenPreconnectedNonempty_M09419

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem automorphic_rational_character_identity (s : Adj_101 Ω) (c : ℂ) : ThetaAdditionLaw (fun t : ℚ => ex t) fun a => c * EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) := by
  have t := automorphic_norm_of_orbit_approximation s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → auxiliary_index_type (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : FiniteRelationWitnesses (Fin g) 2, ex (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j) : ℚ) * ∏ i, c * EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a i + exists_coordinate_slice_degree_lt_three b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := DualLieFrames.T.commuting_matrix_sum_identity s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [DualLieFrames.T.residue_action_one_2, e])
    simp only [DualLieFrames.T.residue_action_one_2, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.eve_101 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem automorphic_quadratic_condition (s : Adj_101 Ω) {c : ℂ} (h : c ≠ 0) : coefficient_order_condition 2 fun a => c * EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) := fun a => by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.reduction_ne_zero_of_even even_two two_ne_zero ((2 : ℝ)⁻¹ • chain_of_injective_reindexing a))
  refine ⟨exists_coordinate_slice_degree_lt_three b, mem_adjoint_iff_lattice_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [exists_coordinate_slice_degree_lt_three, lattice_pair_index] <;> ring
  · rw [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [chain_reindex_add, reindex_quadratic_slice]
    exact right_ne_zero_of_mul hb

theorem exists_continuous_derivative_family {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, Adj_101 (W u)) {τ : ℂ} (hτ : τ ∈ U) :
    ∃ D : V (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u => EvenAutomorphicFunctionConditions (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * exists_aeval_compatible_specialization (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have map_zeta_ratio_inv_action : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have ana_103 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_on_nhd_of_differentiable_on_1 o (differentiable_ex_2.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 map_zeta_ratio_inv_action j)))).mul (differentiable_matrix_family o w map_zeta_ratio_inv_action fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, complex_of_rooted_direction_system a.1, complex_of_rooted_direction_system a.2) (1, 0), (AnalyticDifferentials.continuous_on_first_partial ana_103).comp_continuous
    (f := fun a : V (Fin g) => (τ, complex_of_rooted_direction_system a.1, complex_of_rooted_direction_system a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => AnalyticDifferentials.has_deriv_at_first_coordinate ana_103 hτ (complex_of_rooted_direction_system a.1, complex_of_rooted_direction_system a.2)⟩

theorem injective_derivative_of_zero_locus (d : 4 ∣ r) (z : r ≠ 0) {u : ZeroFreePolydisc g} (s : Adj_101 (cont_diff_at_smul_fderiv_apply u)) :
    Function.Injective (fderiv ℂ (common_zero_iff_of_span_eq r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => cont_diff_at_smul_fderiv_apply (u + x • t)
  have eventually_zero_of_wronskian_eq_zero : W 0 = cont_diff_at_smul_fderiv_apply u := by simp [W]
  have det_scaled_evaluation_matrix (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, cont_diff_at_smul_fderiv_apply] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (det_scaled_evaluation_matrix i j x).differentiableAt
  have o : IsOpen {x : ℂ | Adj_101 (W x)} :=
    orbit_domain_open_preconnected_nonempty.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | Adj_101 (W x)} := show Adj_101 (W 0) from eventually_zero_of_wronskian_eq_zero ▸ s
  obtain ⟨D, c, hD⟩ := exists_continuous_derivative_family o hW (fun _ => id) m
  have h_loc_23986 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * EvenAutomorphicFunctionConditions (W x) a)
      (Complex.exp u.1 * (t.1 * EvenAutomorphicFunctionConditions (cont_diff_at_smul_fderiv_apply u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv ?_
    simp only [id, zero_mul, add_zero, eventually_zero_of_wronskian_eq_zero]
    ring
  have l : HasDerivAt (fun x : ℂ => common_zero_iff_of_span_eq r (u + x • t)) 0 0 :=
    ht ▸ (analytic_on_nhd_orbit_domain u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := theta_derivative_vanishing (θ := fun x a => Complex.exp (u.1 + x * t.1) * EvenAutomorphicFunctionConditions (W x) (chain_of_injective_reindexing a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => automorphic_rational_character_identity hx _)
    (automorphic_quadratic_condition m (Complex.exp_ne_zero _)) (fun a => (h_loc_23986 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := exists_lattice_decomposition z (b := a) (by rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (ex ((y.1 ⬝ᵥ y.2 : ℤ) - sym (exists_kernel_vector_or_bounded_multiplier y) (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx => ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [chain_reindex_add, lattice_pair_chain_eq_embedding, automorphic_translation hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * EvenAutomorphicFunctionConditions (cont_diff_at_smul_fderiv_apply u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (image_of_saturated_indices le_rfl) ((s.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((h_loc_23986 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (det_scaled_evaluation_matrix i j 0).deriv.symm.trans
    (automorphic_derivative_of_rational_data (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ => id) m
      (fun a _ => by rw [(hD a).deriv, eventually_zero_of_wronskian_eq_zero]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.automorphic_norm_ne_zero
  have complex_parameter_condition_1 : W = fun _ => cont_diff_at_smul_fderiv_apply u := by
    funext x
    ext i j
    simp [W, cont_diff_at_smul_fderiv_apply, t2]
  have padic_field_derivation : D a = 0 := by
    have := hD a
    rw [complex_parameter_condition_1] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [padic_field_derivation, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end finite_place_sum.K.DifferentialGeneratingSystem

end
