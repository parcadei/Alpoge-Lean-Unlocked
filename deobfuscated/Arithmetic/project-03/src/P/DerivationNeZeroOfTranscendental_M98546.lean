module
public import P.EvalMemWeightFiltration_M76584
public import P.RationalEvalOfProjectiveValuation_M62531

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

variable {t : L}

omit [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] in
private theorem derivation_ne_zero_of_transcendental_1 {K E : Type} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : Transcendental K x) : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)

theorem DegreePreservingParameter.degree_residue_factorization (ht : R.DegreePreservingParameter t) :
    (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻.degree = (exists_monic_division_degree_bound k t)⁻.degree := by
  rw [degree_eq_finrank ht.transcendental, degree_eq_finrank (transcendental_of_growth ht.transcendental), ht.finrank_eq]

theorem DegreePreservingParameter.negative_part_degree_bound (ht : R.DegreePreservingParameter t) {m : ℕ} {f : L}
    (hf : f ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻)) : R.exists_surjective_residue_map_1 f ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻) := by
  have exc_101 : t ≠ 0 := derivation_ne_zero_of_transcendental_1 (transcendental_of_growth ht.transcendental)
  have h_le_2731 : R.exists_surjective_residue_map_1 t ≠ 0 := derivation_ne_zero_of_transcendental_1 ht.transcendental
  by_cases hW : f ∈ R.W
  swap
  · rw [residue_eq_zero_of_not_mem hW]
    exact (galois_double_theta_translate _).zero_mem
  rw [mem_pole_space_iff exc_101] at hf
  rw [mem_pole_space_iff h_le_2731]
  refine ⟨ht.residue_mem_valuation_subalgebra hf.1, ?_⟩
  have h2 := ht.exi_104.residue_mem_valuation_subalgebra hf.2
  rwa [reduction_mul_of_le_one hW (pow_mem ht.exi_104.mem m), residue_map_pow, residue_factorization_inv] at h2

theorem DegreePreservingParameter.minpoly_criterion_le (ht : R.DegreePreservingParameter t) : prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility ≤ prime_matrix_condition_of_siegel_geometry k L := by
  have form_nonneg_of_mem : 0 < (exists_monic_division_degree_bound k t)⁻.degree := degree_pole_pos_of_transcendental (transcendental_of_growth ht.transcendental)
  set m : ℕ := 2 * (prime_matrix_condition_of_siegel_geometry k L + prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility) with hm
  have hmn : (m : ℤ) ≤ m * (exists_monic_division_degree_bound k t)⁻.degree := le_mul_of_one_le_right (by positivity) form_nonneg_of_mem
  have hd : (m • (exists_monic_division_degree_bound k t)⁻).degree = m * (exists_monic_division_degree_bound k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻).degree = m * (exists_monic_division_degree_bound k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.degree_residue_factorization]
  have hg0 : (0 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility := Nat.cast_nonneg _
  have hg1 : (0 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k L := Nat.cast_nonneg _
  have parabolic_automorphism_and_mul_inv : (m : ℤ) = 2 * ((prime_matrix_condition_of_siegel_geometry k L : ℤ) + prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility) := by rw [hm]; push_cast; ring
  have e := riemann_roch_identity (D := m • (exists_monic_division_degree_bound k t)⁻) (by rw [hd]; linarith)
  have antilinear_part_eq := riemann_roch_identity (D := m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻) (by rw [hdb]; linarith)
  have hle : lie_residual_commutes (m • (exists_monic_division_degree_bound k t)⁻) ≤ lie_residual_commutes (m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻) :=
    ht.finrank_le_of_residue_inclusion fun _ hf => ht.negative_part_degree_bound hf
  have hle' : (lie_residual_commutes (m • (exists_monic_division_degree_bound k t)⁻) : ℤ) ≤ lie_residual_commutes (m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻) := by exact_mod_cast hle
  rw [hd] at e
  rw [hdb] at antilinear_part_eq
  have : (prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k L := by linarith
  exact_mod_cast this

theorem DegreePreservingParameter.exists_residue_lift_mem (ht : R.DegreePreservingParameter t) (hg : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ b ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻),
      ∃ f ∈ galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻), f ∈ R.W ∧ R.exists_surjective_residue_map_1 f = b := by
  have form_nonneg_of_mem : 0 < (exists_monic_division_degree_bound k t)⁻.degree := degree_pole_pos_of_transcendental (transcendental_of_growth ht.transcendental)
  refine ⟨2 * prime_matrix_condition_of_siegel_geometry k L, fun m hm b hb => ?_⟩
  have hm' : ((2 * prime_matrix_condition_of_siegel_geometry k L : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℤ) ≤ m * (exists_monic_division_degree_bound k t)⁻.degree := le_mul_of_one_le_right (by positivity) form_nonneg_of_mem
  have hd : (m • (exists_monic_division_degree_bound k t)⁻).degree = m * (exists_monic_division_degree_bound k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻).degree = m * (exists_monic_division_degree_bound k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.degree_residue_factorization]
  push_cast at hm'
  have e := riemann_roch_identity (D := m • (exists_monic_division_degree_bound k t)⁻) (by rw [hd]; linarith)
  have antilinear_part_eq := riemann_roch_identity (D := m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻) (by rw [hdb, ← hg]; linarith)
  rw [hd] at e
  rw [hdb, ← hg] at antilinear_part_eq
  have hle : (lie_residual_commutes (m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻) : ℤ) ≤ lie_residual_commutes (m • (exists_monic_division_degree_bound k t)⁻) := by linarith
  have hres := ht.specialization_finrank_bound (E := galois_double_theta_translate (m • (exists_monic_division_degree_bound k t)⁻)) (E' := galois_double_theta_translate (m • (exists_monic_division_degree_bound analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t))⁻))
    (fun _ hf => ht.negative_part_degree_bound hf) (by exact_mod_cast hle)
  rw [← hres, mem_specialized_subspace_iff] at hb
  exact hb

theorem DegreePreservingParameter.exists_valuation_subalgebra_lift (ht : R.DegreePreservingParameter t) (hg : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility) {b : ArithmeticCompatibility}
    (hb : b ∈ valuation_subalgebra analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t)) : ∃ f ∈ valuation_subalgebra k t, f ∈ R.W ∧ R.exists_surjective_residue_map_1 f = b := by
  have exc_101 : t ≠ 0 := derivation_ne_zero_of_transcendental_1 (transcendental_of_growth ht.transcendental)
  obtain ⟨m₀, hm₀⟩ := ht.exists_residue_lift_mem hg
  obtain ⟨m₁, hm₁⟩ := eventually_mem_multiple_pole_space.mp hb
  obtain ⟨f, hf, h_mem_1994, hfb⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) b (hm₁ _ (le_max_right _ _))
  exact ⟨f, ((mem_pole_space_iff exc_101 _).mp hf).1, h_mem_1994, hfb⟩

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
