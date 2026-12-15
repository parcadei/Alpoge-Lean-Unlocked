import P.SeparatedBasisData_M52151
import P.MemPeriodLatticeIff_M92043
import P.ExistsBoundedLocalIdealExpansion_M64586
import P.DiscreteOfIntegerCoordinates_M72936

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

namespace NumberFieldVariety

variable {G : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem weierstrass_parameter_scaling {Ω : Matrix (Fin G) (Fin G) ℂ} (h : Adj_101 Ω) (a : V (Fin G)) :
    level_four_theta_coordinate Ω a = ex ((4 : ℕ) ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) • weierstrass_root_parameters 4 Ω (eve_101 Ω a) := by
  rw [← h.four_tuple_congr]
  funext i
  exact generic_point_eq_orbit_eval h _ i

theorem projective_period_change_of_basis (W : ComplexTorusAction G 1 Γ) {a a' : V (Fin G)} {κ : ℂ}
    (e : level_four_theta_coordinate W.Ω a = κ • level_four_theta_coordinate W.Ω a') : a - a' ∈ W.period_subgroup_locus := by
  have E := exists_projective_torus_embedding W.exi_130 (by decide : Even 4) four_ne_zero
  rw [weierstrass_parameter_scaling W.exi_130, weierstrass_parameter_scaling W.exi_130, smul_smul] at e
  obtain ⟨l, hl⟩ := mem_period_subgroup_locus_iff.1 ((E.fibre (eve_101 W.Ω a) (eve_101 W.Ω a')).1
    ⟨_, by rw [mul_smul, ← e, inv_smul_smul₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)]⟩)
  obtain ⟨P, hP⟩ := W.exi_130.exists_continuous_linear_equiv_uniformization
  rw [← hP, ← map_sub, P.injective.eq_iff] at hl
  refine ComplexTorusAction.mem_period_lattice_iff.2 ⟨lattice_pair_index_1 l, ?_, by rw [reindex_lattice_embedding, hl]⟩
  simpa using W.exponent _ (lattice_pair_index_mem l)

end NumberFieldVariety

open NumberFieldVariety in
theorem number_field_geometry : geometric_degree_condition := by
  intro G Γ W σ b b' hk
  obtain ⟨d, -, hd⟩ := hk
  have form (i) : period_function_condition_1 W.Ω W.lattice (4 ^ 2) (theta_series_summand 4 W.Ω i) :=
    polarized_period_relations.theta_summand_periodic four_ne_zero (by decide) i
  have fwd (c) (hs : W.paired_label_condition σ b c) : w_arith.AbelianHeights_1.RelativeForm_1.paired_label_condition (level_four_theta_coordinate W.Ω) σ.1 b c := by
    obtain ⟨κ, -, hκ⟩ := hs 4 four_ne_zero (by decide)
    refine ⟨κ * d, funext fun i => ?_⟩
    have weight_pairing_identity : period_function_condition_1 W.Ω W.lattice (4 ^ 2) (d • theta_series_summand 4 W.Ω i) :=
      (theta_function_space W.Ω W.lattice (4 ^ 2)).smul_mem d (form i)
    have k := hκ _ _ (form i) weight_pairing_identity (hd i)
    simp only [Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [k]
    ring
  refine ⟨fwd b', fun ⟨infinite_place_bounds_1, h₀⟩ => ?_⟩
  obtain ⟨c, hc⟩ := differential_of_matrix_submodule prime_ideal_condition_holds_2 G 1 Γ W σ b
  obtain ⟨κ₁, h₁⟩ := fwd c hc
  obtain ⟨i, hi⟩ := (complex_subfield G 1 Γ W 4 four_ne_zero (by decide)).2.1 b
  have h_ne_zero_781 : infinite_place_bounds_1 ≠ 0 := by
    rintro rfl
    have k := congrFun h₀ i
    simp only [zero_smul, Pi.zero_apply, map_eq_zero] at k
    exact hi k
  have e : level_four_theta_coordinate W.Ω b' = (infinite_place_bounds_1⁻¹ * κ₁) • level_four_theta_coordinate W.Ω c := by
    rw [mul_smul, ← h₁, h₀, inv_smul_smul₀ h_ne_zero_781]
  refine ((matrix_submodule_implication prime_ideal_condition_holds_2 G 1 Γ W σ).1 b c b b' hc (by rw [sub_self]; exact zero_mem _)).2 ?_
  exact projective_period_change_of_basis W e

end NumberFieldEmbeddings_1.RelativeForm_1
