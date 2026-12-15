import P.AbelianEmbeddingCondition_M15994
import P.GeometricDifferentialConditionHolds_M73892

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.exists_period_map_with_matching_kernel

open ComplexArithmetic.K int_106 PairedCoreHypotheses DualLieFrames.T is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Filter Topology NumberFieldEmbeddings_1

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem period_matrix_mul_reindexed_pair (Ω : Matrix (Fin g) (Fin g) ℂ) (b : auxiliary_index_type (Fin g)) :
    ComplexArithmetic.K.eve_101 Ω (chain_of_injective_reindexing b) = Dual.eve_101 Ω (Sum.elim b.1 b.2) := by
  rw [Dual.eve_101, fromCols_mulVec, one_mulVec, ComplexArithmetic.K.eve_101]
  congr 2 <;> exact funext fun i => by simp [re, complex_of_rooted_direction_system]

theorem scaled_point_mem_period_locus {a : V (Fin g)} (h : a ∈ BranchedFiberData g) : ComplexArithmetic.K.eve_101 Ω a ∈ period_subgroup_locus Ω := by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_embedding.1 h
  exact ⟨Sum.elim l.1 l.2, (period_map_eq_mul_vec Ω (Sum.elim l.1 l.2)).symm⟩

theorem relation_coefficient_eq_phase_pow {M : ℕ} (b : FiniteRelationWitnesses (Fin g) M) : ∃ r : ℚ, complex_relation_coefficient b = ex r :=
  ⟨∑ i, ((b.1 i : ℕ) : ℚ) / M * (((b.2 i : ℕ) : ℚ) / M), by
    simp [complex_relation_coefficient, field_range_le_of_ratios_generate, complex_of_rooted_direction_system, dotProduct]⟩

theorem theta_four_coordinate_scaling (s : Adj_101 Ω) (z : Fin g → ℂ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b : FiniteRelationWitnesses (Fin g) 4,
    the_102 4 Ω ((4 : ℂ) • z) b = κ * (complex_relation_coefficient b * weierstrass_root_parameters 4 Ω z b) := by
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, d₀, hd⟩ := normalized_point_identity (M := 4) s ((4 : ℝ) • a)
  refine ⟨d * ex (4 ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ ComplexArithmetic.K.eve_101 Ω a)), mul_ne_zero d₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), fun b => ?_⟩
  have v := congrFun (s.four_tuple_congr 4 a) b
  simp only [ComplexArithmetic.K.exi_110, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at v
  rw [hP, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← scale_estimate_real_smul, hd, generic_point_eq_orbit_eval s, v]
  push_cast
  ring

theorem conjugate_relation_scaled_point {e : Alg_100 →+* ℂ} {c : ℂ} {E : ℚ → Alg_100} {θ : auxiliary_index_type (Fin g) → Alg_100} (dyadic_quadratic_valuation_bound : PadicComplexRealization e Ω c E θ) {σ : RingAut ℂ}
    (h : ∀ x, σ (e x) = e x) (a : auxiliary_index_type (Fin g)) : conjugate_coordinate_relation (weierstrass_root_parameters 4 Ω) σ (ComplexArithmetic.K.eve_101 Ω (chain_of_injective_reindexing a)) (ComplexArithmetic.K.eve_101 Ω (chain_of_injective_reindexing a)) := by
  have c₀ : c ≠ 0 := (exists_nonzero_quadratic_slice dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have val (b) : exi_110 4 Ω (chain_of_injective_reindexing a) b = c * e (exists_homogeneous_polynomial_over_algebra 4 E θ a b) := by
    rw [← SchemeDifferentials.reindex_reduction_eq, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, map_mul, dyadic_quadratic_valuation_bound.ex, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm]
  refine scaled_root_parameter_relation dyadic_quadratic_valuation_bound.sg (d := σ c / c) fun b => ?_
  rw [val, map_mul, h]
  field_simp

theorem conjugate_relation_mod_period (s : Adj_101 Ω) {σ : RingAut ℂ} {z w w' : Fin g → ℂ} (h : conjugate_coordinate_relation (weierstrass_root_parameters 4 Ω) σ z w)
    (hw : w - w' ∈ period_subgroup_locus Ω) : conjugate_coordinate_relation (weierstrass_root_parameters 4 Ω) σ z w' := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨c, hc⟩ := ((exists_projective_torus_embedding s (by decide) four_ne_zero).fibre w w').2 hw
  exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

end w_arith.AbelianHeights_1.Dual.exists_period_map_with_matching_kernel

namespace w_arith.AbelianHeights_1.Dual

open ComplexArithmetic.K int_106 PairedCoreHypotheses DualLieFrames.T is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Filter Topology NumberFieldEmbeddings_1 exists_period_map_with_matching_kernel AlgebraicGeometry

theorem matrix_height_condition_holds : exists_period_map_with_matching_kernel := by
  intro _ K M _ A ε g X π definable_vector_combination
  obtain ⟨j, t, hπ⟩ := definable_vector_combination.ana_103
  obtain ⟨U, residue_approximation_of_discrete_norm, u', N, hx, hN, h_loc_21321⟩ := t.exp
  have s := t.sg
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  let u : (Fin g → ℂ) →+ A.poi_100 ((algebraMap base_field ℂ).comp (algebraMap K base_field)) :=
    u'.comp N.mulVecLin.toAddMonoidHom
  have hu (a) : j a = u (P a) := by rw [hP]; exact h_loc_21321 a
  have h_loc_14659 (z) : u z = j (P.symm z) := by rw [hu, P.apply_symm_apply]
  obtain ⟨m, m₀, hm⟩ := t.ker.2
  let B : Abe_100 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have inj := PairedCoreHypotheses.point_map_injective B (i := algebraMap K Alg_100) (algebraMap base_field ℂ) rfl
  refine ⟨m, u, Nat.pos_of_ne_zero m₀, ⟨fun z hz => ?_, ?_, fun O ⟨v⟩ => ?_, fun σ h z => ?_⟩, fun b => ?_⟩
  · rw [h_loc_14659] at hz
    obtain ⟨l, hl⟩ := mem_lattice_iff_exists_embedding.1 (t.ker.1 hz)
    refine ⟨Sum.elim l.1 l.2, ?_⟩
    rw [← P.apply_symm_apply z, hl, hP]
    refine (period_map_eq_mul_vec X.Ω (Sum.elim l.1 l.2)).trans ?_
    simp [Dual.eve_101]
  · rintro z ⟨n, rfl⟩
    have e : P.symm (Dual.eve_101 X.Ω fun j => (m : ℚ) * n j) = m • exists_kernel_vector_or_bounded_multiplier (n ∘ Sum.inl, n ∘ Sum.inr) :=
      P.injective (by
        rw [P.apply_symm_apply, map_nsmul, hP, period_map_eq_mul_vec, Dual.eve_101, ← Nat.cast_smul_eq_nsmul ℂ, ← mulVec_smul]
        congr 1
        funext i
        simp)
    rw [h_loc_14659, e]
    exact hm _ (mem_lattice_iff_exists_embedding.2 ⟨_, rfl⟩)
  · have hx' : AbelianVariety_1.AbelianExponentialMap (A := A) residue_approximation_of_discrete_norm u' := ⟨hx.1, hx.2, hx.3, hx.4⟩
    let T := (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).toContinuousLinearEquiv
    have op : IsOpen {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := (hx'.analytic_ball_subalgebra O 0).1
    have de : Dense {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := fun w =>
      mem_closure_iff_frequently.2 (abelian_exponential_open_image hx' ⟨v.1, v.2⟩ w)
    exact residual_of_dense_open (op.preimage T.continuous) (de.preimage T.isOpenMap)
  · let τ : RingAut ℂ := σ.toRingEquiv
    have h₁ : ∀ x : Alg_100, τ (algebraMap base_field ℂ x) = algebraMap base_field ℂ x := fun x => σ.commutes x
    have hσ : ∀ x ∈ K, τ (algebraMap base_field ℂ x) = algebraMap base_field ℂ x := fun x _ => h₁ x
    have exists_intertwining_endomorphism (n : ℕ) (a a' : V (Fin g)) (n₀ : n ≠ 0) (q : j (n • a) = 0) (p : exists_alg_equiv_of_fixed_values B hσ (j a) = j a') :
        conjugate_coordinate_relation (weierstrass_root_parameters 4 X.Ω) τ (ComplexArithmetic.K.eve_101 X.Ω a) (ComplexArithmetic.K.eve_101 X.Ω a') := by
      rw [constant_action_fixes_torsion h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2
        ⟨n, Nat.pos_of_ne_zero n₀, by rw [← map_nsmul]; exact q⟩)] at p
      obtain ⟨a₀, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat ((mem_lattice_iff_exists_embedding.1 (t.ker.1 q)).elim fun l q' =>
        ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n _).trans q'⟩)
      refine conjugate_relation_mod_period s (conjugate_relation_scaled_point X.dyadic_quadratic_valuation_bound h₁ a₀) ?_
      rw [← hP, ← map_sub, hP]
      exact scaled_point_mem_period_locus (t.ker.1 (by rw [AddMonoidHom.mem_ker, map_sub, p, sub_self]))
    obtain ⟨a', ha'⟩ := t.exists_theta_mem_mul_with_smul_identity (exists_alg_equiv_of_fixed_values B hσ (j (P.symm z)))
    refine ⟨P a', ?_, ?_⟩
    · rw [← hu, ha', h_loc_14659]
      rfl
    · have evaluate_at := theta_galois_coordinate_relation (hσ := hσ) t exists_intertwining_endomorphism ha'.symm
      rw [← hP, P.apply_symm_apply] at evaluate_at
      obtain ⟨d, hd⟩ := evaluate_at
      obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := theta_four_coordinate_scaling s z
      obtain ⟨κ', h_arg_5761, hκ'⟩ := theta_four_coordinate_scaling s (P a')
      refine ⟨τ κ * d / κ', funext fun b => ?_⟩
      obtain ⟨r, hr⟩ := relation_coefficient_eq_phase_pow b
      have fix : τ (complex_relation_coefficient b) = complex_relation_coefficient b := by rw [hr, ← X.dyadic_quadratic_valuation_bound.ex, h₁]
      have hb := congrFun hd b
      simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
      change τ (the_102 4 X.Ω ((4 : ℂ) • z) b) = _
      rw [hκ, hκ', map_mul, map_mul, fix, hb]
      field_simp
  · rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← period_matrix_mul_reindexed_pair, ← hP, ← hu, ← hπ]
    exact ⟨fun k => inj (k.trans (map_zero _).symm), fun k => by rw [k]; exact map_zero _⟩

end w_arith.AbelianHeights_1.Dual
