import P.PolynomialExpressionBoundMapOfMonomial_M09576

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

theorem ratio_eq_of_homogeneous_elimination {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) (c k : κ) : y k / y c = x k / x c := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]
theorem right_coordinate_ne_zero {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) {c : κ} (h0 : x c ≠ 0) : y c ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs h0
theorem homogeneous_coordinate_ratios {A κ : Type} (θ : A → κ → ℂ) {c : κ} {a : A} (h0 : θ a c ≠ 0) : HomogeneousEliminationData (θ a) (F.exists_intermediate_field_with_indep_generators θ c a) :=
  ⟨_, inv_ne_zero h0, cartier_image_smul θ c a⟩
theorem indexed_substitution_condition.pow_mul_mem_of_span_mul_le {ι : Type} {K : Subfield ℂ} {f : (ι → ℂ) → ℂ} (h : indexed_substitution_condition K f) {x : ι → ℂ} (hx : ∀ i, x i ∈ K) : f x ∈ K := by
  obtain ⟨P, o, e⟩ := h
  rw [e, eval_eq]
  exact sum_mem fun m _ => mul_mem (o m) (prod_mem fun i _ => pow_mem (hx i) _)
theorem matrix_entries_mem_of_mul_eq {n : Type} [Fintype n] [DecidableEq n] {E : Subfield ℂ} {σ A B : Matrix n n ℂ} (h : σ * B = A)
    (hd : B.det ≠ 0) (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) (i j : n) : σ i j ∈ E := by
  let A' : Matrix n n E := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix n n E := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have eA : E.subtype.mapMatrix A' = A := rfl
  have eB : E.subtype.mapMatrix B' = B := rfl
  have d' : B'.det ≠ 0 := fun e => hd (by rw [← eB, ← RingHom.map_det, e, map_zero])
  have e1 : B * E.subtype.mapMatrix B'⁻¹ = 1 := by rw [← eB, ← map_mul, mul_nonsing_inv _ (Ne.isUnit d'), map_one]
  have : σ = E.subtype.mapMatrix (A' * B'⁻¹) := by rw [map_mul, eA, ← h, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [this]; exact ((A' * B'⁻¹) i j).2
theorem linear_fraction_coordinate_condition {M n ω : ℕ} {𝒥 : AnalyticCoordinateData g r M} (K : Subfield ℂ) (ε : Bool) (i j : Fin (g + r)) :
    indexed_substitution_condition K fun x : ContainsSpecialLinear_1 𝒥 n ω → ℂ => polynomial_expression_bound_map_of_monomials x ε i j := (indexed_substitution_condition.exists_complex_lattice_realization _).add (indexed_substitution_condition.pol_100 _ fun _ => (indexed_substitution_condition.exists_complex_lattice_realization _).mul (indexed_substitution_condition.exists_complex_lattice_realization _))
theorem rational_local_matrix_data_inf {G : ℕ} {α : upper_half_plane_relation G ℚ} {𝔩 h_arg_6425 𝔨 h_loc_10035 : Lie G} (h : RationalAndLocalMatrixData α 𝔩 h_arg_6425) (h' : RationalAndLocalMatrixData α 𝔨 h_loc_10035) : RationalAndLocalMatrixData α (𝔩 ⊓ 𝔨) (h_arg_6425 ⊓ h_loc_10035) :=
  fun A => and_congr (h A) (h' A)

theorem dependence_of_maximal_independent (k : AdmissibleMatrixHypotheses) {M n ω : ℕ} {𝒥 : AnalyticCoordinateData g r M} {x : ContainsSpecialLinear_1 𝒥 n ω → ℂ}
    (tan : ∀ P, Over 𝒥.k₀ P → eval (fun k => x (inl k)) P = 0 → ∀ j,
      ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0)
    (inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0) :
    ∃ (DualDerivationBasis : Fin n → Derivation ℚ ℂ ℂ) (C : Subfield ℂ), (∀ t, t ∈ C ↔ ∀ j, DualDerivationBasis j t = 0) ∧ IsAlgClosed C ∧ 𝒥.k₀ ≤ C ∧
      (∀ j i, DualDerivationBasis j (x (inl (inl i))) = x (inr (inl (j, i)))) ∧ (∀ e, x (inl (inr e)) ∈ C) ∧
      LinearIndependent ℂ (fun j i => DualDerivationBasis j (x (inl (inl (inr (inl i)))))) ∧
      n ≤ complex_coordinate_degree_over_subfield C (fun i => x (inl (inl (inr (inl i))))) ∧
      ∀ (y : ℂ) (Q : MvPolynomial (Option (is_admissible_complex_matrix g r M)) ℂ), Over F.Alg_100 Q →
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) Q = 0 → ∀ j,
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv none Q) * DualDerivationBasis j y +
          ∑ i, eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv (some i) Q) *
            x (inr (inl (j, inr (inl i)))) = 0 := by
  choose DualDerivationBasis d1 d2 using fun j => k.polynomial_compatibility_11.1 _ 𝒥.k₀ _ _ fun P o h => tan P o h j
  obtain ⟨C, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := k.polynomial_compatibility_11.2 n DualDerivationBasis
  have d3 : ∀ j i, DualDerivationBasis j (x (inl (inl i))) = x (inr (inl (j, i))) := fun j i => d2 j (inl i)
  have li : LinearIndependent ℂ (fun j i => DualDerivationBasis j (x (inl (inl (inr (inl i)))))) :=
    analytic_injective_derivative_estimate.2 ⟨fun j i => x (inr (inr (inr (j, i)))), fun j j' => by simp only [d3]; exact inv j j'⟩
  refine ⟨DualDerivationBasis, C, c1, c2, fun t ht => (c1 t).2 fun j => d1 j t ht, d3, fun e => (c1 _).2 fun j => d2 j (inr e), li,
    integer_ring_criterion_of_saturation _ _ li, fun y Q o h j => ?_⟩
  have := curve_point_vanishing_of_fiber_hypotheses _ Q (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (o.mono (algebraic_closure_le_factor_field C)) j
  rw [h, map_zero, Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some, d3] at this
  exact this.symm

set_option maxHeartbeats 800000 in
theorem analytic_subfield_of_small_coordinates (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (h_arg_4854 : finite_analytic_coordinate_cover) (tendsto_inv_prime_pow_zero : analytic_coordinate_differentiability_condition) (exists_congruent_lift_of_small_coordinates : analytic_continuity_condition_56) : tripotent_analytic_subfield_condition := by
  intro g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (b.analytic_number_field_condition g) (ThresholdIndexedPath.eve_100 (b.module_compatibility g) (ThresholdIndexedPath.eve_100 (b.admissible_polynomial g) (h_arg_4854 g)))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, al, pr, as⟩ r 𝔲 D 𝔮 𝒰 p z hu z0 hp
  obtain ⟨𝒮, h_arg_6717, h_arg_8191, mul_assoc_of_mul_eq⟩ := as r
  obtain ⟨S, S1, paired_coordinate_locus_1, TypeARootRelations⟩ := exists_matrix_subspace_basis 𝔲
  have hs : D.Spec := (al r 𝔲 D).1
  have combine_algebra_blocks := b.adm_100 g r M c 𝒯 hg
  have period_lattice_transform := b.group_admissibility g r M c 𝒯 hg
  obtain ⟨⟨h_arg_14064, hm⟩, hd⟩ := b.finite_index_condition_24 g r M c 𝒯 hg
  have pl := fun p : ℕ → WittCoordinateLift (g + r) => tendsto_inv_prime_pow_zero g r M c 𝒯 hg F.Alg_100 𝒰 p inferInstance le_rfl
  have h_loc_19635 : ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲), ∀ T ∈ theta_coordinate_value_pow_four_transform g r, D.total_degree_aeval_le_sq T = exi_111 F.Alg_100 (D.θ T) := fun 𝔲 D T hT =>
    (((period_lattice_transform 𝔲 D).2.1 F.Alg_100).2.2 T hT).2.2.1 inferInstance
  have pc : ∀ γ ∈ iterated_ratio_analytic_criterion g r M, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (co M T) (co M (arithmeticAction_1 γ.1 T)) := fun γ h => ((combine_algebra_blocks.mem γ).1 h).2
  obtain ⟨𝒥, h_arg_1708, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun 𝒥 m => ∃ ω ∈ Set.Iic (dyadic_quadratic_valuation_bound 𝔮 (p 0)),
      ∃ T x, Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S T x) h_arg_6717).1 (Eventually.of_forall fun m => by
    have := exists_congruent_lift_of_small_coordinates hg hs hu mul_assoc_of_mul_eq S1 TypeARootRelations (hp m).1
    rwa [(hp m).2, (hp 0).1.twice_valuation_bound_eq_lift_add_finrank l (hp m).1] at this)
  obtain ⟨ω, -, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).1 ev
  obtain ⟨X, hT, integral_and_residue_independent⟩ := exists_eventually_choice (α := WittCoordinateLift (g + r) × (ContainsSpecialLinear_1 𝒥 (z + Module.finrank ℚ 𝔲) ω → ℂ)) (P := fun y => y.1 ∈ theta_coordinate_value_pow_four_transform g r)
    (Q := fun m y => Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S y.1 y.2) (ev.mono fun m ⟨T, x, h⟩ => ⟨(T, x), h.adm.1, h⟩)
  obtain ⟨T, x, rfl⟩ : ∃ (T : ℕ → _) (x : ℕ → _), X = fun m => (T m, x m) := ⟨fun m => (X m).1, fun m => (X m).2, rfl⟩
  simp only at hT integral_and_residue_independent
  clear ev
  have h_loc_16070 := 𝒥.lie_102.2
  have definable_exists_coordinates : ∀ᶠ m in (𝒰 : Filter ℕ), (fun i => x m (inl (inl (inr (inl i))))) = F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ (T m) :=
    integral_and_residue_independent.mono fun m h => funext fun i => h.val _
  have lc : ∀ᶠ m in (𝒰 : Filter ℕ), D.exists_column_choice_for_det_product F.Alg_100 (T m) = D.exists_column_choice_for_det_product F.Alg_100 (p m) ∧
      exi_111 F.Alg_100 (co M (T m)) ≤ z + Module.finrank ℚ 𝔲 := (integral_and_residue_independent.and definable_exists_coordinates).mono fun m ⟨h, e⟩ => by
    obtain ⟨-, C, -, c2, -, -, -, -, polynomial_reduction_of_finite_count, -⟩ := dependence_of_maximal_independent k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    rw [e] at polynomial_reduction_of_finite_count
    have r1 := polynomial_reduction_of_finite_count.trans (normalized_coordinate_dimension_le k.hRK C n0)
    have r2 := ((k.hRK _ _ F.Alg_100 _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 C (algebraic_closure_le_factor_field C)).1
    have add_le_mul_add_div := (((period_lattice_transform 𝔲 D).2.1 F.Alg_100).2.2 _ (hT m)).2.1
    have sub : D.exists_column_choice_for_det_product F.Alg_100 (T m) ⊆ D.exists_column_choice_for_det_product F.Alg_100 (p m) := point_closure_subset_closed (coordinate_constraint_closed _ _ _ _) h.loc
    have mul_pow_add_sq_le : D.total_degree_aeval_le_sq (T m) ≤ D.total_degree_aeval_le_sq (p m) := D.support_bound_mono G sub
    have polynomial_comparison := h_loc_19635 _ D _ (hT m)
    have diff_integral_of_matrix_bounds := (hp m).2
    refine ⟨?_, by omega⟩
    by_contra eva_108
    have BinaryPolynomial_1 := (G.f.binary_polynomial_1 _ _ _ D.θ D.𝒯 D.model).2 (period_lattice_transform 𝔲 D).1 F.Alg_100 inferInstance
    have : D.total_degree_aeval_le_sq (T m) < D.total_degree_aeval_le_sq (p m) := ((G.f.symplectic_shift _ _ _ (D.algebra_tower_comparison G)).2.2.2.2 _ (BinaryPolynomial_1 _ (hT m)).1).2 _ (BinaryPolynomial_1 _ (hp m).1.1).1
      (sub.ssubset_of_ne eva_108)
    omega
  obtain ⟨⟨ξ, hξ⟩, exists_related_test_points⟩ := k.differential_data _ 𝒥.k₀ 𝒰 x 𝒥.lie_102.1
  obtain ⟨DualDerivationBasis, C, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, -, polynomial_criterion_of_valuation_bounds⟩ := dependence_of_maximal_independent k (x := ξ) (fun P o h j =>
    ((indexed_substitution_condition.pol_100 _ fun i => (indexed_substitution_condition.ev (o.bounded_of_pderiv_relations i) fun _ => indexed_substitution_condition.exists_complex_lattice_realization _).mul
      (f' := fun x => Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) i)
      (by cases i; exacts [indexed_substitution_condition.exists_complex_lattice_realization _, indexed_substitution_condition.const (zero_mem _)])).uniform_bound_of_projective_generators hξ).2
      ((integral_and_residue_independent.and (((indexed_substitution_condition.ev o fun _ => indexed_substitution_condition.exists_complex_lattice_realization _).uniform_bound_of_projective_generators hξ).1 h)).mono fun m y => y.1.tan P o y.2 j))
    fun j j' => (((indexed_substitution_condition.pol_100 _ fun _ => (indexed_substitution_condition.exists_complex_lattice_realization _).mul (indexed_substitution_condition.exists_complex_lattice_realization _)).eq (indexed_substitution_condition.const (by
      split_ifs; exacts [one_mem _, zero_mem _])) hξ).2 (integral_and_residue_independent.mono fun m y => y.inv j j'))
  obtain ⟨T₁, m1, e1, 𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, ⟨T₀, wei_121, t0⟩, mixed_sum_le_cube⟩ := h_arg_8191 𝒥 h_arg_1708 _ (fun i => ξ (inl (inl i))) DualDerivationBasis C c1 curve_point_vanishing_of_fiber_hypotheses (by omega)
    (fun P o hP j => by
      simp only [integer_ring_criterion_of_saturation]
      refine ((indexed_substitution_condition.ev o (e := fun x => Sum.elim (fun i => x (inl (inl i))) fun i => x (inr (inl (j, i))))
        fun i => by cases i <;> exact indexed_substitution_condition.exists_complex_lattice_realization _).uniform_bound_of_projective_generators hξ).2 (integral_and_residue_independent.mono fun m y => ?_)
      obtain ⟨Δ, mixed_anticommutator_eq_scaled_delta, y2⟩ := y.lattice_estimate_of_iterate_growth j
      simp only [y.val, y2]
      exact hP _ y.mem Δ mixed_anticommutator_eq_scaled_delta) valuation_extension_of_approximation
  obtain ⟨def_101, ist_100, -⟩ := 𝒥.op _ m1
  have h_loc_16891 : ultrafilter_limit_condition F.Alg_100 𝒰 (fun m => F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ (T m)) (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ T₁) := fun P o => by
    rw [e1, hξ.comp (fun i => inl (inl (inr (inl i)))) P (o.mono h_loc_16070)]
    exact eventually_congr (definable_exists_coordinates.mono fun m e => by simp only [e])
  have L1 := ((pl T hT).2 𝔲 D).1 T₁ def_101 _ ist_100 h_loc_16891
  have cS := dist_le_of_observable_family_close.orbit_image_closed G hs (⟨𝔮, p 0, (hp 0).1, hu, rfl⟩ : D.is_subalgebra_orbit_image _)
  obtain ⟨γ, hγ, 𝔟, exists_alg_equiv_of_fixed_values, le, matrix_relation_of_mem⟩ := mixed_sum_le_cube 𝔮 (p 0) (hp 0).1 (point_closure_subset_closed (closed_mono_coefficients (algebraic_closure_le_factor_field C)
    ((((period_lattice_transform 𝔲 D).2.1 F.Alg_100).2.1 _).1 cS).1) (L1.pow_mul_mem_of_span_mul_le cS (integral_and_residue_independent.mono fun m y => mem_orbit_closure_of_mem _ ((hp 0).1.mem_auxiliary_sequence_of_small_range.2 y.adm))))
  have h_loc_13076 := germ_computable_of_mem l hγ
  obtain ⟨-, t1, t2⟩ := transfer_lie_bounds G l h_loc_13076 exists_alg_equiv_of_fixed_values
  obtain ⟨matrix_submodule_bound_combined, -, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := t2 T₁ def_101
  choose Δ h_loc_13431 h_loc_16127 using power_growth_estimate_of_le_pow
  obtain ⟨Λ, l1, exists_square_decomposition_of_quartic⟩ := exists_linear_map_of_nonzero_coordinate b.hB1 combine_algebra_blocks def_101 ist_100
  have hp' : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have exists_period_isogeny_data : bounded_doubled_coordinates g 𝔲 ≤ 𝔫 := fun A hA => by
    obtain ⟨Y, hY, rfl⟩ := ((l.scalar_field_condition g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, complex_linear_part_basis⟩ := paired_coordinate_locus_1 Y hY
    refine (l.analytic_continuity_2 g r 𝔫 T₁ n1).2.2.2.2 Y ?_
    rw [complex_linear_part_basis]
    change witt_coordinate_inclusion g r _ ∈ _
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    have auxiliary_polynomial_substitution_1 : (idempotent_glue_mul g ((Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (S i)))).IsSymm := by
      simpa using (elliptic_parameter_and_semisimple l def_101 (S := (Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (S i)))
        ((((D.symm _ (S1 i)).map _).map _).smul _)).1.1.sub def_101.1
    have := exists_square_decomposition_of_quartic _ ((symmetric_of_lie_compatibility l n1 (h_loc_13431 (Fin.natAdd z i))).sub auxiliary_polynomial_substitution_1) (by
      rw [map_sub, ← l1, ← l1, h_loc_16127, sub_eq_zero]
      ext j
      rw [derivative_frame_direction l b.hB1 def_101 _ (D.symm _ (S1 i)), e1, integer_ring_criterion_of_saturation]
      exact ((indexed_substitution_condition.exists_complex_lattice_realization _).eq ((indexed_substitution_condition.const (SubfieldClass.ratCast_mem _ _)).mul (indexed_substitution_condition.exists_complex_lattice_realization _)) hξ).2 (integral_and_residue_independent.mono fun m y => y.homogeneous_triple_comparison i j))
    have e : witt_coordinate_inclusion g r (a i • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (S i))) = (a i * (Real.pi * I)) • Δ (Fin.natAdd z i) := by
      rw [sub_eq_zero.1 this]
      change _ = _ • witt_coordinate_inclusion g r _
      rw [← map_smul, smul_smul, mul_inv_cancel_right₀ hp']
    rw [e]; exact Submodule.smul_mem _ _ (h_loc_13431 _)
  have exi_138 : z + Module.finrank ℚ 𝔲 ≤ dyadic_quadratic_valuation_bound 𝔫 T₁ := by
    have : LinearIndependent ℂ fun j => (⟨Δ j, h_loc_13431 j⟩ : eval_eq_sum_of_degree_cover 𝔫 T₁) :=
      LinearIndependent.of_comp (Λ ∘ₗ (eval_eq_sum_of_degree_cover 𝔫 T₁).subtype) (by
        convert valuation_extension_of_approximation using 1
        exact funext fun j => (l1 _).symm.trans (h_loc_16127 j))
    have := this.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  have ack_lower_bounds : complex_coordinate_degree_over_subfield C (fun e : double_block_equiv (g + r) => ξ (inl (inl (inl e)))) ≤ ω :=
    generator_dimension_le k.hRK (t := fun s => ξ (inr (inr (inl s)))) fun E hE ht e => by
      have lm : ∀ ε i j, polynomial_expression_bound_map_of_monomials ξ ε i j ∈ E := fun ε i j =>
        add_mem (hE (curve_point_bound_of_auxiliary_bounds _)) (sum_mem fun s _ => mul_mem (ht s) (hE (curve_point_bound_of_auxiliary_bounds _)))
      refine matrix_entries_mem_of_mul_eq (σ := Matrix.of fun i j => ξ (inl (inl (inl (i, j))))) ?_
        (((indexed_substitution_condition.det (linear_fraction_coordinate_condition _ true)).eval_ne_zero_iff_eventually hξ).2 (integral_and_residue_independent.mono fun m y => y.det)) (lm false) (lm true) e.1 e.2
      ext i j
      refine ((indexed_substitution_condition.pol_100 Finset.univ fun a => (indexed_substitution_condition.exists_complex_lattice_realization (inl (inl (inl (i, a))))).mul (linear_fraction_coordinate_condition _ true a j)).eq
        (linear_fraction_coordinate_condition _ false i j) hξ).2 (integral_and_residue_independent.mono fun m y => ?_)
      simp only [y.val]
      exact congrFun (congrFun y.rel i) j
  have exists_coordinate_slice_degree_lt_three := pc γ hγ T₁ def_101
  have tez_100 : arithmeticAction_1 γ.1 T₀ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 (arithmeticAction_1 γ.1 T₁) := integral_base_of_positive_level ▸ Set.mem_image_of_mem _ wei_121
  have h_loc_9356 : ∀ c i, co M (arithmeticAction_1 γ.1 T₀) i / co M (arithmeticAction_1 γ.1 T₀) c ∈ C := fun c i => by
    rw [ratio_eq_of_homogeneous_elimination (pc γ hγ T₀ wei_121.1)]; exact t0 c i
  have L2 := L1.exists_bounded_integral_realization matrix_relation_of_mem.1 (D.arithmetic_action_compatibility G l hγ def_101)
  have nb := matrix_submodule_bound_combined n1
  generalize arithmeticAction_1 γ.1 T₀ = T₂ at tez_100 h_loc_9356
  generalize arithmeticAction_1 γ.1 T₁ = q at matrix_relation_of_mem valuation_of_lie_reduction_1 exists_coordinate_slice_degree_lt_three tez_100 L2 nb
  have ub := t1 𝔲 exists_period_isogeny_data
  have h_loc_10355 := matrix_relation_of_mem.small_range_inf_normalizer l nb
  refine ⟨𝔟, q, ub, le, h_loc_10355, L2.congr (lc.mono fun m y => ⟨by rw [y.1]; exact mem_own_fiber _ _ (hp m).1.1,
    by rw [← y.1]; exact mem_own_fiber _ _ (hT m)⟩), by omega, fun h_arg_4013 admissible_subobject D₁ s => ?_⟩
  obtain ⟨q', exists_homogeneous_auxiliary_family, h_arg_13866, alg⟩ : ∃ q' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 q, SmallRangeSequence h_arg_4013 q' ∧ coordinate_field_relation_1 ⊥ (D₁.θ q') (co M q') := by
    obtain ⟨q₀, x1, deformed_anticommutator, -⟩ := s.ex q h_loc_10355
    obtain ⟨⟨𝒵, -, map_zeta_ratio_inv_action⟩, determinant_product_equations_of_fintype⟩ := b.matrix_admissibility g r M c 𝒯 hg admissible_subobject D₁
    obtain ⟨Z, -, int_109⟩ := map_zeta_ratio_inv_action q₀ deformed_anticommutator.1
    obtain ⟨s1, -, -, Sf, -, det_102⟩ := determinant_product_equations_of_fintype Z q₀ int_109
    obtain ⟨dominates_ackermann_of_graded_generators, inv_seven_mem_valuation_subring⟩ := det_102.self_of_nhdsWithin deformed_anticommutator.1
    have y : q₀ + idempotent_glue_mul g (Matrix.of (Sf q₀)) ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g admissible_subobject) q₀ := by
      rw [(((l.module_condition_1 g r).2.2 _ deformed_anticommutator.1).2.2.2.2.2 admissible_subobject D₁.symm).2.2.2]; exact ⟨_, dominates_ackermann_of_graded_generators, rfl⟩
    exact ⟨_, ((l.analytic_continuity_2 g r 𝔟 q nb).2.1 q₀ x1).2.1 ▸ auxiliary_set_mono (s.le.2.2.2.trans inf_le_right) _ y,
      deformed_anticommutator.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono (s.le.2.2.2.trans inf_le_left) _ y), (determinant_product_equations_of_fintype Z _ (s1 y)).2.2.1 inv_seven_mem_valuation_subring⟩
  have chain : ∀ E : Subfield ℂ, IsAlgClosed E → ∀ a ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 q, ∀ c, co M a c ≠ 0 → (∀ i, co M a i / co M a c ∈ E) →
      (∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E) ∧ ∀ c i, co M q' i / co M q' c ∈ E := fun E hE a ha c h0 h => by
    have x1 := (pr r _ _ h_arg_4013 admissible_subobject a q' s (h_loc_10355.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono s.le.1 _ ha))
      (((l.analytic_continuity_2 g r 𝔟 q nb).2.1 a ha).2.1.symm ▸ exists_homogeneous_auxiliary_family) h_arg_13866).1 𝔲 D D₁ ub
    have deformed_anticommutator : ∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E := fun i i' =>
      mem_of_is_algebraic (is_algebraic_of_subalgebra_inclusion (coordinate_field_le_of_ratios_mem (algebraic_closure_le_factor_field E) (theta_ratio_mem_of_coeff_ratios D h0 h)) (x1 i i'))
    exact ⟨deformed_anticommutator, fun c i => mem_of_is_algebraic (is_algebraic_of_subalgebra_inclusion (coordinate_field_le_of_ratios_mem bot_le deformed_anticommutator) (alg c i))⟩
  obtain ⟨c₂, h₂⟩ := Function.ne_iff.1 (hm.ne T₂ tez_100.1)
  obtain ⟨h_loc_12405, h_arg_14443⟩ := chain C c2 T₂ tez_100 c₂ h₂ (h_loc_9356 c₂)
  have quadratic_form_comparison : dyadic_quadratic_valuation_bound 𝔟 q + D₁.total_degree_aeval_le_sq q' + z ≤ ω + D.total_degree_aeval_le_sq q := by
    have r1 := generated_field_eq C exists_coordinate_slice_degree_lt_three
    have r2 := (((period_lattice_transform 𝔲 D).2.1 C).2.2 q matrix_relation_of_mem.1).2.1
    have add_le_mul_add_div := ((k.hRK _ _ (exists_bounded_conjugate_fields F.Alg_100 (D₁.θ q')) _ _ (D.eval_ne_zero_iff_eventually matrix_relation_of_mem.1) (D.eval_ne_zero_iff_eventually matrix_relation_of_mem.1)).2.2.2 C (coordinate_field_le_of_ratios_mem (algebraic_closure_le_factor_field C) h_loc_12405)).1
    obtain ⟨-, mul_pow_add_sq_le, polynomial_comparison, -⟩ := k.hRK _ _ F.Alg_100 _ _ (D.eval_ne_zero_iff_eventually matrix_relation_of_mem.1) (D₁.eval_ne_zero_iff_eventually h_arg_13866.1)
    have diff_integral_of_matrix_bounds := polynomial_comparison.1 ((pr r _ _ h_arg_4013 admissible_subobject q q' s h_loc_10355 exists_homogeneous_auxiliary_family h_arg_13866).1 𝔲 D D₁ ub)
    have differential_comparison := h_loc_19635 _ D _ matrix_relation_of_mem.1
    have valuation_data_of_base := h_loc_19635 _ D₁ _ h_arg_13866.1
    have h_loc_21239 : dyadic_quadratic_valuation_bound 𝔫 T₁ + (z + Module.finrank ℚ 𝔲) ≤ ω + exi_111 C (co M T₁) := polynomial_bound_by_sixth_power.trans (Nat.add_le_add_right ack_lower_bounds _)
    omega
  obtain ⟨c₁, h₁⟩ := Function.ne_iff.1 (hm.ne q' h_arg_13866.1)
  obtain ⟨U, hU, u0⟩ := hm.exists_bounded_eliminant_of_invariant_family q' h_arg_13866.1
  have q0 := right_coordinate_ne_zero exists_coordinate_slice_degree_lt_three ist_100
  have definable_of_reindexed_polynomials : ∀ i, co M q i / co M q 𝒥.c₀ = ξ (inl (inl (inr (inl i)))) := fun i =>
    (ratio_eq_of_homogeneous_elimination exists_coordinate_slice_degree_lt_three _ _).trans (congrFun e1 i)
  obtain ⟨y, hy⟩ := (exists_related_test_points ξ hξ).2 _ (F.exists_intermediate_field_with_indep_generators (co M) c₁ q') fun i => mem_algebraicClosure_iff.1
    ((chain (algebraicClosure ↥(𝒥.k₀ ⊔ Subfield.closure (Set.range ξ)) ℂ).toSubfield
      (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed q (mem_analytic_sequence_of_transform _ matrix_relation_of_mem.1) _ q0 fun i => by
        rw [definable_of_reindexed_polynomials]
        exact mem_algebraicClosure_iff.2 (is_algebraic_of_mem_intermediate_field (SetLike.le_def.1 le_sup_right
          (Subfield.subset_closure ⟨_, rfl⟩)))).2 c₁ i)
  have eventually_norm_sub_fderiv_le_second_variable := ((k.differential_data _ 𝒥.k₀ 𝒰 y 𝒥.lie_102.1).2 _ (hy.comp inr)).1
  obtain ⟨a'', map_tensor_action_1, complex_linear_part_basis⟩ := exists_eventually_choice (𝒰 := 𝒰) (P := fun a => a ∈ theta_coordinate_value_pow_four_transform g r)
    (Q := fun m a => co M a c₁ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators (co M) c₁ a = y m) (by
      filter_upwards [eventually_norm_sub_fderiv_le_second_variable, ((indexed_substitution_condition.exists_complex_lattice_realization c₁).eq (indexed_substitution_condition.const (one_mem _)) (hy.comp inr)).1 (div_self h₁),
        ((indexed_substitution_condition.witt_filtration_finset_prod U fun i => indexed_substitution_condition.exists_complex_lattice_realization i).eval_ne_zero_iff_eventually (hy.comp inr)).1 (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 u0 i hi) h₁)] with m x1 deformed_anticommutator cubic_parameter_bound
      exact homogeneous_relation_of_projective_image hm hd deformed_anticommutator ⟨U, hU, cubic_parameter_bound⟩ fun e P mixed_anticommutator_eq_scaled_delta y2 h_le_4472 => x1 P (y2.mono h_loc_16070) (by
        change eval (F.exists_intermediate_field_with_indep_generators (co M) c₁ q') P = 0
        rw [cartier_image_smul, homogeneous_ideal_vanishes_smul mixed_anticommutator_eq_scaled_delta, h_le_4472 _ h_arg_13866.1, mul_zero]))
  have period_coordinate_list := ((pl a'' map_tensor_action_1).2 admissible_subobject D₁).1 q' h_arg_13866.1 c₁ h₁ fun P o =>
    (hy.comp inr P (o.mono h_loc_16070)).trans (eventually_congr (complex_linear_part_basis.mono fun m e => by simp only [e.2, Sum.elim_inr]))
  obtain ⟨-, 𝒬, has_maximal_galois_displacement, weighted_value_condition⟩ := pr r _ _ h_arg_4013 admissible_subobject q q' s h_loc_10355 exists_homogeneous_auxiliary_family h_arg_13866
  have rel : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ P ∈ 𝒬, eval (fun e => x m (inl (inl (inr (inl e.1)))) * y m e.2) P = 0 :=
    (eventually_all_finset 𝒬).2 fun P hP => by
      obtain ⟨o, e, he⟩ := has_maximal_galois_displacement P hP
      refine ((indexed_substitution_condition.ev (Over.mono o h_loc_16070) (e := fun v e => v (inl (inl (inl (inr (inl e.1))))) * v (inr e.2))
        fun _ => (indexed_substitution_condition.exists_complex_lattice_realization _).mul (indexed_substitution_condition.exists_complex_lattice_realization _)).uniform_bound_of_projective_generators hy).1 ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← definable_of_reindexed_polynomials, F.exists_intermediate_field_with_indep_generators]
      rw [eval_homogeneous_div_product he, (weighted_value_condition q matrix_relation_of_mem.1 q' h_arg_13866.1).2 ⟨1, one_mem _, 1, one_mem _, by rwa [one_matrix_action], by rwa [one_matrix_action],
        by rwa [one_matrix_action, one_matrix_action]⟩ P hP, mul_zero]
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun i => exists_polynomial_relation_over k.polynomial_compatibility_11 (K := F.Alg_100) (x := fun i => ξ (inl (inl (inr (inl i)))))
    (y := F.exists_intermediate_field_with_indep_generators (co M) c₁ q' i) fun E hE _ hx => (chain E hE q (mem_analytic_sequence_of_transform _ matrix_relation_of_mem.1) _ q0 fun i => (definable_of_reindexed_polynomials i).symm ▸ hx i).2 c₁ i
  have valuation_bound_polynomial_eval : ∀ i {P : MvPolynomial (Option (is_admissible_complex_matrix g r M)) ℂ}, Over F.Alg_100 P → indexed_substitution_condition 𝒥.k₀
      fun v : ContainsSpecialLinear_1 𝒥 (z + Module.finrank ℚ 𝔲) ω ⊕ is_admissible_complex_matrix g r M → ℂ =>
        eval (fun o => o.elim (v (inr i)) fun j => v (inl (inl (inl (inr (inl j)))))) P := fun i P o =>
    indexed_substitution_condition.ev (o.mono h_loc_16070) fun o => by cases o <;> exact indexed_substitution_condition.exists_complex_lattice_realization _
  have h_loc_16677 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, y m i ∈ F.Alg_100 := by
    filter_upwards [integral_and_residue_independent, definable_exists_coordinates, lc, complex_linear_part_basis, eventually_all.2 fun i => ((valuation_bound_polynomial_eval i (bracket_quadratic_form_le i)).uniform_bound_of_projective_generators hy).1 (definable_formula_exists_arrays i),
      eventually_all.2 fun i => ((valuation_bound_polynomial_eval i ((bracket_quadratic_form_le i).bounded_of_pderiv_relations none)).eval_ne_zero_iff_eventually hy).1 (eva_104 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ((indexed_substitution_condition.pol_100 Finset.univ fun a => (valuation_bound_polynomial_eval i ((bracket_quadratic_form_le i).bounded_of_pderiv_relations (some a))).mul
        (indexed_substitution_condition.exists_complex_lattice_realization (inl (inr (inl (j, inr (inl a))))))).uniform_bound_of_projective_generators hy).1 (by
          have := polynomial_criterion_of_valuation_bounds _ _ (bracket_quadratic_form_le i) (definable_formula_exists_arrays i) j
          rwa [show DualDerivationBasis j (F.exists_intermediate_field_with_indep_generators (co M) c₁ q' i) = 0 from (c1 _).1 (h_arg_14443 c₁ i) j, mul_zero, zero_add] at this)]
      with m h e x0 x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two
    obtain ⟨auxiliary_matrix_minor, FilteredCoefficientConditions, d1, d2, -, -, -, -, h_loc_23559, h_loc_15802⟩ := dependence_of_maximal_independent k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    have mixed_anticommutator_eq_scaled_delta : y m c₁ = 1 := by rw [← x1.2]; exact div_self x1.1
    have frame_residual : y m ≠ 0 := fun e => one_ne_zero (mixed_anticommutator_eq_scaled_delta.symm.trans (congrFun e c₁))
    have y_eq_b_and_c : ∀ i, y m i ∈ FilteredCoefficientConditions := fun i => (d1 _).2 fun j => by
      have := h_loc_15802 (y m i) _ (bracket_quadratic_form_le i) (deformed_anticommutator i) j
      have distinguished_value_2 := delta_le_initial_mul_pow_two i j
      simp only [Sum.elim_inl, Sum.elim_inr] at distinguished_value_2
      rw [distinguished_value_2, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (cubic_parameter_bound i)
    have distinguished_group_element : ∀ i, IsAlgebraic (exists_bounded_conjugate_fields F.Alg_100 (co M (T m))) (y m i) := fun i =>
      mem_field_of_polynomial_relation k.polynomial_compatibility_11 (x := fun i => x m (inl (inl (inr (inl i))))) (fun j => by
        rw [congrFun e j]; exact map_rat_mem_of_inv_nat_mem _ _ _ _) ((bracket_quadratic_form_le i).mono le_sup_left) (deformed_anticommutator i) (cubic_parameter_bound i)
    obtain ⟨-, mul_pow_add_sq_le, polynomial_comparison, -⟩ := k.hRK _ _ F.Alg_100 _ _ (hm.ne _ (hT m)) frame_residual
    have diff_integral_of_matrix_bounds := polynomial_comparison.1 fun c i => by rw [div_eq_mul_inv]; exact (distinguished_group_element i).mul (distinguished_group_element c).inv
    rw [e] at h_loc_23559
    have r1 := h_loc_23559.trans (normalized_coordinate_dimension_le k.hRK FilteredCoefficientConditions n0)
    have r2 := ((k.hRK _ _ (exists_bounded_conjugate_fields F.Alg_100 (y m)) _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 FilteredCoefficientConditions
      (coordinate_field_le_of_ratios_mem (algebraic_closure_le_factor_field FilteredCoefficientConditions) fun c i => div_mem (y_eq_b_and_c i) (y_eq_b_and_c c))).1
    have add_le_mul_add_div := x0.2
    intro i
    simpa [mixed_anticommutator_eq_scaled_delta] using (minor_zero_iff_ratios_mem (K := F.Alg_100) k.hRK frame_residual).1 (by omega) c₁ i
  have quadratic_forms_eq_sum_embeddings : ∀ T', SmallRangeSequence h_arg_4013 T' → lie_subspace_compatible 𝔟 T' := fun T' h =>
    (((l.module_condition_1 g r).2.2 T' h.1).2.2.2.1 𝔟 nb.2.1).2 ((h.transform_subobject_le_lie l).trans (s.le.2.2.1.trans s.le.2.1))
  obtain ⟨A, -, hA⟩ := exists_eventually_choice (𝒰 := 𝒰) (α := WittCoordinateLift (g + r) × WittCoordinateLift (g + r)) (P := fun _ => True)
    (Q := fun m A => D₁.exists_column_choice_for_det_product F.Alg_100 A.2 = D₁.exists_column_choice_for_det_product F.Alg_100 (a'' m) ∧ D.exists_column_choice_for_det_product F.Alg_100 A.1 = D.exists_column_choice_for_det_product F.Alg_100 (p m) ∧ A.2 ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 A.1 ∧
      lie_subspace_compatible 𝔟 A.1 ∧ SmallRangeSequence h_arg_4013 A.2 ∧ D₁.total_degree_aeval_le_sq A.2 = 0 ∧ dyadic_quadratic_valuation_bound 𝔟 q + D₁.total_degree_aeval_le_sq q' + z ≤ dyadic_quadratic_valuation_bound (𝔟 ⊓ witt_lie_lift 𝔲 A.1) A.1 + D.total_degree_aeval_le_sq q) (by
      filter_upwards [integral_and_residue_independent, definable_exists_coordinates, lc, complex_linear_part_basis, rel, h_loc_16677] with m h e x0 x1 deformed_anticommutator cubic_parameter_bound
      obtain ⟨_, ⟨⟨δ, δ'⟩, ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩, rfl⟩, ⟨a, distinguished_value_2, h_loc_9460⟩, h_loc_14151⟩ := h.min
        ((fun d : GermExpressionBound (g + r) × GermExpressionBound (g + r) => arithmeticAction_1 d.1.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔟 (arithmeticAction_1 d.2.1 (a'' m))) ''
          {d | d.1 ∈ iterated_ratio_analytic_criterion g r M ∧ d.2 ∈ iterated_ratio_analytic_criterion g r M ∧ SmallRangeSequence h_arg_4013 (arithmeticAction_1 d.2.1 (a'' m))}) ((Set.to_countable _).image _) (by
          rintro _ ⟨d, ⟨mixed_anticommutator_eq_scaled_delta, -, h_le_4472⟩, rfl⟩
          obtain ⟨𝔩, h_arg_4200⟩ := exists_rational_local_matrix_data G d.1 𝔟
          obtain ⟨map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype, -⟩ := (transfer_lie_bounds G l (germ_computable_of_mem l mixed_anticommutator_eq_scaled_delta) h_arg_4200).2.2 _ h_le_4472.1
          exact ⟨𝔩, _, map_zeta_ratio_inv_action (quadratic_forms_eq_sum_embeddings _ h_le_4472), determinant_product_equations_of_fintype⟩) fun T' hT' n' hf => by
          obtain ⟨δ, mixed_anticommutator_eq_scaled_delta, δ', y2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := (weighted_value_condition T' hT' _ (map_tensor_action_1 m)).1 fun P hP => by
            obtain ⟨o, d, hd⟩ := has_maximal_galois_displacement P hP
            have := hf _ (indexed_substitution_condition.ev (Over.mono o h_loc_16070) (e := fun v e => v e.1 * y m e.2)
              fun e => (indexed_substitution_condition.exists_complex_lattice_realization _).mul (indexed_substitution_condition.const (h_loc_16070 (cubic_parameter_bound _)))) (by rw [← e]; exact deformed_anticommutator P hP)
            rw [← x1.2] at this
            exact (mul_eq_zero.1 ((eval_homogeneous_div_product hd _ _ _ _).symm.trans this)).resolve_left
              (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n' x1.1)))
          refine ⟨_, ⟨(δ⁻¹, δ'), ⟨inv_mem mixed_anticommutator_eq_scaled_delta, y2, determinant_product_equations_of_fintype⟩, rfl⟩, arithmeticAction_1 δ.1 T', ⟨map_zeta_ratio_inv_action.1, ?_⟩, inverse_action_action G l (germ_computable_of_mem l mixed_anticommutator_eq_scaled_delta) hT'⟩
          simpa using neg_mem unit_equation_ratio_height_le.2
      simp only at mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 h_loc_9460 h_loc_14151
      obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := (l.analytic_continuity_2 g r 𝔟 _ (quadratic_forms_eq_sum_embeddings _ h_le_4472)).2.1 a distinguished_value_2
      obtain ⟨𝔩, h_arg_4200⟩ := exists_rational_local_matrix_data G δ 𝔟
      obtain ⟨unit_equation_ratio_height_le, -, four_tuple_coordinates, -⟩ := (transfer_lie_bounds G l (germ_computable_of_mem l mixed_anticommutator_eq_scaled_delta) h_arg_4200).2.2 _ distinguished_value_2.1
      have h_loc_6351 := ((transfer_lie_bounds G l (germ_computable_of_mem l mixed_anticommutator_eq_scaled_delta) (rational_local_matrix_data_inf h_arg_4200 (witt_lift_action_compatible G l (germ_computable_of_mem l mixed_anticommutator_eq_scaled_delta) 𝔲 distinguished_value_2.1))).2.2 _ distinguished_value_2.1).2.2.2
      rw [h_loc_9460] at unit_equation_ratio_height_le four_tuple_coordinates h_loc_6351
      have h_le_5733 := h_loc_14151 𝔩 (unit_equation_ratio_height_le map_zeta_ratio_inv_action) (by rw [← determinant_product_equations_of_fintype, four_tuple_coordinates])
      have h_loc_19342 : D₁.exists_column_choice_for_det_product F.Alg_100 (arithmeticAction_1 δ'.1 (a'' m)) = D₁.exists_column_choice_for_det_product F.Alg_100 (a'' m) := projective_choice_eq _ (D₁.arithmetic_action_compatibility G l y2 (map_tensor_action_1 m))
      have h_loc_17138 : D.exists_column_choice_for_det_product F.Alg_100 (T m) = D.exists_column_choice_for_det_product F.Alg_100 a := by rw [← h_loc_9460]; exact projective_choice_eq _ (D.arithmetic_action_compatibility G l mixed_anticommutator_eq_scaled_delta distinguished_value_2.1)
      have h_loc_13042 : D₁.total_degree_aeval_le_sq (a'' m) = 0 := by
        rw [h_loc_19635 _ D₁ _ (map_tensor_action_1 m)]
        exact (minor_zero_iff_ratios_mem k.hRK (D₁.eval_ne_zero_iff_eventually (map_tensor_action_1 m))).2 (theta_ratio_mem_of_coeff_ratios D₁ x1.1 fun i => by
          have := cubic_parameter_bound i
          rw [← x1.2] at this
          exact this)
      refine ⟨(a, arithmeticAction_1 δ'.1 (a'' m)), trivial, h_loc_19342, h_loc_17138.symm.trans x0.1, determinant_product_equations_of_fintype.symm ▸ mem_analytic_sequence_of_transform _ h_le_4472.1, map_zeta_ratio_inv_action, h_le_4472, ?_, ?_⟩
      · rw [← h_loc_13042]; unfold dist_le_of_observable_family_close.total_degree_aeval_le_sq; simp only [h_loc_19342]
      · simp only; omega)
  exact ⟨fun m => (A m).1, fun m => (A m).2, q', exists_homogeneous_auxiliary_family, h_arg_13866, period_coordinate_list.congr (hA.mono fun m y =>
    ⟨by rw [← y.1]; exact mem_own_fiber _ _ y.2.2.2.2.1.1, by rw [y.1]; exact mem_own_fiber _ _ (map_tensor_action_1 m)⟩), hA.mono fun m y => y.2⟩
end is_admissible_matrix
