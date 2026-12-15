import P.InseparableResidueComparison_M45289
import P.ExistsRightInverseMinorBound_M62866

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

namespace ProjectiveVarieties_1.E.binary_polynomial_absolute_value_condition

variable {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : matrix_coordinate_polynomial s N K}

theorem growth_subalgebra_mono {c c' : ℕ} {H H' : ℝ} (l : c ≤ c') (l' : H ≤ H') : matrix_polynomial_height_bound c H F → matrix_polynomial_height_bound c' H' F :=
  fun ⟨L, ist_101, ite_101, ite_102, g, h1, h2⟩ => ⟨L, ist_101, ite_101, ite_102, g, h1.trans l, fun α => local_growth_of_touching_minorant l' (h2 α)⟩

omit [NumberField K] in
theorem exists_limit_polynomial_system [CharZero K] (o : ReductionAndAtlasHypotheses) (integral_and_residue_independent : field_valuation_estimate) (gi : cone_transform_iff_weighted_fiber_estimates) (g : cone_transform_condition n d a b F) (φ : K →+* ℂ) {T e' : ℕ} (y : Fin T → K) (h : coordinate_polynomial_bound (exists_uniform_residue_bound y) (N - (n + 1)) e' F) :
    ∃ G : Fin (s + 1) → is_polynomial_map N ℂ, analytic_germ_comparison_1 G = map φ F ∧ (∀ j, (G j).totalDegree ≤ d) ∧ (∀ k, WeightedFiberEstimate n d a b k G) ∧ coordinate_polynomial_bound (exists_uniform_residue_bound (φ ∘ y)) (N - (n + 1)) e' (analytic_germ_comparison_1 G) := by
  have g' := ((o.finite_field_condition_2 s N n d a b K F).2 ℂ φ).2 g
  obtain ⟨G, h_loc_16674, hG⟩ := o.polynomial_continuity_7 s N n d a b ℂ _ g'
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  refine ⟨G, h_loc_16674.symm, fun j => (hom j).totalDegree_le, (gi s N n d a b G hom).1 (h_loc_16674 ▸ g'), ?_⟩
  have := (integral_and_residue_independent s N _ d e' K ℂ φ F g.multiadditive_extension).1 _ h
  rwa [exists_uniform_residue_bound, Set.image_insert_eq, map_zero, ← Set.range_comp, h_loc_16674] at this

theorem log_height_ratio_le (o : ReductionAndAtlasHypotheses) (e : EffectiveHeightTransferHypotheses) (integral_and_residue_independent : field_valuation_estimate) : cone_transform_iff_weighted_fiber_estimates → dedekind_domain_condition → matrix_polynomial_height_from_uniform_data → primitive_recursive_relation_height_bound → has_primitive_code modular_divisibility_condition → ideal_arithmetic_condition := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, SurjectiveParabolicLieEndomorphism⟩ ⟨E, pE, curve_point_vanishing_of_fiber_hypotheses, h3, binary_cubic_covariant⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.primitive_recursive _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.primitive_recursive _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have eventually_one_le_weighted_norm_sq : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have bounded_projection_weight : Computable fun u => cm u * (1 + 1) + ((curve_point_vanishing_of_fiber_hypotheses u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.primitive_recursive _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, bounded_projection_weight.comp eventually_one_le_weighted_norm_sq, fun σ s N n d a b K _ _ F sz a0 g exi_122 M M0 g_of_lefschetz_and_symmetric_operators => ?_⟩
  obtain ⟨H, H0, hH⟩ := exi_138 o.logarithmic_height_condition_8 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH g_of_lefschetz_and_symmetric_operators
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_loc_16674, bounded_relation_complexity_comp, ap, gc'⟩ := exists_limit_polynomial_system o integral_and_residue_independent gi g φ y gc
  obtain ⟨k, finite_intersection_property, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (bounded_relation_complexity_comp j).trans (by omega)⟩
  obtain ⟨p, exists_integral_regular_representation, τ', trace_mul_nilpotent_eq_zero, mv⟩ := P ⟨a0, exi_122⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_arg_14074⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 trace_mul_nilpotent_eq_zero
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := binary_cubic_covariant u k p _ _ K y τ (by omega) exists_integral_regular_representation (Nat.mul_pos M0 d.factorial_pos) h_arg_14074 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have exists_minor_with_bounded_coordinates_1 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact growth_subalgebra_mono (Nat.mul_le_mul_right _ (by omega)) ((e.log_exp_condition (cm u) _ _ _ 1 _ 1 r1 exists_minor_with_bounded_coordinates_1).2.2.2.2.2.2.1 (one_mul _).ge).1
    (SurjectiveParabolicLieEndomorphism u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (exists_minor_with_bounded_coordinates_1.trans (e.log_exp_condition _ 0 _ 0 0 _ 1 r1 exists_minor_with_bounded_coordinates_1).1) (h_loc_16674 ▸ mv) fun i =>
      local_growth_of_touching_minorant ((Real.exp_le_exp.2 (ht i)).trans (up e.log_exp_condition (curve_point_vanishing_of_fiber_hypotheses u) r1 M0 D1 (u := u) (by omega))) (o.logarithmic_height_condition_8 K _).1)

theorem place_mul_norm_pow_le_one (o : ReductionAndAtlasHypotheses) (e : EffectiveHeightTransferHypotheses) (integral_and_residue_independent : field_valuation_estimate) : number_field_ideal_hypothesis_1 → cone_transform_iff_weighted_fiber_estimates → dedekind_domain_condition → matrix_polynomial_height_from_uniform_data → dedekind_divisibility_condition → finite_ball_dedekind_arithmetic_condition → has_primitive_code modular_divisibility_bound_1 → matrix_height_bound_of_power_majorant := by
  rintro local_congruence_of_intertwining gi ⟨c1, h1, H1⟩ ⟨cm, hm, SurjectiveParabolicLieEndomorphism⟩ tt ⟨E, pE, curve_point_vanishing_of_fiber_hypotheses, h3, binary_cubic_covariant⟩ fd J blo_104
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.primitive_recursive _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.primitive_recursive _ _).2 a b).2.1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((e.primitive_recursive _ _).2 a b).2.2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have isa_101 : Computable fun u => u * (3 * (u * (2 * u) ^ u)) := mu i0 (mu (cs 3) (mu i0 (exists_uniform_valuation_bound_of_is_algebraic (mu (cs 2) i0) i0)))
  obtain ⟨s2, h_loc_22604, e2⟩ : ∃ s2 : ℕ → ℕ, Computable s2 ∧ ∀ u, s2 u = u + u * (3 * (u * (2 * u) ^ u)) * J (cm u + u) * (2 * u) ^ cm u + u * (3 * (u * (2 * u) ^ u)) :=
    ⟨_, ad (ad i0 (mu (mu isa_101 (blo_104.comp (ad hm i0))) (exists_uniform_valuation_bound_of_is_algebraic (mu (cs 2) i0) hm))) isa_101, fun _ => rfl⟩
  obtain ⟨c2, h2, H2⟩ := fd (fun s k => E (s2 (s + k))) ((pE.comp h_loc_22604).comp Primrec.nat_add.to_comp).to₂
  obtain ⟨W, bounded_projection_weight, mem_sup_multiples_iff, has_lift⟩ := local_congruence_of_intertwining (fun u => cm u * (1 + 1) + ((curve_point_vanishing_of_fiber_hypotheses (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 + u)
    (ad (ad (ad (mu hm (cs _)) (ad (ad (mu (ad (ad (h3.comp h_loc_22604) (cs 1)) (cs 1)) (cs _)) (ad (ad ((e.primitive_recursive _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)) i0)
  have exists_trace_normalized_projection_data : Computable fun σ => σ + c1 σ + c1 σ := ad (ad i0 h1) h1
  refine ⟨fun σ => W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)), bounded_projection_weight.comp (ad exists_trace_normalized_projection_data (h2.comp exists_trace_normalized_projection_data)), fun σ s N n d a b K _ _ F sz a0 g exi_122 derivation_residue_set M H M0 H0 g_of_lefschetz_and_symmetric_operators hH => ?_⟩
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH g_of_lefschetz_and_symmetric_operators
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_loc_16674, bounded_relation_complexity_comp, ap, gc'⟩ := exists_limit_polynomial_system o integral_and_residue_independent gi g φ y gc
  obtain ⟨k, finite_intersection_property, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (bounded_relation_complexity_comp j).trans (by omega)⟩
  obtain ⟨p, exists_integral_regular_representation, τ', trace_mul_nilpotent_eq_zero, mv⟩ := P ⟨a0, exi_122⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_arg_14074⟩ := (tt _ K ℂ φ _ k p y τ').1 trace_mul_nilpotent_eq_zero
  have lc := (has_lift _).trans (mem_sup_multiples_iff (Nat.add_le_add_left finite_intersection_property (σ + c1 σ + c1 σ)))
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c1 σ + c1 σ + k := ⟨_, rfl⟩
  beta_reduce at h_arg_14074 lc ⊢
  rw [← hu] at h_arg_14074 lc
  generalize W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)) = c at lc ⊢
  have ht := binary_cubic_covariant (s2 u) k _ p _ K y τ (by rw [e2]; omega) (Nat.mul_pos M0 d.factorial_pos) h_arg_14074 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have exists_minor_with_bounded_coordinates_1 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  refine ⟨cm u + u, by omega, by omega, fun H' h_arg_5687 hJ' => ?_⟩
  have exists_uniform_power_eq : finrank ℚ K ≤ u := by omega
  have eventually_one_le_weighted_norm_sq : c1 σ ≤ u := by omega
  have auxiliary_polynomial_substitution_1 := fun i => log_height_le_of_size_bound o.logarithmic_height_condition_8 (hy i).1
  have U := up e.log_exp_condition (curve_point_vanishing_of_fiber_hypotheses (s2 u) + 1) r1 M0 D1 (d := d) (u := u) (by omega)
  have vector_submodule_of_matrix := exists_minor_with_bounded_coordinates_1.trans (e.log_exp_condition ((curve_point_vanishing_of_fiber_hypotheses (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) 0 _ 0 0 _ 1 r1 exists_minor_with_bounded_coordinates_1).1
  have differential_field_condition_11 := ((e.log_exp_condition (cm u) ((curve_point_vanishing_of_fiber_hypotheses (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) _ _ 1 _ 1 r1 exists_minor_with_bounded_coordinates_1).2.2.2.2.2.2.1 (one_mul _).ge).1.trans
    ((e.log_exp_condition _ c _ _ 0 _ _ r1 exists_minor_with_bounded_coordinates_1).2.2.1 (by omega) le_rfl le_rfl)
  refine growth_subalgebra_mono (Nat.mul_le_mul_right _ (by omega)) ((coordinate_derivative_of_simple_root r1 h_arg_5687).1.trans_le (mul_le_mul_of_nonneg_right differential_field_condition_11 (by positivity)))
    (SurjectiveParabolicLieEndomorphism u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (one_le_mul_of_one_le_of_one_le vector_submodule_of_matrix (coordinate_derivative_of_simple_root (B := 1) r1 h_arg_5687).2) (h_loc_16674 ▸ mv) fun i =>
      local_growth_of_touching_minorant (fin r1 exists_uniform_power_eq eventually_one_le_weighted_norm_sq H0 h_arg_5687 D1 hJ' auxiliary_polynomial_substitution_1 U ((ht i).trans_eq (by rw [← e2]))) (o.logarithmic_height_condition_8 K _).1)

end ProjectiveVarieties_1.E.binary_polynomial_absolute_value_condition
