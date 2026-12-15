import P.ExistsUniformTraceBound_M80489

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace estimate_le_of_index_le.FiniteEnumeration_17
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.ConvexCoordinateChart.period_endomorphism_algebra
variable {Γ : BoundedCoefficientFamily} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {P : Γ.α → Prop} {F G H : Γ.α → ℂ} {n : Γ.α → ℕ}
theorem determinant_equations_of_local_bounds (Γ : BoundedCoefficientFamily) (z : (U Γ).α) : (U Γ).arr z 1 = z.2 () := (interleave_odd (Γ.arr z.1) (Function.extend cd z.2 0) 0).trans (exists_separating_vanishing_polynomial z.2)
theorem le_sub_inv_mul_of_margin (Γ : BoundedCoefficientFamily) (z : (U Γ).α) : (U Γ).arr z 3 = 0 := (interleave_odd (Γ.arr z.1) (Function.extend cd z.2 0) 1).trans (definable_exists_bounded_degree z.2)
theorem exists_adjoin_generator_smul_sq (Γ : BoundedCoefficientFamily) (z : (U Γ).α) (n : ℕ) : (U Γ).arr z (2 * n) = Γ.arr z.1 n := interleave_even_1 (Γ.arr z.1) (Function.extend cd z.2 0) n
theorem exi_200 (t : ℕ → ℂ) (c : ℕ) : (t ∘ fun m => if m = 1 then c else m + 1) 0 =
    (t ∘ fun m => if m = 1 then c else m + 1) 1 + (t ∘ fun m => if m = 1 then c else m + 1) 2 ↔ t 1 = t c + t 3 := by simp
namespace K
variable (k : K)
include k
theorem definable_ternary_relation (R : ℂ → ℂ → ℂ → Prop) (hR : Γ.L.G fun _ t => R (t 0) (t 1) (t 2)) (hF : IsTerm Γ F) (hG : IsTerm Γ G) (hH : IsTerm Γ H) :
    DefinableFormula Γ fun a => R (F a) (G a) (H a) := by
  have h : DefinableFormula (U (U (U Γ))) fun z => R (z.2 ()) (z.1.2 ()) (z.1.1.2 ()) := by
    refine ⟨_, Γ.L.exists_polynomial_lift_with_support _ id _ hR .id projection_eq_of_bracket_eq_zero, fun z => ?_⟩
    have e0 : (U (U (U Γ))).arr z 1 = z.2 () := determinant_equations_of_local_bounds (U (U Γ)) z
    have e1 : (U (U (U Γ))).arr z 2 = z.1.2 () := (exists_adjoin_generator_smul_sq (U (U Γ)) z 1).trans (determinant_equations_of_local_bounds (U Γ) z.1)
    have e2 : (U (U (U Γ))).arr z 4 = z.1.1.2 () := (exists_adjoin_generator_smul_sq (U (U Γ)) z 2).trans ((exists_adjoin_generator_smul_sq (U Γ) z.1 1).trans (determinant_equations_of_local_bounds Γ z.1.1))
    exact (Iff.of_eq (congr (congr (congrArg R e0.symm) e1.symm) e2.symm) :)
  exact (k.closed_of_homogeneous_reparametrization (k.closed_of_homogeneous_reparametrization (k.closed_of_homogeneous_reparametrization h (k.exists_nonarchimedean_approximation (k.exists_nonarchimedean_approximation hF))) (k.exists_nonarchimedean_approximation hG)) hH :)
theorem bounded_relation_complexity_of_section_coordinate (hF : IsTerm Γ F) (hG : IsTerm Γ G) (hH : IsTerm Γ H) : DefinableFormula Γ fun a => F a = G a + H a := (k.definable_ternary_relation (fun x y z => x = y + z) Γ.L.add hF hG hH :)
theorem matrix_map_mul_1 (hF : IsTerm Γ F) (hG : IsTerm Γ G) (hH : IsTerm Γ H) : DefinableFormula Γ fun a => F a = G a * H a := (k.definable_ternary_relation (fun x y z => x = y * z) Γ.L.mul hF hG hH :)
theorem add (hF : IsTerm Γ F) (hG : IsTerm Γ G) : IsTerm Γ fun a => F a + G a := (k.bounded_relation_complexity_of_section_coordinate (k.exists_complex_lattice_realization Γ) (k.exists_nonarchimedean_approximation hF) (k.exists_nonarchimedean_approximation hG) :)
theorem mul (hF : IsTerm Γ F) (hG : IsTerm Γ G) : IsTerm Γ fun a => F a * G a := (k.matrix_map_mul_1 (k.exists_complex_lattice_realization Γ) (k.exists_nonarchimedean_approximation hF) (k.exists_nonarchimedean_approximation hG) :)
theorem abs_val_form_le (hF : IsTerm Γ F) (hG : IsTerm Γ G) : IsTerm Γ fun a => F a - G a :=
  symplectic_similitude_restriction (k.bounded_relation_complexity_of_section_coordinate (k.exists_nonarchimedean_approximation hF) (k.exists_complex_lattice_realization Γ) (k.exists_nonarchimedean_approximation hG)) fun _ => eq_sub_iff_add_eq.trans eq_comm
theorem exists_bounded_local_ideal_expansion (Γ : BoundedCoefficientFamily) : IsTerm Γ fun _ => 0 := symplectic_similitude_restriction (k.bounded_relation_complexity_of_section_coordinate (k.exists_complex_lattice_realization Γ) (k.exists_complex_lattice_realization Γ) (k.exists_complex_lattice_realization Γ)) fun _ => left_eq_add.symm
theorem tendsto_of_flat_valuation_transfer (Γ : BoundedCoefficientFamily) : IsTerm Γ fun _ => 1 :=
  symplectic_similitude_restriction (k.eve_100 (k.matrix_map_mul_1 (k.exists_complex_lattice_realization Γ) (k.exists_complex_lattice_realization Γ) (k.exists_complex_lattice_realization Γ)) (k.prime_power_window_not (k.bounded_relation_complexity_of_section_coordinate (k.exists_complex_lattice_realization Γ) (k.exists_complex_lattice_realization Γ) (k.exists_complex_lattice_realization Γ)))) fun _ => unique_rank_iff _
theorem exists_places_discriminant_bound [DecidablePred P] (h : DefinableFormula Γ P) (hF : IsTerm Γ F) (hG : IsTerm Γ G) : IsTerm Γ fun a => if P a then F a else G a :=
  symplectic_similitude_restriction (k.adjoint_rationality_of_fixed_field (k.definable_of_prime_presentations (k.exists_bounded_conjugate_cocharacter Γ) h) (k.eq (k.exists_complex_lattice_realization Γ) (k.exists_nonarchimedean_approximation hF)) (k.eq (k.exists_complex_lattice_realization Γ) (k.exists_nonarchimedean_approximation hG))) fun _ => ite_congr_of_iff _ _ _
theorem auxiliary_quartic_bounds (hn : GeometricallyPrimeLinearPresentation Γ n) : IsTerm Γ fun a => Γ.arr a (n a) := by
  obtain ⟨g, hg, e⟩ := hn
  refine ⟨_, Γ.L.exists_polynomial_lift_with_support _ id _ Γ.L.add .id (theta_polynomial_criterion hg), fun z => ?_⟩
  have e1 : (U Γ).arr z (2 * g (Γ.enc z.1)) = Γ.arr z.1 (n z.1) := (exists_adjoin_generator_smul_sq Γ z _).trans (congrArg (Γ.arr z.1) (e z.1).symm)
  refine Iff.trans ?_ (exi_200 ((U Γ).arr z) (2 * g (Γ.enc z.1))).symm
  show z.2 () = Γ.arr z.1 (n z.1) ↔ _
  rw [determinant_equations_of_local_bounds, e1, le_sub_inv_mul_of_margin, add_zero]

theorem reindex_sigma_compatibility [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) (hn : GeometricallyPrimeLinearPresentation Γ n) (s : ∀ a, ℕ → ι a → ℂ) (ψ : ∀ a, ℕ → (ι a → ℂ) → ι a → ℂ)
    (h0 : IsTerm (Γ.reindex_sigma_of_admissible ι) fun z => s z.1 0 z.2)
    (hψ : IsTerm (((N Γ).valuation_nat_eq_one_of_comap_eq fun z => ι z.1).reindex_sigma_of_admissible fun z => ι z.1.1) fun w => ψ w.1.1.1 w.1.1.2 w.1.2 w.2)
    (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : IsTerm (Γ.reindex_sigma_of_admissible ι) fun z => s z.1 (n z.1) z.2 := by
  have n1 : GeometricallyPrimeLinearPresentation Γ fun a => n a + 1 := special_linear_family_bound hn _ .succ fun _ => rfl
  have h_loc_951 := k.sum_vanishes_iff_on_uniqueness_sets (k.aeval_mem_span_of_quotient_span n1) t
  have image_mem_of_dual_frames := k.aeval_preserves_congruence Γ fun a => Fin (n a + 1) × ι a
  have vA := k.abs_sum_le_of_forall_le Γ fun a => Fin (n a + 1) × ι a
  have init : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a) fun z => ∀ l, z.2 (0, l) = s z.1 0 l := by
    have d := k.derivative_transformed_section (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a) fun z => ι z.1
    have e : IsHypersurfacePresentation ((Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a).reindex_sigma_of_admissible fun z => ι z.1) fun w => (0 : Fin (n w.1.1 + 1)) := adjoin_right_coordinate_eq_one _ fun _ => rfl
    exact (k.definable_forall_of_hypersurface_presentations (k.lie_projection_bound_mono image_mem_of_dual_frames t) (k.eq (k.is_term_eval_section vA (k.homogeneous_relation_matrix (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a) fun z => ι z.1) (k.exi_114 e d)) (k.homogeneous_eval_ne_zero_and_place h0 image_mem_of_dual_frames)) :)
  have step : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a) fun z => ∀ w : Fin (n z.1) × ι z.1,
      z.2 (w.1.succ, w.2) = ψ z.1 w.1 (fun l => z.2 (w.1.castSucc, l)) w.2 := by
    have mul_pair_indexed_matrix_apply := k.homogeneous_relation_matrix (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1
    obtain ⟨d1, d2⟩ := k.valuation_unit_criterion (k.derivative_transformed_section (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1)
    have e1 := special_linear_family_bound d1 (fun w => w.2.1.succ) .succ fun w => Fin.val_succ w.2.1
    have e2 := special_linear_family_bound d1 (fun w => w.2.1.castSucc) .id fun _ => rfl
    have spe_100 := special_linear_family_bound d1 (fun w => (w.2.1 : ℕ)) .id fun _ => rfl
    have polynomial_scale_index := k.homogeneous_relation_matrix ((Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a).reindex_sigma_of_admissible fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1
    have Y := k.is_term_eval_section vA (k.com_124 mul_pair_indexed_matrix_apply polynomial_scale_index)
      (k.exi_114 (k.det_eq_vandermonde_sum polynomial_scale_index e2) (k.derivative_transformed_section ((Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a + 1) × ι a).reindex_sigma_of_admissible fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1))
    have Z := k.reindexed_term_comparison (Γ := N Γ) (fun z => ι z.1) (k.lie_projection_bound_mono (k.homogeneous_relation_matrix Γ fun _ => ℕ) t) hψ (k.exists_map_of_cone_preserving (fun _ => ℕ) (k.com_124 image_mem_of_dual_frames mul_pair_indexed_matrix_apply) spe_100) Y d2
    exact (k.definable_forall_of_hypersurface_presentations (k.lie_projection_bound_mono image_mem_of_dual_frames (k.sum_vanishes_iff_on_uniqueness_sets (k.aeval_mem_span_of_quotient_span hn) t)) (k.eq (k.is_term_eval_section vA mul_pair_indexed_matrix_apply (k.exi_114 e1 d2)) Z) :)
  have m0 := k.stable_under_fiber_extension (k.homogeneous_relation_matrix Γ ι) fun _ => Unit
  have m1 := k.scaled_det_eq_of_mem_span (fun a => Fin (n a + 1) × ι a) m0
  have dot_product_singleton_words := k.aeval_preserves_congruence (U (Γ.reindex_sigma_of_admissible ι)) fun z => Fin (n z.1.1 + 1) × ι z.1.1
  have e1 := special_linear_family_bound (k.det_eq_vandermonde_sum (k.com_124 m0 dot_product_singleton_words) hn) (fun z => Fin.last (n z.1.1.1)) .id fun _ => rfl
  have e2 := k.det_eq_vandermonde_sum (k.com_124 (k.exists_bounded_conjugate_cocharacter (Γ.reindex_sigma_of_admissible ι)) dot_product_singleton_words) (k.derivative_transformed_section Γ ι)
  have A := k.definable_forall_complex_coordinates (k.lie_projection_bound_mono m0 h_loc_951) (k.projective_point_condition_mono (k.definable_of_prime_presentations m1 (k.eve_100 init step)) (k.eq (k.coordinate_field_condition_matrix dot_product_singleton_words (k.exists_complex_lattice_realization (Γ.reindex_sigma_of_admissible ι))) (k.is_term_eval_section vA m1 (k.exi_114 e1 e2))))
  exact symplectic_similitude_restriction A fun z => exists_recursive_complex_array (n z.1.1) (s z.1.1) (ψ z.1.1) (hs z.1.1) (z.2 ()) z.1.2
theorem is_term_rec (hn : GeometricallyPrimeLinearPresentation Γ n) (s : Γ.α → ℕ → ℂ) (ψ : Γ.α → ℕ → ℂ → ℂ) (h0 : IsTerm Γ fun a => s a 0)
    (hψ : IsTerm (U (N Γ)) fun z => ψ z.1.1 z.1.2 (z.2 ())) (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : IsTerm Γ fun a => s a (n a) :=
  (k.is_term_eval_section (k.reindex_sigma_compatibility (k.local_condition_of_not_dvd Γ) hn (fun a m _ => s a m) (fun a m y _ => ψ a m (y ())) (k.coordinate_field_condition_matrix (k.homogeneous_relation_matrix Γ fun _ => Unit) h0 :)
    (k.coordinate_field_condition_matrix (k.homogeneous_relation_matrix (U (N Γ)) fun _ => Unit) hψ :) fun a m => funext fun _ => hs a m) (k.mid Γ)
    (adjoin_right_coordinate_eq_one (Γ := Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem pow (hF : IsTerm Γ F) (hn : GeometricallyPrimeLinearPresentation Γ n) : IsTerm Γ fun a => F a ^ n a :=
  k.is_term_rec hn (fun a m => F a ^ m) (fun a _ u => u * F a) (matrix_reduction_of_auxiliary_bounds (k.tendsto_of_flat_valuation_transfer Γ) fun _ => pow_zero _)
    (k.mul (k.exists_complex_lattice_realization (N Γ)) (k.exists_nonarchimedean_approximation (k.coordinate_field_condition_matrix (k.homogeneous_relation_matrix Γ fun _ => ℕ) hF)) :) fun _ _ => pow_succ _ _
theorem linear_differential_operator_identity (hn : GeometricallyPrimeLinearPresentation Γ n) : IsTerm Γ fun a => (n a : ℂ) :=
  k.is_term_rec hn (fun _ m => (m : ℂ)) (fun _ _ u => u + 1) (matrix_reduction_of_auxiliary_bounds (k.exists_bounded_local_ideal_expansion Γ) fun _ => Nat.cast_zero)
    (k.add (k.exists_complex_lattice_realization (N Γ)) (k.tendsto_of_flat_valuation_transfer (U (N Γ))) :) fun _ m => Nat.cast_succ m
theorem int {z : Γ.α → ℤ} (h : IsHypersurfacePresentation Γ z) : IsTerm Γ fun a => (z a : ℂ) := by
  have a := k.num.2.1 Γ z h
  have b := k.exists_places_discriminant_bound (k.derivation_eighth_power_sum h (k.num.1 Γ _ _ a a).2.2.1) (k.linear_differential_operator_identity a) (k.abs_val_form_le (k.exists_bounded_local_ideal_expansion Γ) (k.linear_differential_operator_identity a))
  exact matrix_reduction_of_auxiliary_bounds b fun a => int_cast_eq_signed_nat_abs (z a)
section
variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) {x : ∀ a, ι a → ℂ} (hx : complex_coordinate_condition Γ x)
include t hx
theorem ext (c : ℂ) (hc : IsTerm (U (N Γ)) fun _ => c) : IsTerm (N Γ) fun z => Function.extend cd (x z.1) (fun _ => c) z.2 := by
  have m0 := k.stable_under_fiber_extension (k.homogeneous_relation_matrix Γ fun _ => ℕ) fun _ => Unit
  have m1 := k.homogeneous_relation_matrix (U (N Γ)) fun z => ι z.1.1
  have e1 := special_linear_family_bound (k.derivative_transformed_section (U (N Γ)) fun z => ι z.1.1) (fun w => cd w.2) .id fun _ => rfl
  have e := k.derivation_eighth_power_sum e1 (k.det_eq_vandermonde_sum (k.com_124 (k.exists_bounded_conjugate_cocharacter (N Γ)) m1) (k.derivative_transformed_section Γ fun _ => ℕ))
  have A := k.eve_100 (k.definable_forall_of_hypersurface_presentations (k.lie_projection_bound_mono m0 t) (k.projective_point_condition_mono e (k.eq (k.coordinate_field_condition_matrix m1 (k.exists_complex_lattice_realization (N Γ))) (k.homogeneous_eval_ne_zero_and_place hx m0))))
    (k.projective_point_condition_mono (k.definable_forall_of_hypersurface_presentations (k.lie_projection_bound_mono m0 t) (k.prime_power_window_not e)) (k.eq (k.exists_complex_lattice_realization (N Γ)) hc))
  exact symplectic_similitude_restriction A fun z => extend_constant_eq_iff inj (x z.1.1) c (z.2 ()) z.1.2
theorem pol_100 : IsTerm Γ fun a => ∑ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.is_term_rec (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∑ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 0) l)
    (fun a m u => u + Function.extend cd (x a) (fun _ => 0) m) (matrix_reduction_of_auxiliary_bounds (k.exists_bounded_local_ideal_expansion Γ) fun _ => Finset.sum_range_zero _)
    (k.add (k.exists_complex_lattice_realization (N Γ)) (k.exists_nonarchimedean_approximation (k.ext t hx 0 (k.exists_bounded_local_ideal_expansion _))) :) fun _ _ => Finset.sum_range_succ _ _
  exact matrix_reduction_of_auxiliary_bounds A fun a => sum_ext inj (x a) (h a).1
theorem witt_filtration_finset_prod : IsTerm Γ fun a => ∏ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.is_term_rec (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∏ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 1) l)
    (fun a m u => u * Function.extend cd (x a) (fun _ => 1) m) (matrix_reduction_of_auxiliary_bounds (k.tendsto_of_flat_valuation_transfer Γ) fun _ => Finset.prod_range_zero _)
    (k.mul (k.exists_complex_lattice_realization (N Γ)) (k.exists_nonarchimedean_approximation (k.ext t hx 1 (k.tendsto_of_flat_valuation_transfer _))) :) fun _ _ => Finset.prod_range_succ _ _
  exact matrix_reduction_of_auxiliary_bounds A fun a => prod_ext inj (x a) (h a).1
theorem iterated_finite_family_bound {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (hφ : complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => φ z.1 z.2) (hn : GeometricallyPrimeLinearPresentation Γ n) : complex_coordinate_condition Γ fun a => (φ a)^[n a] (x a) :=
  (k.reindex_sigma_compatibility t hn (fun a m => (φ a)^[m] (x a)) (fun a _ y => φ a y) hx (k.homogeneous_eval_ne_zero_and_place hφ (k.scaled_det_eq_of_mem_span ι (k.homogeneous_relation_matrix Γ fun _ => ℕ)) :)
    fun a m => Function.iterate_succ_apply' (φ a) m (x a) :)
end
theorem opt {x : ∀ a, ι a → ℂ} (hx : complex_coordinate_condition Γ x) : complex_coordinate_condition Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := by
  obtain ⟨R, r1, r2⟩ := chain_of_injective_reindexing (Γ := U (Γ.reindex_sigma_of_admissible ι)) (Δ := U (Γ.reindex_sigma_of_admissible fun a => Option (ι a))) rfl hx pp
  have p : DefinableFormula (U (Γ.reindex_sigma_of_admissible fun a => Option (ι a))) fun b => ((U (Γ.reindex_sigma_of_admissible fun a => Option (ι a))).enc b).unpair.2 = 0 :=
    k.thi_100 ⟨fun k => k.unpair.2 = 0, dependent_pair_germ_bound, fun _ => Iff.rfl⟩
  have A := k.adjoint_rationality_of_fixed_field p (k.eq (k.exists_complex_lattice_realization (Γ.reindex_sigma_of_admissible fun a => Option (ι a))) (k.tendsto_of_flat_valuation_transfer _)) r1
  refine symplectic_similitude_restriction A ?_
  rintro ⟨⟨a, _ | i⟩, u⟩
  · exact polynomial_system_bounds (exists_bounded_basis_data (c := Γ.enc a) rfl) Iff.rfl
  · have e := unpair_successor_recovery (c := Γ.enc a) (n := cd i) rfl
    exact relation_iff_exists_nonzero e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, some i⟩, u⟩ e.2 rfl)
theorem complex_coordinate_condition_sum {x : ∀ a, ι a → ℂ} (hx : complex_coordinate_condition Γ x) {y : ∀ a, κ a → ℂ} (hy : complex_coordinate_condition Γ y) : complex_coordinate_condition Γ fun a => Sum.elim (x a) (y a) := by
  obtain ⟨R, r1, r2⟩ := chain_of_injective_reindexing (Γ := U (Γ.reindex_sigma_of_admissible ι)) (Δ := U (Γ.reindex_sigma_of_admissible fun a => ι a ⊕ κ a)) rfl hx normalized_coordinate_ratio
  obtain ⟨S, s1, s2⟩ := chain_of_injective_reindexing (Γ := U (Γ.reindex_sigma_of_admissible κ)) (Δ := U (Γ.reindex_sigma_of_admissible fun a => ι a ⊕ κ a)) rfl hy normalized_coordinate_ratio
  have p : DefinableFormula (U (Γ.reindex_sigma_of_admissible fun a => ι a ⊕ κ a)) fun b => ((U (Γ.reindex_sigma_of_admissible fun a => ι a ⊕ κ a)).enc b).unpair.2 % 2 = 0 :=
    k.thi_100 ⟨fun k => k.unpair.2 % 2 = 0, valuation_bound_polynomial_eval, fun _ => Iff.rfl⟩
  have A := k.adjoint_rationality_of_fixed_field p r1 s1
  refine symplectic_similitude_restriction A ?_
  rintro ⟨⟨a, i | i⟩, u⟩
  · have e := unpair_even_double_recovery (c := Γ.enc a) (n := cd i) rfl
    exact polynomial_system_bounds e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inl i⟩, u⟩ e.2 rfl)
  · have e := unpair_odd_double_recovery (c := Γ.enc a) (n := cd i) rfl
    exact relation_iff_exists_nonzero e.1 (s2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inr i⟩, u⟩ e.2 rfl)
end K

theorem homogeneous_term_weight (mor : estimate_le_of_index_le.ConvexCoordinateChart.nested_polynomial_condition) (derivation_pairing_1 : estimate_le_of_index_le.ConvexCoordinateChart.definable_formula_closure_condition) (prime_power_move_estimate : estimate_le_of_index_le.ConvexCoordinateChart.polynomial_support_condition_2) (num : estimate_le_of_index_le.ConvexCoordinateChart.finite_fiber_closure) : estimate_le_of_index_le.ConvexCoordinateChart.polynomial_reduction_property_2 := by
  have k : K := ⟨mor, derivation_pairing_1, prime_power_move_estimate, num⟩
  refine ⟨fun Γ F G hF hG => ⟨k.eq hF hG, k.add hF hG, k.mul hF hG, k.abs_val_form_le hF hG, fun n hn => k.pow hF hn, fun p _ hp => k.exists_places_discriminant_bound hp hF hG⟩,
    fun Γ z h => k.int h, fun Γ n h => k.auxiliary_quartic_bounds h, ?_⟩
  intro Γ ι _ _ t x hx
  exact ⟨k.pol_100 t hx, k.witt_filtration_finset_prod t hx, k.opt hx, fun κ _ y hy => k.complex_coordinate_condition_sum hx hy, fun F hF => (k.term_sigma_substitution t hF hx :), fun φ n hφ hn => k.iterated_finite_family_bound t hx hφ hn⟩
end estimate_le_of_index_le.FiniteEnumeration_17
