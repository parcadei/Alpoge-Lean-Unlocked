import P.IsHypersurfacePresentation_M09621
import P.MapAevalEqZeroOfKerLe_M77110

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace estimate_le_of_index_le.PolynomialSpecialization
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart Classical
structure EffectiveFiberHypotheses : Prop where
  mor : nested_polynomial_condition
  derivation_pairing_1 : definable_formula_closure_condition
  prime_power_move_estimate : polynomial_support_condition_2
  num : finite_fiber_closure
  homogeneous_term_weight : polynomial_reduction_property_2
theorem definable_formula_congr_1 {Γ : BoundedCoefficientFamily} {P Q : Γ.α → Prop} (e : ∀ a, P a ↔ Q a) (h : DefinableFormula Γ Q) : DefinableFormula Γ P := let ⟨R, g, q⟩ := h; ⟨R, g, fun a => (e a).trans (q a)⟩
theorem is_term_congr_1 {Γ : BoundedCoefficientFamily} {F G : Γ.α → ℂ} (e : ∀ a, F a = G a) (h : IsTerm Γ G) : IsTerm Γ F := (_root_.funext e : F = G) ▸ h
namespace EffectiveFiberHypotheses
variable (k : EffectiveFiberHypotheses) {Γ Δ : BoundedCoefficientFamily} {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] {σ : Δ.α → Γ.α} {N : Γ.α → ℕ}
include k
theorem reindex_sigma_of_admissible (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : DifferentialLieComparison Γ (Γ.reindex_sigma_of_admissible ι) Sigma.fst := (k.mor Γ ι).2.1
theorem valuation_nat_eq_one_of_comap_eq (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : DifferentialLieComparison Γ (Γ.valuation_nat_eq_one_of_comap_eq ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem adjoin_right_coordinate_eq_one (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : IsHypersurfacePresentation (Γ.reindex_sigma_of_admissible ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem torsion_valuation_of_unit_order (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem field_range_le_of_ratios_generate (h : DifferentialLieComparison Γ Δ σ) {F : Γ.α → ℂ} (f : IsTerm Γ F) : IsTerm Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F f
theorem filtered_coefficient_height_estimate (h : DifferentialLieComparison Γ Δ σ) (t : SelfAdjointLieProjection Γ ι) : SelfAdjointLieProjection Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (h : DifferentialLieComparison Γ Δ σ) {v : ∀ a, ι a} (d : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v d
theorem pp (h : DifferentialLieComparison Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℂ} (p : complex_coordinate_families_condition Γ P) : complex_coordinate_families_condition Δ fun b => P (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.2 P p
theorem is_term_eval_section (h : DifferentialLieComparison Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : complex_coordinate_condition Γ x) {v : ∀ b, ι (σ b)} (d : IsHypersurfacePresentation Δ v) : IsTerm Δ fun b => x (σ b) (v b) :=
  k.field_range_le_of_ratios_generate (((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v d) hx
theorem complex_coordinate_components (h : DifferentialLieComparison Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : complex_coordinate_condition Γ x) : complex_coordinate_condition Δ fun b => x (σ b) :=
  k.is_term_eval_section (Δ := Δ.reindex_sigma_of_admissible fun b => ι (σ b)) (σ := fun z => σ z.1) (((k.mor Γ ι).2.2.2.2.2 Δ σ h).1 _ _ (k.reindex_sigma_of_admissible _)) hx (k.adjoin_right_coordinate_eq_one _)
theorem relation_term_value (Γ : BoundedCoefficientFamily) : IsTerm (Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit) fun z => z.2 () :=
  k.is_term_eval_section (σ := id) (k.mor _ fun _ => Unit).1 (k.torsion_valuation_of_unit_order fun _ : Γ.α => Unit) (v := fun _ => ()) ⟨fun _ => 0, Primrec.const _, fun _ => rfl⟩
theorem prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Γ : BoundedCoefficientFamily) (z : ℤ) : IsTerm Γ fun _ => (z : ℂ) := k.homogeneous_term_weight.2.1 Γ (fun _ => z) ⟨fun _ => period_endomorphism_algebra.cd z, Primrec.const _, fun _ => rfl⟩
theorem annihilate_creation_prod_of_vanish (Γ : BoundedCoefficientFamily) : IsTerm Γ fun _ => 0 := is_term_congr_1 (fun _ => Int.cast_zero.symm) (k.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero Γ 0)
theorem box_divisibility_of_separation (Γ : BoundedCoefficientFamily) : IsTerm Γ fun _ => 1 := is_term_congr_1 (fun _ => Int.cast_one.symm) (k.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero Γ 1)
theorem not_adjoint_spectral_of_saturation {P : Γ.α → Prop} (p : DefinableFormula Γ P) : DefinableFormula Γ fun a => ¬ P a := (k.derivation_pairing_1.1 Γ P P p).1
theorem ana_103 {P Q : Γ.α → Prop} (p : DefinableFormula Γ P) (q : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ∧ Q a := (k.derivation_pairing_1.1 Γ P Q p).2 q
theorem eq {F G : Γ.α → ℂ} (f : IsTerm Γ F) (g : IsTerm Γ G) : DefinableFormula Γ fun a => F a = G a := (k.homogeneous_term_weight.1 Γ F G f g).1
theorem mul {F G : Γ.α → ℂ} (f : IsTerm Γ F) (g : IsTerm Γ G) : IsTerm Γ fun a => F a * G a := (k.homogeneous_term_weight.1 Γ F G f g).2.2.1
theorem computable_ite {F G : Γ.α → ℂ} {P : Γ.α → Prop} [DecidablePred P] (p : DefinableFormula Γ P) (f : IsTerm Γ F) (g : IsTerm Γ G) : IsTerm Γ fun a => if P a then F a else G a :=
  (k.homogeneous_term_weight.1 Γ F G f g).2.2.2.2.2 P p
theorem differential_anticommutes_with_action {v v' : ∀ a, ι a} (d : IsHypersurfacePresentation Γ v) (d' : IsHypersurfacePresentation Γ v') : DefinableFormula Γ fun a => v a = v' a :=
  k.derivation_pairing_1.2.1 Γ _ (((k.prime_power_move_estimate Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).2.2.2.1 v' d')
theorem cont_diff_at_smul_fderiv_apply {v : ∀ a, ι a} (d : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation Γ fun a => some (v a) := ((k.prime_power_move_estimate Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).1
theorem exists_ball_eventually_regular {w : ∀ a, Fin (N a) → ι a} {i : ∀ a, Fin (N a)} (d : IsHypersurfacePresentation Γ w) (d' : IsHypersurfacePresentation Γ i) : IsHypersurfacePresentation Γ fun a => w a (i a) := (k.prime_power_move_estimate Γ ι ι N).2.2.2.2.2.1 w i d d'
theorem aeval_mem_span_of_quotient_span (n : GeometricallyPrimeLinearPresentation Γ N) : SelfAdjointLieProjection Γ fun a => Fin (N a) := (k.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) N).2.1 n
theorem exists_ring_maps_with_nilpotent_images (t : SelfAdjointLieProjection Γ ι) (n : GeometricallyPrimeLinearPresentation Γ N) : SelfAdjointLieProjection Γ fun a => Fin (N a) → Option (ι a) :=
  ((k.prime_power_move_estimate Γ (fun a => Option (ι a)) ι N).2.2.1 ((k.prime_power_move_estimate Γ ι ι N).2.2.1 t).1).2.1 n
variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t
theorem pol_100 {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) : IsTerm Γ fun a => ∑ i, x a i := (k.homogeneous_term_weight.2.2.2 Γ ι t x h).1
theorem witt_filtration_finset_prod {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) : IsTerm Γ fun a => ∏ i, x a i := (k.homogeneous_term_weight.2.2.2 Γ ι t x h).2.1
theorem definable_formula_forall_of_reindex {P : ∀ a, ι a → Prop} (h : DefinableFormula (Γ.reindex_sigma_of_admissible ι) fun z => P z.1 z.2) : DefinableFormula Γ fun a => ∀ i, P a i := (k.derivation_pairing_1.2.2 Γ ι t).1 P h
theorem measure_estimate_of_continuous_graph {P : ∀ a, (ι a → ℂ) → Prop} (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => P z.1 z.2) : DefinableFormula Γ fun a => ∀ x, P a x := ((k.derivation_pairing_1.2.2 Γ ι t).2 P h).1
theorem weight_lt_of_boundary_bound {w : ∀ a, Fin (N a) → Option (ι a)} (d : IsHypersurfacePresentation Γ w) {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) : complex_coordinate_condition Γ fun a j => (w a j).elim 1 (x a) :=
  k.is_term_eval_section (k.reindex_sigma_of_admissible fun a => Fin (N a)) (k.homogeneous_term_weight.2.2.2 Γ ι t x h).2.2.1 (v := fun z => w z.1 z.2) (k.exists_ball_eventually_regular (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) d) (k.adjoin_right_coordinate_eq_one _))
theorem bounded_doubled_coordinates {P : ∀ a, MvPolynomial (ι a) ℂ} (p : complex_coordinate_families_condition Γ P) : DefinableFormula Γ fun a => IsUnit (P a) :=
  definable_formula_congr_1 (fun a => is_unit_at_iff_valuation_eq_one (P a)) (k.measure_estimate_of_continuous_graph t (P := fun a x => ¬ eval x (P a) = 0) (k.not_adjoint_spectral_of_saturation (k.eq p.2 (k.annihilate_creation_prod_of_vanish _))))
variable (n : GeometricallyPrimeLinearPresentation Γ N)
include n
theorem compare_compatible_matrix_images {w : ∀ a, Fin (N a) → Option (ι a)} (d : IsHypersurfacePresentation Γ w) {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) : IsTerm Γ fun a => ∏ j, (w a j).elim 1 (x a) :=
  k.witt_filtration_finset_prod (k.aeval_mem_span_of_quotient_span n) (k.weight_lt_of_boundary_bound t d h)
theorem ev {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : complex_coordinate_condition Γ c) {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) : IsTerm Γ fun a => eval (x a) (map_aeval_eq_zero_of_ker_le (c a)) :=
  is_term_congr_1 (fun a => linearized_chart_map_eval (c a) (x a)) (k.pol_100 (k.exists_ring_maps_with_nilpotent_images t n) (x := fun a w => c a w * ∏ j, (w j).elim 1 (x a))
    (k.mul hc (k.compare_compatible_matrix_images (k.filtered_coefficient_height_estimate (k.reindex_sigma_of_admissible _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) n) (k.adjoin_right_coordinate_eq_one _) (k.complex_coordinate_components (k.reindex_sigma_of_admissible _) h))))
theorem exists_uniform_valuation_bound_of_is_algebraic {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : complex_coordinate_condition Γ c) : complex_coordinate_families_condition Γ fun a => map_aeval_eq_zero_of_ker_le (c a) :=
  ⟨⟨N, n, fun a => (scaled_aeval_mem_iff_degree _).2 ⟨c a, rfl⟩⟩, k.ev (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq ι) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq ι) n) (k.complex_coordinate_components (k.valuation_nat_eq_one_of_comap_eq ι) hc) (k.torsion_valuation_of_unit_order ι)⟩
theorem is_term_conditional_prod {w : ∀ a, Fin (N a) → Option (ι a)} (d : IsHypersurfacePresentation Γ w) {j : ∀ a, Fin (N a)} (analytic_comparison_of_trace : IsHypersurfacePresentation Γ j) {i : ∀ a, ι a} (differential_system_pairing : IsHypersurfacePresentation Γ i) {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) :
    IsTerm Γ fun a => ∏ l, if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.witt_filtration_finset_prod (k.aeval_mem_span_of_quotient_span n) (x := fun a l => if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.computable_ite (k.differential_anticommutes_with_action (k.adjoin_right_coordinate_eq_one _) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) analytic_comparison_of_trace)) (k.computable_ite (k.differential_anticommutes_with_action (k.exists_ball_eventually_regular (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) d) (k.adjoin_right_coordinate_eq_one _)) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) (k.cont_diff_at_smul_fderiv_apply differential_system_pairing))) (k.box_divisibility_of_separation _) (k.annihilate_creation_prod_of_vanish _)) (k.weight_lt_of_boundary_bound t d h))
theorem valuation_bound_mapped_linear_sum {w : ∀ a, Fin (N a) → Option (ι a)} (d : IsHypersurfacePresentation Γ w) {i : ∀ a, ι a} (differential_system_pairing : IsHypersurfacePresentation Γ i) {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) :
    IsTerm Γ fun a => ∑ j, ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.pol_100 (k.aeval_mem_span_of_quotient_span n) (x := fun a j => ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.is_term_conditional_prod (k.filtered_coefficient_height_estimate (k.reindex_sigma_of_admissible _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) n) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) d) (k.adjoin_right_coordinate_eq_one _) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) differential_system_pairing) (k.complex_coordinate_components (k.reindex_sigma_of_admissible _) h))
theorem exists_monic_division_degree_bound {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : complex_coordinate_condition Γ c) {i : ∀ a, ι a} (differential_system_pairing : IsHypersurfacePresentation Γ i) {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) :
    IsTerm Γ fun a => eval (x a) (pderiv (i a) (map_aeval_eq_zero_of_ker_le (c a))) :=
  is_term_congr_1 (fun a => eval_partial_derivative_linearized_chart (c a) (i a) (x a)) (k.pol_100 (k.exists_ring_maps_with_nilpotent_images t n)
    (x := fun a w => c a w * ∑ j, ∏ l, if l = j then (if w l = some (i a) then 1 else 0) else (w l).elim 1 (x a))
    (k.mul hc (k.valuation_bound_mapped_linear_sum (k.filtered_coefficient_height_estimate (k.reindex_sigma_of_admissible _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) n) (k.adjoin_right_coordinate_eq_one _) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) differential_system_pairing) (k.complex_coordinate_components (k.reindex_sigma_of_admissible _) h))))
theorem sta_101 {M : Γ.α → ℕ} (m : GeometricallyPrimeLinearPresentation Γ M) {w : ∀ a, Fin (N a) → Option (ι a)} (d : IsHypersurfacePresentation Γ w) {w' : ∀ a, Fin (M a) → Option (ι a)} (d' : IsHypersurfacePresentation Γ w') :
    DefinableFormula Γ fun a => ∀ x : ι a → ℂ, ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x :=
  k.measure_estimate_of_continuous_graph t (P := fun a x => ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x) (k.eq (k.compare_compatible_matrix_images (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq ι) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq ι) n) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq ι) d) (k.torsion_valuation_of_unit_order ι))
    (k.compare_compatible_matrix_images (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq ι) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq ι) m) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq ι) d') (k.torsion_valuation_of_unit_order ι)))
theorem is_term_grouped_coefficients {M : Γ.α → ℕ} (m : GeometricallyPrimeLinearPresentation Γ M) {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : complex_coordinate_condition Γ c) {w : ∀ a, Fin (M a) → Option (ι a)} (d : IsHypersurfacePresentation Γ w) :
    IsTerm Γ fun a => ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0 :=
  k.pol_100 (k.exists_ring_maps_with_nilpotent_images t n) (x := fun a w' => if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0)
    (k.computable_ite (k.sta_101 (k.filtered_coefficient_height_estimate (k.reindex_sigma_of_admissible _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) n) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) m) (k.adjoin_right_coordinate_eq_one _) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) d)) hc (k.annihilate_creation_prod_of_vanish _))
theorem co {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : complex_coordinate_condition Γ c) {u : Γ.α → ℂ} (hu : IsTerm Γ u) : DefinableFormula Γ fun a => ∃ m, (map_aeval_eq_zero_of_ker_le (c a)).coeff m = u a :=
  have m : GeometricallyPrimeLinearPresentation Γ fun a => N a + 1 := (k.num.1 Γ N N n n).1 (fun a _ => a + 1) (Primrec.succ.comp Primrec.fst)
  definable_formula_congr_1 (fun a => coeff_linearized_chart_eq_sum (c a) (u a)) (k.not_adjoint_spectral_of_saturation (k.definable_formula_forall_of_reindex (k.exists_ring_maps_with_nilpotent_images t m)
    (P := fun a w => ¬ u a = ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w j).elim 1 x then c a w' else 0)
    (k.not_adjoint_spectral_of_saturation (k.eq (k.field_range_le_of_ratios_generate (k.reindex_sigma_of_admissible _) hu) (k.is_term_grouped_coefficients (k.filtered_coefficient_height_estimate (k.reindex_sigma_of_admissible _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) n) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.reindex_sigma_of_admissible _) m) (k.complex_coordinate_components (k.reindex_sigma_of_admissible _) hc) (k.adjoin_right_coordinate_eq_one _))))))
theorem rep {P : ∀ a, MvPolynomial (ι a) ℂ} (p : complex_coordinate_families_condition Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {Φ : ∀ a, MvPolynomial (ι a) ℂ → Prop}
    (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (N a) → Option (ι a)) fun z => Φ z.1 (map_aeval_eq_zero_of_ker_le z.2)) : DefinableFormula Γ fun a => Φ a (P a) :=
  definable_formula_congr_1 (fun a => property_iff_linearized_chart_test (d a) (Φ a)) (k.measure_estimate_of_continuous_graph (k.exists_ring_maps_with_nilpotent_images t n) (P := fun a c => ¬ ((∀ x, eval x (P a) = eval x (map_aeval_eq_zero_of_ker_le c)) ∧ ¬ Φ a (map_aeval_eq_zero_of_ker_le c))) (k.not_adjoint_spectral_of_saturation (k.ana_103
    (k.measure_estimate_of_continuous_graph (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq fun a => Fin (N a) → Option (ι a)) t) (P := fun z x => eval x (P z.1) = eval x (map_aeval_eq_zero_of_ker_le z.2))
      (k.eq (k.pp (k.valuation_nat_eq_one_of_comap_eq _) p).2 (k.exists_uniform_valuation_bound_of_is_algebraic (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq _) n) (k.torsion_valuation_of_unit_order _)).2)) (k.not_adjoint_spectral_of_saturation h))))
theorem factorial_mem_prime_of_log_norm_bound {P Q : ∀ a, MvPolynomial (ι a) ℂ} (p : complex_coordinate_families_condition Γ P) (q : complex_coordinate_families_condition Γ Q) : DefinableFormula Γ fun a => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
    ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (map_aeval_eq_zero_of_ker_le c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (map_aeval_eq_zero_of_ker_le c')) :=
  have t' := k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq fun a => Fin (N a) → Option (ι a)) t
  have r := k.exists_uniform_valuation_bound_of_is_algebraic t' (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq _) n) (k.torsion_valuation_of_unit_order fun a => Fin (N a) → Option (ι a))
  k.measure_estimate_of_continuous_graph (k.exists_ring_maps_with_nilpotent_images t n) (P := fun a c' => ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (map_aeval_eq_zero_of_ker_le c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (map_aeval_eq_zero_of_ker_le c'))) (k.not_adjoint_spectral_of_saturation (k.ana_103
    (k.measure_estimate_of_continuous_graph t' (P := fun z x => eval x (P z.1) = eval x (Q z.1) * eval x (map_aeval_eq_zero_of_ker_le z.2)) (k.eq (k.pp (k.valuation_nat_eq_one_of_comap_eq _) p).2 (k.mul (k.pp (k.valuation_nat_eq_one_of_comap_eq _) q).2 r.2)))
    (k.ana_103 (k.not_adjoint_spectral_of_saturation (k.bounded_doubled_coordinates t' (k.pp (k.valuation_nat_eq_one_of_comap_eq _) q))) (k.not_adjoint_spectral_of_saturation (k.bounded_doubled_coordinates t' r)))))
theorem aev_100 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : complex_coordinate_families_condition Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {i : ∀ a, ι a} (differential_system_pairing : IsHypersurfacePresentation Γ i) {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x)
    {u : Γ.α → ℂ} (hu : IsTerm Γ u) : DefinableFormula Γ fun a => u a = eval (x a) (pderiv (i a) (P a)) :=
  k.rep t n p d (Φ := fun a R => u a = eval (x a) (pderiv (i a) R))
    (k.eq (k.field_range_le_of_ratios_generate (k.valuation_nat_eq_one_of_comap_eq _) hu) (k.exists_monic_division_degree_bound (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq _) n) (k.torsion_valuation_of_unit_order _) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq _) differential_system_pairing) (k.complex_coordinate_components (k.valuation_nat_eq_one_of_comap_eq _) h)))
theorem exists_bounded_coeffs_of_mem_span {P : ∀ a, MvPolynomial (ι a) ℂ} (p : complex_coordinate_families_condition Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {u : Γ.α → ℂ} (hu : IsTerm Γ u) : DefinableFormula Γ fun a => ∃ m, (P a).coeff m = u a :=
  k.rep t n p d (Φ := fun a R => ∃ m, R.coeff m = u a) (k.co (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq _) n) (k.torsion_valuation_of_unit_order _) (k.field_range_le_of_ratios_generate (k.valuation_nat_eq_one_of_comap_eq _) hu))
end EffectiveFiberHypotheses

theorem cont_diff_and_polynomial_of_linear_generators (mor : nested_polynomial_condition) (derivation_pairing_1 : definable_formula_closure_condition) (prime_power_move_estimate : polynomial_support_condition_2) (num : finite_fiber_closure) (homogeneous_term_weight : polynomial_reduction_property_2) : field_valuation_hypothesis := by
  intro Γ ι _ _ t
  have k : EffectiveFiberHypotheses := ⟨mor, derivation_pairing_1, prime_power_move_estimate, num, homogeneous_term_weight⟩
  refine ⟨fun N n => ⟨fun a R => scaled_aeval_mem_iff_degree R, fun c hc => k.exists_uniform_valuation_bound_of_is_algebraic t n hc, fun a T h => integral_coordinate_specialization T h⟩, fun P p => ?_⟩
  obtain ⟨N, n, d⟩ := p.1
  have m := k.valuation_nat_eq_one_of_comap_eq (Γ := Γ.valuation_nat_eq_one_of_comap_eq ι) fun _ => Unit
  have m' := k.valuation_nat_eq_one_of_comap_eq (Γ := Γ) fun _ => Unit
  refine ⟨fun i differential_system_pairing => ⟨⟨N, n, fun a => (total_degree_pderiv_le_4 _ _).trans (d a)⟩, ?_⟩, k.exists_bounded_coeffs_of_mem_span (k.filtered_coefficient_height_estimate m' t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv m' n) (k.pp m' p) (fun z => d z.1) (k.relation_term_value Γ), ?_⟩
  · exact k.aev_100 (k.filtered_coefficient_height_estimate m (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq ι) t)) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv m (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq ι) n)) (k.pp m (k.pp (k.valuation_nat_eq_one_of_comap_eq ι) p)) (fun z => d z.1.1) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv m (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq ι) differential_system_pairing))
      (k.complex_coordinate_components m (k.torsion_valuation_of_unit_order ι)) (k.relation_term_value _)
  · exact definable_formula_congr_1 (fun a => exists_nonunit_chart_pair (d a)) (k.ana_103 (k.not_adjoint_spectral_of_saturation (k.bounded_doubled_coordinates t p)) (k.measure_estimate_of_continuous_graph (k.exists_ring_maps_with_nilpotent_images t n) (P := fun a c => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
      ¬ ((∀ x, eval x (P a) = eval x (map_aeval_eq_zero_of_ker_le c) * eval x (map_aeval_eq_zero_of_ker_le c')) ∧ ¬ IsUnit (map_aeval_eq_zero_of_ker_le c) ∧ ¬ IsUnit (map_aeval_eq_zero_of_ker_le c')))
      (k.factorial_mem_prime_of_log_norm_bound (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq _) n) (k.pp (k.valuation_nat_eq_one_of_comap_eq _) p) (k.exists_uniform_valuation_bound_of_is_algebraic (k.filtered_coefficient_height_estimate (k.valuation_nat_eq_one_of_comap_eq _) t) (k.deriv_eval_eq_sum_linear_coeff_mul_deriv (k.valuation_nat_eq_one_of_comap_eq _) n) (k.torsion_valuation_of_unit_order _)))))

end estimate_le_of_index_le.PolynomialSpecialization
