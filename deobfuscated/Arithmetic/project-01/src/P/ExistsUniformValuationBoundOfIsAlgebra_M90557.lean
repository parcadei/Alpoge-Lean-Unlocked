import P.IsHypersurfacePresentation_M09621

set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.MultivariatePolynomialConstructions
open estimate_le_of_index_le.ConvexCoordinateChart MvPolynomial
variable (K : NormalLevelSubgroup) {Γ Δ : BoundedCoefficientFamily} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {P Q : Γ.α → Prop} {F G : Γ.α → ℂ} {n n' : Γ.α → ℕ}
  {x y : ∀ a, ι a → ℂ} {v : ∀ a, ι a} {A B : ∀ a, MvPolynomial (ι a) ℂ}

theorem symplectic_similitude_restriction (h : DefinableFormula Γ P) (e : ∀ a, Q a ↔ P a) : DefinableFormula Γ Q := (funext fun a => propext (e a) : Q = P) ▸ h
theorem is_term_congr (h : IsTerm Γ F) (e : ∀ a, G a = F a) : IsTerm Γ G := (funext e : G = F) ▸ h
theorem bounded_polynomial_projection (Γ : BoundedCoefficientFamily) {T : Type} [period_endomorphism_algebra T] (c : T) : IsHypersurfacePresentation Γ (ι := fun _ => T) fun _ => c := ⟨fun _ => period_endomorphism_algebra.cd c, Primrec.const _, fun _ => rfl⟩
include K
variable (Γ ι) in
theorem eq_of_pairing_eq_on_submodule : DifferentialLieComparison Γ (Γ.reindex_sigma_of_admissible ι) Sigma.fst := (K.mor Γ ι).2.1
variable (Γ ι) in
theorem stable_under_fiber_extension : DifferentialLieComparison Γ (Γ.valuation_nat_eq_one_of_comap_eq ι) Sigma.fst := (K.mor Γ ι).2.2.1
variable (Γ ι) in
theorem is_hypersurface_presentation_snd : IsHypersurfacePresentation (Γ.reindex_sigma_of_admissible ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
variable (Γ ι) in
theorem torsion_valuation_of_unit_order : complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
section
variable {σ : Δ.α → Γ.α} (m : DifferentialLieComparison Γ Δ σ)
include m
theorem com_124 {Θ : BoundedCoefficientFamily} {τ : Θ.α → Δ.α} (m' : DifferentialLieComparison Δ Θ τ) : DifferentialLieComparison Γ Θ (σ ∘ τ) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem graded_generator_bound (h : DefinableFormula Γ P) : DefinableFormula Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem matrix_tuple_value (h : IsTerm Γ F) : IsTerm Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem self_adjoint_lie_projection_reindex (h : SelfAdjointLieProjection Γ ι) : SelfAdjointLieProjection Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem map_polynomial_coefficients_2 (h : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem coordinate_components_invariant_1 (h : complex_coordinate_families_condition Γ A) : complex_coordinate_families_condition Δ fun b => A (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem is_term_of_coordinate_selection (h : complex_coordinate_condition Γ x) {v : ∀ b, ι (σ b)} (wed_100 : IsHypersurfacePresentation Δ v) : IsTerm Δ fun b => x (σ b) (v b) := (matrix_tuple_value K (((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v wed_100) h :)
theorem coordinate_condition_comp (h : complex_coordinate_condition Γ x) : complex_coordinate_condition Δ fun b => x (σ b) := (is_term_of_coordinate_selection K (com_124 K m (eq_of_pairing_eq_on_submodule K Δ fun b => ι (σ b))) h (is_hypersurface_presentation_snd K Δ fun b => ι (σ b)) :)
theorem pS {S : ∀ a, Set (ι a → ℂ)} (h : RationalBoxApproximation Γ S) : RationalBoxApproximation Δ fun b => S (σ b) := (graded_generator_bound K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h :)
end
theorem is_term_eval_section (h : complex_coordinate_condition Γ x) (wed_100 : IsHypersurfacePresentation Γ v) : IsTerm Γ fun a => x a (v a) := (is_term_of_coordinate_selection K (K.mor Γ ι).1 h wed_100 :)
theorem not_adjoint_spectral_of_saturation (h : DefinableFormula Γ P) : DefinableFormula Γ fun a => ¬ P a := (K.derivation_pairing_1.1 Γ P P h).1
theorem ana_103 (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ∧ Q a := (K.derivation_pairing_1.1 Γ P Q h).2 h'
theorem res_100 (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a → Q a := symplectic_similitude_restriction (not_adjoint_spectral_of_saturation K (ana_103 K h (not_adjoint_spectral_of_saturation K h'))) fun _ => by tauto
theorem definable_formula_or_1 (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ∨ Q a := symplectic_similitude_restriction (res_100 K (not_adjoint_spectral_of_saturation K h) h') fun _ => by tauto
theorem definable_iff (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ↔ Q a := symplectic_similitude_restriction (ana_103 K (res_100 K h h') (res_100 K h' h)) fun _ => iff_def
theorem eq (h : IsTerm Γ F) (h' : IsTerm Γ G) : DefinableFormula Γ fun a => F a = G a := (K.homogeneous_term_weight.1 Γ F G h h').1
theorem ad (h : IsTerm Γ F) (h' : IsTerm Γ G) : IsTerm Γ fun a => F a + G a := (K.homogeneous_term_weight.1 Γ F G h h').2.1
theorem exists_bounded_conjugate_cocharacter (h : IsTerm Γ F) (h' : IsTerm Γ G) : IsTerm Γ fun a => F a * G a := (K.homogeneous_term_weight.1 Γ F G h h').2.2.1
theorem exists_injective_matrix_extension (h : IsTerm Γ F) (h' : IsTerm Γ G) : IsTerm Γ fun a => F a - G a := (K.homogeneous_term_weight.1 Γ F G h h').2.2.2.1
theorem exists_uniform_valuation_bound_of_is_algebraic (h : IsTerm Γ F) (h' : GeometricallyPrimeLinearPresentation Γ n) : IsTerm Γ fun a => F a ^ n a := (K.homogeneous_term_weight.1 Γ F F h h).2.2.2.2.1 n h'
theorem adjoint_relation_of_comparison (Γ : BoundedCoefficientFamily) : IsTerm Γ fun _ => 0 := is_term_congr (K.homogeneous_term_weight.2.1 Γ _ (bounded_polynomial_projection Γ (0 : ℤ))) fun _ => Int.cast_zero.symm
theorem affine_height_le_of_pullback_vanishes (Γ : BoundedCoefficientFamily) : IsTerm Γ fun _ => 1 := is_term_congr (K.homogeneous_term_weight.2.1 Γ _ (bounded_polynomial_projection Γ (1 : ℤ))) fun _ => Int.cast_one.symm
theorem prime_linear_presentation_add (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ n') : GeometricallyPrimeLinearPresentation Γ fun a => n a + n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_add
theorem prime_linear_presentation_sub (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ n') : GeometricallyPrimeLinearPresentation Γ fun a => n a - n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_sub
theorem prime_presentation_mul (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ n') : GeometricallyPrimeLinearPresentation Γ fun a => n a * n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_mul
theorem padic_inv_norm_le_of_dvd (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ n') : DefinableFormula Γ fun a => n a ≤ n' a := K.derivation_pairing_1.2.1 Γ _ ((K.num.1 Γ n n' h h').2.2.2 _ Primrec.nat_le)
theorem self_adjoint_projection_unit (Γ : BoundedCoefficientFamily) : SelfAdjointLieProjection Γ fun _ => Unit := (K.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem analytic_relation_fraction (h : GeometricallyPrimeLinearPresentation Γ n) : SelfAdjointLieProjection Γ fun a => Fin (n a) := (K.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem paired_anticommutator_eq_zero (Γ : BoundedCoefficientFamily) : SelfAdjointLieProjection Γ fun _ => Fin 2 := analytic_relation_fraction K (bounded_polynomial_projection Γ 2)
theorem pri_110 (h : SelfAdjointLieProjection Γ ι) (h' : SelfAdjointLieProjection Γ κ) : SelfAdjointLieProjection Γ fun a => ι a × κ a := (((K.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem bounded_bilinear_relation_complexity {w : ∀ a, κ a} (h : IsHypersurfacePresentation Γ v) (h' : IsHypersurfacePresentation Γ w) : IsHypersurfacePresentation Γ fun a => (v a, w a) := ((K.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.2.2.1 _).2 ⟨h, h'⟩
theorem pri_104 {v : ∀ a, Fin (n a)} (h : IsHypersurfacePresentation Γ v) : GeometricallyPrimeLinearPresentation Γ fun a => (v a).1 := ((K.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v).1 h
theorem deriv_adjoint_exponential {w : ∀ a, ι a} (h : IsHypersurfacePresentation Γ v) (h' : IsHypersurfacePresentation Γ w) : DefinableFormula Γ fun a => v a = w a :=
  K.derivation_pairing_1.2.1 Γ _ (((K.prime_power_move_estimate Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v h).2.2.2.1 w h')
theorem exists_rescaled_parameter_bounds (h : IsTerm Γ F) (h' : IsTerm Γ G) : complex_coordinate_condition Γ fun a => ![F a, G a] :=
  is_term_congr ((K.homogeneous_term_weight.1 _ _ _ (matrix_tuple_value K (eq_of_pairing_eq_on_submodule K Γ fun _ => Fin 2) h) (matrix_tuple_value K (eq_of_pairing_eq_on_submodule K Γ fun _ => Fin 2) h')).2.2.2.2.2 (fun z => z.2 = 0)
    (deriv_adjoint_exponential K (is_hypersurface_presentation_snd K Γ fun _ => Fin 2) (bounded_polynomial_projection _ 0))) (by rintro ⟨a, i⟩; fin_cases i <;> rfl)
theorem coordinate_field_mul (h : complex_coordinate_families_condition Γ A) (h' : complex_coordinate_families_condition Γ B) : complex_coordinate_families_condition Γ fun a => A a * B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, prime_linear_presentation_add K n n', fun a => (totalDegree_mul _ _).trans (add_le_add (h a) (h' a))⟩, is_term_congr (exists_bounded_conjugate_cocharacter K t t') fun _ => map_mul _ _ _⟩
theorem coordinate_field_condition_sub_1 (h : complex_coordinate_families_condition Γ A) (h' : complex_coordinate_families_condition Γ B) : complex_coordinate_families_condition Γ fun a => A a - B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, prime_linear_presentation_add K n n', fun a => (totalDegree_sub _ _).trans (max_le ((h a).trans le_self_add) ((h' a).trans le_add_self))⟩,
    is_term_congr (exists_injective_matrix_extension K t t') fun _ => map_sub _ _ _⟩
variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t
theorem definable_forall_sigma {P : (Σ a, ι a) → Prop} (h : DefinableFormula (Γ.reindex_sigma_of_admissible ι) P) : DefinableFormula Γ fun a => ∀ i, P ⟨a, i⟩ := (K.derivation_pairing_1.2.2 Γ ι t).1 (fun a i => P ⟨a, i⟩) h
theorem definable_formula_forall_complex_family {P : (Σ a, ι a → ℂ) → Prop} (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) P) : DefinableFormula Γ fun a => ∀ i, P ⟨a, i⟩ := ((K.derivation_pairing_1.2.2 Γ ι t).2 (fun a i => P ⟨a, i⟩) h).1
theorem exists_extension_of_transcendence_basis {P : (Σ a, ι a) → Prop} (h : DefinableFormula (Γ.reindex_sigma_of_admissible ι) P) : DefinableFormula Γ fun a => ∃ i, P ⟨a, i⟩ := symplectic_similitude_restriction (not_adjoint_spectral_of_saturation K (definable_forall_sigma K t (not_adjoint_spectral_of_saturation K h))) fun _ => not_forall_not.symm
theorem exists_complex_absolute_value {P : (Σ a, ι a → ℂ) → Prop} (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) P) : DefinableFormula Γ fun a => ∃ i, P ⟨a, i⟩ := symplectic_similitude_restriction (not_adjoint_spectral_of_saturation K (definable_formula_forall_complex_family K t (not_adjoint_spectral_of_saturation K h))) fun _ => not_forall_not.symm
theorem pow_mul_mem_of_span_mul_le {S : ∀ a, Set (ι a → ℂ)} (h : RationalBoxApproximation Γ S) (h' : complex_coordinate_condition Γ x) : DefinableFormula Γ fun a => x a ∈ S a := ((K.derivation_pairing_1.2.2 Γ ι t).2 (fun a i => i ∈ S a) h).2 x h'
theorem valuation_eq_complexity (h : complex_coordinate_condition Γ x) (h' : complex_coordinate_condition Γ y) : DefinableFormula Γ fun a => x a = y a := symplectic_similitude_restriction (definable_forall_sigma K t (eq K h h')) fun _ => funext_iff
theorem cont_diff_at_smul_fderiv_apply {F : (Σ a, ι a) → ℂ} (h : IsTerm (Γ.reindex_sigma_of_admissible ι) F) : IsTerm Γ fun a => ∑ i, F ⟨a, i⟩ := (K.homogeneous_term_weight.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).1
theorem thi_100 {F : (Σ a, ι a) → ℂ} (h : IsTerm (Γ.reindex_sigma_of_admissible ι) F) : IsTerm Γ fun a => ∏ i, F ⟨a, i⟩ := (K.homogeneous_term_weight.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).2.1
theorem flat_step_of_bounded_projectors (h : complex_coordinate_families_condition Γ A) (h' : complex_coordinate_condition Γ x) : IsTerm Γ fun a => eval (x a) (A a) := (K.homogeneous_term_weight.2.2.2 Γ ι t x h').2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem coordinate_field_condition_pderiv_1 (h : complex_coordinate_families_condition Γ A) (h' : IsHypersurfacePresentation Γ v) : complex_coordinate_families_condition Γ fun a => pderiv (v a) (A a) := ((K.cont_diff_and_polynomial_of_linear_generators Γ ι t).2 A h).1 v h'
end estimate_le_of_index_le.MultivariatePolynomialConstructions
