import P.ExistsUniformValuationBoundOfIsAlgebra_M90557

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions

variable (K : NormalLevelSubgroup) {Γ Δ Θ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)]
  {n n' : Γ.α → ℕ} {x : ∀ a, ι a → ℂ} {F : Γ.α → ℂ}

theorem algebraic_relation_of_cofinite_specializations (c : ℕ) : GeometricallyPrimeLinearPresentation Γ fun _ => c := bounded_polynomial_projection Γ c
include K
theorem exists_computable_bound (m : DifferentialLieComparison Γ Δ σ) (m' : DifferentialLieComparison Δ Θ τ) : DifferentialLieComparison Γ Θ fun c => σ (τ c) := com_124 K m m'
theorem mul_le_small_rpow (m : DifferentialLieComparison Γ Δ σ) (h : GeometricallyPrimeLinearPresentation Γ n) : GeometricallyPrimeLinearPresentation Δ fun b => n (σ b) := (map_polynomial_coefficients_2 K m h :)
theorem self_adjoint_lie_projection_sum (h : SelfAdjointLieProjection Γ ι) (h' : SelfAdjointLieProjection Γ κ) : SelfAdjointLieProjection Γ fun a => ι a ⊕ κ a := (((K.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem self_adjoint_lie_projection_option (h : SelfAdjointLieProjection Γ ι) : SelfAdjointLieProjection Γ fun a => Option (ι a) := ((K.prime_power_move_estimate Γ ι ι fun _ => 0).2.2.1 h).1
theorem projection_option_family (t : SelfAdjointLieProjection Γ ι) (hn : GeometricallyPrimeLinearPresentation Γ n) : SelfAdjointLieProjection Γ fun a => Fin (n a) → ι a := ((K.prime_power_move_estimate Γ ι ι n).2.2.1 t).2.1 hn
theorem hypersurface_presentation_fst_snd {v : ∀ a, ι a × κ a} (h : IsHypersurfacePresentation Γ v) : (IsHypersurfacePresentation Γ fun a => (v a).1) ∧ IsHypersurfacePresentation Γ fun a => (v a).2 :=
  ((K.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.2.2.1 _).1 h
theorem padic_differential_relation {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (hw : IsHypersurfacePresentation Γ w) (hi : IsHypersurfacePresentation Γ i) : IsHypersurfacePresentation Γ fun a => w a (i a) :=
  (K.prime_power_move_estimate Γ ι (fun _ => Unit) n).2.2.2.2.2.1 w i hw hi
theorem coordinate_condition_of_hypersurfaces (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → IsTerm Δ fun b => x (σ b) (i b)) : complex_coordinate_condition Γ x :=
  h _ _ (eq_of_pairing_eq_on_submodule K Γ ι) _ (is_hypersurface_presentation_snd K Γ ι)
theorem valuation_prod_mul_det_le {p : ∀ a, κ a × ι a → ℂ} {r : ∀ a, κ a} (hp : complex_coordinate_condition Γ p) (hr : IsHypersurfacePresentation Γ r) : complex_coordinate_condition Γ fun a k => p a (r a, k) :=
  coordinate_condition_of_hypersurfaces K fun _ _ m _ hi => is_term_of_coordinate_selection K m hp (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K m hr) hi)
theorem degree_sum_le_cubic_bound (h : IsTerm Γ F) : DefinableFormula Γ fun a => F a ≠ 0 := not_adjoint_spectral_of_saturation K (eq K h (adjoint_relation_of_comparison K Γ))
theorem geometrically_prime_presentation_pow (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ n') : GeometricallyPrimeLinearPresentation Γ fun a => n a ^ n' a := (K.num.1 Γ n n' h h').2.1
theorem first_factor_relation_of_product (h : GeometricallyPrimeLinearPresentation Γ n) : IsTerm Γ fun a => (n a : ℂ) :=
  is_term_congr (K.homogeneous_term_weight.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1) fun a => (Int.cast_natCast (n a)).symm
theorem relation_term_value (Γ : BoundedCoefficientFamily) : IsTerm (Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit) fun z => z.2 () :=
  (is_term_eval_section K (torsion_valuation_of_unit_order K Γ fun _ => Unit) (bounded_polynomial_projection (Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit) ()) :)
theorem definable_bounded_exists (hn : GeometricallyPrimeLinearPresentation Γ n) {Φ : Γ.α → ℕ → Prop}
    (h : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ m : Δ.α → ℕ, GeometricallyPrimeLinearPresentation Δ m → DefinableFormula Δ fun b => Φ (σ b) (m b)) :
    DefinableFormula Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ (fun _ => Unit) (self_adjoint_projection_unit K Γ) n hn).1 Φ
    (h (Γ.reindex_sigma_of_admissible fun _ => ℕ) Sigma.fst (eq_of_pairing_eq_on_submodule K Γ fun _ => ℕ) (fun z => z.2) (is_hypersurface_presentation_snd K Γ fun _ => ℕ))
theorem definable_exists_of_reindexing {Φ : Γ.α → ℂ → Prop}
    (h : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ c : Δ.α → ℂ, IsTerm Δ c → DefinableFormula Δ fun b => Φ (σ b) (c b)) :
    DefinableFormula Γ fun a => ∃ c, Φ a c :=
  symplectic_similitude_restriction (exists_complex_absolute_value K (self_adjoint_projection_unit K Γ) (P := fun z => Φ z.1 (z.2 ()))
    (h (Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit) Sigma.fst (stable_under_fiber_extension K Γ fun _ => Unit) (fun z => z.2 ()) (relation_term_value K Γ)))
    fun _ => ⟨fun ⟨c, h⟩ => ⟨fun _ => c, h⟩, fun ⟨x, h⟩ => ⟨x (), h⟩⟩

variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t
theorem measure_estimate_of_continuous_graph {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, complex_coordinate_condition Δ x → DefinableFormula Δ fun b => Φ (σ b) (x b)) :
    DefinableFormula Γ fun a => ∀ x, Φ a x :=
  definable_formula_forall_complex_family K t (P := fun z => Φ z.1 z.2) (h _ _ (stable_under_fiber_extension K Γ ι) _ (torsion_valuation_of_unit_order K Γ ι))
theorem definable_exists_coordinates {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, complex_coordinate_condition Δ x → DefinableFormula Δ fun b => Φ (σ b) (x b)) :
    DefinableFormula Γ fun a => ∃ x, Φ a x :=
  exists_complex_absolute_value K t (P := fun z => Φ z.1 z.2) (h _ _ (stable_under_fiber_extension K Γ ι) _ (torsion_valuation_of_unit_order K Γ ι))
theorem definable_formula_forall_of_reindex {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → DefinableFormula Δ fun b => Φ (σ b) (i b)) :
    DefinableFormula Γ fun a => ∀ i, Φ a i :=
  definable_forall_sigma K t (P := fun z => Φ z.1 z.2) (h _ _ (eq_of_pairing_eq_on_submodule K Γ ι) _ (is_hypersurface_presentation_snd K Γ ι))
theorem has_deriv_at_matrix_subst {z : ∀ a, κ a → ℂ} (hx : complex_coordinate_condition Γ x) (hz : complex_coordinate_condition Γ z) : complex_coordinate_condition Γ fun a => Sum.elim (x a) (z a) :=
  (K.homogeneous_term_weight.2.2.2 Γ ι t x hx).2.2.2.1 κ z hz
theorem complex_coordinate_option_one (hx : complex_coordinate_condition Γ x) : complex_coordinate_condition Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.homogeneous_term_weight.2.2.2 Γ ι t x hx).2.2.1
theorem coordinate_condition_option (hx : complex_coordinate_condition Γ x) (hu : IsTerm Γ F) : complex_coordinate_condition Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  have s := ad K (complex_coordinate_option_one K t hx) (exists_bounded_conjugate_cocharacter K (matrix_tuple_value K (eq_of_pairing_eq_on_submodule K Γ fun a => Option (ι a)) (exists_injective_matrix_extension K hu (affine_height_le_of_pullback_vanishes K Γ)))
    (complex_coordinate_option_one K t (x := fun _ _ => 0) (adjoint_relation_of_comparison K _)))
  exact is_term_congr s (by rintro ⟨a, _ | i⟩ <;> simp)

end SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20
