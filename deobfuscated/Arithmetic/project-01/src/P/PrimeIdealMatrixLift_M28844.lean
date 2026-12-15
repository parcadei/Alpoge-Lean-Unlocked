import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E.PolynomialMatrices_5
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20

variable (K : NormalLevelSubgroup) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {Z : Γ.α → Set ℂ}
include K

theorem prime_ideal_matrix_lift (m : DifferentialLieComparison Γ Δ σ) (int_109 : RationalBoxApproximation Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) {F : Δ.α → ℂ} (h : IsTerm Δ F) :
    DefinableFormula Δ fun b => F b ∈ Z (σ b) :=
  ((K.derivation_pairing_1.2.2 Δ (fun _ => Unit) (self_adjoint_projection_unit K Δ)).2 (fun b x => x () ∈ Z (σ b)) (pS K m int_109 :)).2 (fun b _ => F b)
    (matrix_tuple_value K (eq_of_pairing_eq_on_submodule K Δ fun _ => Unit) h :)

theorem rational_box_approximation_of_definable_1 (h : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ c : Δ.α → ℂ, IsTerm Δ c → DefinableFormula Δ fun b => c b ∈ Z (σ b)) :
    RationalBoxApproximation Γ fun a => {u : Unit → ℂ | u () ∈ Z a} :=
  h (Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit) Sigma.fst (stable_under_fiber_extension K Γ fun _ => Unit) (fun z => z.2 ()) (relation_term_value K Γ)

theorem exists_integral_regular_representation {G : ∀ a, κ a → MvPolynomial (ι a) ℂ}
    (h : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ j : ∀ b, κ (σ b), IsHypersurfacePresentation Δ j → complex_coordinate_families_condition Δ fun b => G (σ b) (j b)) :
    complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible κ) fun z => G z.1 z.2 := h _ _ (eq_of_pairing_eq_on_submodule K Γ κ) _ (is_hypersurface_presentation_snd K Γ κ)

theorem e2 (m : DifferentialLieComparison Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : complex_coordinate_condition Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    {j : ∀ b, ι (σ b)} (hi : IsHypersurfacePresentation Δ i) (hj : IsHypersurfacePresentation Δ j) : IsTerm Δ fun b => g (σ b) (i b) (j b) := (is_term_of_coordinate_selection K m hg (bounded_bilinear_relation_complexity K hi hj :) :)

theorem row (m : DifferentialLieComparison Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : complex_coordinate_condition Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    (hi : IsHypersurfacePresentation Δ i) : complex_coordinate_condition Δ fun b => g (σ b) (i b) := (valuation_prod_mul_det_le K (coordinate_condition_comp K m hg :) hi :)

variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t

theorem is_term_fintype_sum {x : ∀ a, ι a → ℂ} (h : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → IsTerm Δ fun b => x (σ b) (i b)) :
    IsTerm Γ fun a => ∑ i, x a i := (K.homogeneous_term_weight.2.2.2 Γ ι t x (coordinate_condition_of_hypersurfaces K h)).1

theorem definable_matrix_mul_eq_one [∀ a, DecidableEq (ι a)] {g g' : ∀ a, Matrix (ι a) (ι a) ℂ} (hg : complex_coordinate_condition Γ fun a (u : ι a × ι a) => g a u.1 u.2)
    (hg' : complex_coordinate_condition Γ fun a (u : ι a × ι a) => g' a u.1 u.2) : DefinableFormula Γ fun a => g a * g' a = 1 := by
  refine symplectic_similitude_restriction (P := fun a => ∀ i j, (i = j → ∑ k, g a i k * g' a k j = 1) ∧ (¬ i = j → ∑ k, g a i k * g' a k j = 0))
    (definable_formula_forall_of_reindex K t fun Δ σ m i hi => definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K m t :) fun Θ τ m' j hj => ?_) fun a => Matrix.ext_iff.symm.trans
      (forall₂_congr fun i j => by rw [Matrix.mul_apply, Matrix.one_apply]; by_cases e : i = j <;> simp [e])
  have M := exists_computable_bound K m m'
  have s : IsTerm Θ fun c => ∑ k, g (σ (τ c)) (i (τ c)) k * g' (σ (τ c)) k (j c) := is_term_fintype_sum K (self_adjoint_lie_projection_reindex K M t :) fun Ξ ρ m'' k hk =>
    (exists_bounded_conjugate_cocharacter K (e2 K (exists_computable_bound K M m'' :) hg (map_polynomial_coefficients_2 K (exists_computable_bound K m' m'' :) hi :) hk :) (e2 K (exists_computable_bound K M m'' :) hg' hk (map_polynomial_coefficients_2 K m'' hj :) :) :)
  have d := deriv_adjoint_exponential K (map_polynomial_coefficients_2 K m' hi :) hj
  exact (ana_103 K (res_100 K d (eq K s (affine_height_le_of_pullback_vanishes K Θ))) (res_100 K (not_adjoint_spectral_of_saturation K d) (eq K s (adjoint_relation_of_comparison K Θ))) :)

variable [∀ a, Fintype (κ a)] (t' : SelfAdjointLieProjection Γ κ) {Φ : ∀ a, (κ a → ι a → ℂ) → Prop}
  (h : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    (complex_coordinate_condition Δ fun b (u : κ (σ b) × ι (σ b)) => x b u.1 u.2) → DefinableFormula Δ fun b => Φ (σ b) (x b))
include t' h

theorem summand_witt_lift : DefinableFormula Γ fun a => ∃ x, Φ a x :=
  symplectic_similitude_restriction (definable_exists_coordinates K (pri_110 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun ⟨x, e⟩ => ⟨fun u => x u.1 u.2, e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩

theorem valuation_matrix_aeval : DefinableFormula Γ fun a => ∀ x, Φ a x :=
  symplectic_similitude_restriction (measure_estimate_of_continuous_graph K (pri_110 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun e _ => e _, fun e x => e fun u => x u.1 u.2⟩

end ProjectiveVarieties_1.E.PolynomialMatrices_5
