import P.InseparableResidueComparison_M45289
import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E.binary_cubic_value_1
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20
section
variable (K : NormalLevelSubgroup) (P : mv_polynomial_data_condition) {Γ Δ : BoundedCoefficientFamily} {V J : Γ.α → Type} [∀ a, period_endomorphism_algebra (V a)] [∀ a, period_endomorphism_algebra (J a)]
  {A B : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ}

theorem coordinate_field_condition_congr (h : complex_coordinate_families_condition Γ A) (e : ∀ a, B a = A a) : complex_coordinate_families_condition Γ B := (funext e : B = A) ▸ h
theorem weighted_product_pos_and_bound {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℂ) : rename f p = aeval (fun i => (X (f i) : MvPolynomial τ ℂ)) p :=
  DFunLike.congr_fun (algHom_ext fun i => by rw [rename_X, aeval_X] : rename f = aeval fun i => (X (f i) : MvPolynomial τ ℂ)) p
include K in
theorem exists_integral_regular_representation (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ j : ∀ b, J (σ b), IsHypersurfacePresentation Δ j → complex_coordinate_families_condition Δ fun b => G (σ b) (j b)) : InseparableResidueComparison Γ G :=
  h _ _ (eq_of_pairing_eq_on_submodule K Γ J) _ (is_hypersurface_presentation_snd K Γ J)
include K in
theorem theta_polynomial_criterion {σ : Δ.α → Γ.α} (m : DifferentialLieComparison Γ Δ σ) (h : InseparableResidueComparison Γ G) {j : ∀ b, J (σ b)} (hj : IsHypersurfacePresentation Δ j) : complex_coordinate_families_condition Δ fun b => G (σ b) (j b) :=
  (coordinate_components_invariant_1 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : SelfAdjointLieProjection Γ V)
include P t
theorem coordinate_field_condition_var {i : ∀ a, V a} (h : IsHypersurfacePresentation Γ i) : complex_coordinate_families_condition Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem centralizer_commute_image {F : Γ.α → ℂ} (h : IsTerm Γ F) : complex_coordinate_families_condition Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem canonical_height_comparison (h : complex_coordinate_families_condition Γ A) (h' : complex_coordinate_families_condition Γ B) : complex_coordinate_families_condition Γ fun a => A a + B a := ((P.1 Γ V t).2.2.1 A B h h').1
variable [∀ a, Fintype (J a)] (t' : SelfAdjointLieProjection Γ J)
include t'
theorem coordinate_field_sum (h : InseparableResidueComparison Γ G) : complex_coordinate_families_condition Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem coordinate_field_aeval (h : InseparableResidueComparison Γ G) {f : ∀ a, MvPolynomial (J a) ℂ} (hf : complex_coordinate_families_condition Γ f) : complex_coordinate_families_condition Γ fun a => aeval (G a) (f a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.1 f hf
end

variable (K : NormalLevelSubgroup) (P : mv_polynomial_data_condition) {Γ : BoundedCoefficientFamily} {s N : Γ.α → ℕ} (hs : GeometricallyPrimeLinearPresentation Γ s) (hN : GeometricallyPrimeLinearPresentation Γ N)
include K hs hN
theorem relation_term_self_adjoint_projection : SelfAdjointLieProjection Γ fun a => RelationTerm (s a) (N a) := pri_110 K (analytic_relation_fraction K (prime_linear_presentation_add K hs (algebraic_relation_of_cofinite_specializations 1))) (analytic_relation_fraction K hN)
include P

theorem coordinate_field_of_germ_comparison {G : ∀ a, Fin (s a + 1) → is_polynomial_map (N a) ℂ} (hG : InseparableResidueComparison Γ G) : complex_coordinate_families_condition Γ fun a => analytic_germ_comparison_1 (G a) :=
  (P.1 Γ _ (relation_term_self_adjoint_projection K hs hN)).2.2.2.1 (fun a => s a + 1) (fun a u => rename (fun i => (u.2, i)) (G a u.1)) (prime_linear_presentation_add K hs (algebraic_relation_of_cofinite_specializations 1))
    (exists_integral_regular_representation K fun Δ σ m u hu => coordinate_field_condition_congr (coordinate_field_aeval P (self_adjoint_lie_projection_reindex K m (relation_term_self_adjoint_projection K hs hN)) (self_adjoint_lie_projection_reindex K m (analytic_relation_fraction K hN)) (G := fun b i => X ((u b).2, i))
      (exists_integral_regular_representation K fun _ _ m' _ hi => coordinate_field_condition_var P (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') (relation_term_self_adjoint_projection K hs hN)) (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K m' (hypersurface_presentation_fst_snd K hu).2) hi))
      (theta_polynomial_criterion K m hG (hypersurface_presentation_fst_snd K hu).1)) fun _ => weighted_product_pos_and_bound _ _)

attribute [local irreducible] transform_matrix_polynomial matrix_action_on_polynomial slice_intersection_dimension_bound complex_coordinate_families_condition IsTerm DefinableFormula IsHypersurfacePresentation SelfAdjointLieProjection
variable {F : ∀ a, matrix_coordinate_polynomial (s a) (N a) ℂ} (hF : complex_coordinate_families_condition Γ F)
include hF

theorem coordinate_field_of_slice {z : ∀ a, RelationTerm (s a) (N a) → ℂ} (hz : complex_coordinate_condition Γ z) : complex_coordinate_families_condition Γ fun a => slice_intersection_dimension_bound (F a) (z a) := by
  refine coordinate_field_condition_congr (coordinate_field_aeval P (analytic_relation_fraction K hN) (relation_term_self_adjoint_projection K hs hN) (G := fun a q => if q.1 = 0 then X q.2 else C (z a q)) (exists_integral_regular_representation K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [slice_intersection_dimension_bound]
  have c : DefinableFormula Δ fun b => (q b).1 = 0 := symplectic_similitude_restriction (padic_inv_norm_le_of_dvd K (pri_104 K (hypersurface_presentation_fst_snd K hq).1) (algebraic_relation_of_cofinite_specializations 0)) fun b => by
    rw [Nat.le_zero, Fin.ext_iff]
    rfl
  have t := self_adjoint_lie_projection_reindex K m (analytic_relation_fraction K hN)
  refine coordinate_field_condition_congr (canonical_height_comparison P t (coordinate_field_mul K (centralizer_commute_image P t ((K.homogeneous_term_weight.1 Δ _ _ (affine_height_le_of_pullback_vanishes K Δ) (adjoint_relation_of_comparison K Δ)).2.2.2.2.2 _ c)) (coordinate_field_condition_var P t (hypersurface_presentation_fst_snd K hq).2))
    (centralizer_commute_image P t ((K.homogeneous_term_weight.1 Δ _ _ (adjoint_relation_of_comparison K Δ) (is_term_of_coordinate_selection K m hz hq)).2.2.2.2.2 _ c))) fun b => ?_
  split_ifs <;> simp

variable {g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ} (hg : complex_coordinate_condition Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2)
include hg

theorem coordinate_field_matrix_action : complex_coordinate_families_condition Γ fun a => matrix_action_on_polynomial (g a) (F a) := by
  refine coordinate_field_condition_congr (coordinate_field_aeval P (relation_term_self_adjoint_projection K hs hN) (relation_term_self_adjoint_projection K hs hN) (G := fun a q => ∑ j, C (g a q.2 j) * X (q.1, j)) (exists_integral_regular_representation K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [matrix_action_on_polynomial]
  refine coordinate_field_sum P (self_adjoint_lie_projection_reindex K m (relation_term_self_adjoint_projection K hs hN)) (self_adjoint_lie_projection_reindex K m (analytic_relation_fraction K hN)) (G := fun b j => C (g (σ b) (q b).2 j) * X ((q b).1, j))
    (exists_integral_regular_representation K fun Θ τ m' j hj => ?_)
  have t := self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') (relation_term_self_adjoint_projection K hs hN)
  have a := centralizer_commute_image P t (is_term_of_coordinate_selection K (exists_computable_bound K m m') hg (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K m' (hypersurface_presentation_fst_snd K hq).2) hj))
  have b := coordinate_field_condition_var P t (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K m' (hypersurface_presentation_fst_snd K hq).1) hj)
  exact coordinate_field_mul K a b

theorem coordinate_field_transform : complex_coordinate_families_condition Γ fun a => transform_matrix_polynomial (g a) (F a) := by
  refine coordinate_field_condition_congr (coordinate_field_sum P (relation_term_self_adjoint_projection K hs hN) (pri_110 K (relation_term_self_adjoint_projection K hs hN) (analytic_relation_fraction K hN))
    (G := fun a u => C (g a u.1.2 u.2) * (X (u.1.1, u.2) * pderiv u.1 (F a))) (exists_integral_regular_representation K fun Δ σ m u hu => ?_)) fun a => ?_
  · have t := self_adjoint_lie_projection_reindex K m (relation_term_self_adjoint_projection K hs hN)
    have h1 := (hypersurface_presentation_fst_snd K hu).1
    have a := centralizer_commute_image P t (is_term_of_coordinate_selection K m hg (bounded_bilinear_relation_complexity K (hypersurface_presentation_fst_snd K h1).2 (hypersurface_presentation_fst_snd K hu).2))
    have b := coordinate_field_condition_var P t (bounded_bilinear_relation_complexity K (hypersurface_presentation_fst_snd K h1).1 (hypersurface_presentation_fst_snd K hu).2)
    have c := coordinate_field_condition_pderiv_1 K t (coordinate_components_invariant_1 K m hF) h1
    exact coordinate_field_mul K a (coordinate_field_mul K b c)
  · simp only [transform_matrix_polynomial, Fintype.sum_prod_type]

omit hg in
theorem inj : DefinableFormula Γ fun a => ∀ Y, transform_matrix_polynomial Y (F a) = 0 → Y = 0 := by
  have t := pri_110 K (analytic_relation_fraction K hN) (analytic_relation_fraction K hN)
  refine symplectic_similitude_restriction (measure_estimate_of_continuous_graph K t (Φ := fun a y => (∀ x, eval x (transform_matrix_polynomial (Matrix.of fun i j => y (i, j)) (F a)) = 0) → ∀ u, y u = 0)
    fun Δ σ m y hy => res_100 K ?_ ?_) fun a => ⟨fun h y e u => ?_, fun h Y e => ?_⟩
  · have q := coordinate_field_transform K P (mul_le_small_rpow K m hs) (mul_le_small_rpow K m hN) (F := fun b => F (σ b)) (coordinate_components_invariant_1 K m hF) (g := fun b => Matrix.of fun i j => y b (i, j)) hy
    refine measure_estimate_of_continuous_graph K (self_adjoint_lie_projection_reindex K m (relation_term_self_adjoint_projection K hs hN)) (Φ := fun b x => eval x (transform_matrix_polynomial (Matrix.of fun i j => y b (i, j)) (F (σ b))) = 0)
      fun Θ τ m' x hx => ?_
    exact eq K (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') (relation_term_self_adjoint_projection K hs hN)) (coordinate_components_invariant_1 K m' q) hx) (adjoint_relation_of_comparison K Θ)
  · exact definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K m t) (Φ := fun b u => y b u = 0) fun Θ τ m' u hu => eq K (is_term_of_coordinate_selection K m' hy hu) (adjoint_relation_of_comparison K Θ)
  · exact congrFun (congrFun (h _ (MvPolynomial.funext fun x => (e x).trans (map_zero _).symm)) u.1) u.2
  · exact Matrix.ext fun i j => h (fun u => Y u.1 u.2) (fun x => (congrArg (eval x) e).trans (map_zero _)) (i, j)
end ProjectiveVarieties_1.E.binary_cubic_value_1

namespace ProjectiveVarieties_1.E
theorem matrix_condition_of_effective_level : EffectiveLevelHypotheses → mv_polynomial_data_condition → lattice_condition := fun f P _ _ _ hs hN =>
  ⟨fun _ h => binary_cubic_value_1.coordinate_field_of_germ_comparison f.toNormalLevelSubgroup P hs hN h, fun _ h => ⟨fun _ g => ⟨binary_cubic_value_1.coordinate_field_matrix_action f.toNormalLevelSubgroup P hs hN h g, binary_cubic_value_1.coordinate_field_transform f.toNormalLevelSubgroup P hs hN h g⟩,
    fun _ z => binary_cubic_value_1.coordinate_field_of_slice f.toNormalLevelSubgroup P hs hN h z, binary_cubic_value_1.inj f.toNormalLevelSubgroup P hs hN h⟩⟩
end ProjectiveVarieties_1.E
