import P.InseparableResidueComparison_M45289
import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20
namespace dedekind_weierstrass_of_integrality
abbrev compatible_level_coordinates (N p a : ℕ) : Type := Fin N × (Fin a → Fin p → Fin N)
section
variable {N p a : ℕ} {J : Type} (e : ℕ) (G : J → is_polynomial_map N ℂ) (q : compatible_level_coordinates N p a → is_polynomial_map N ℂ) (x : Fin N → ℂ) (w : Fin p × Fin N → ℂ)
def max_101 (u u' : compatible_level_coordinates N p a) : ℂ := x u'.1 ^ e * (∏ t, (Matrix.of fun i j => w (i, u'.2 t j)).det) * eval x (q u)
def vector_submodule_of_matrix : Prop := (∀ v : Fin p × J, ∑ m, eval x (pderiv m (G v.2)) * w (v.1, m) = 0) → ∀ v : compatible_level_coordinates N p a × compatible_level_coordinates N p a, max_101 e q x w v.1 v.2 = max_101 e q x w v.2 v.1
def differential_field_condition_11 : Prop := WittCoordinateLift G x → (¬ ∀ u, eval x (q u) = 0) ∧ ∀ w, vector_submodule_of_matrix e G q x w
def block_matrix_data (D : ℕ) : Prop := (∀ u, (q u).IsHomogeneous D) ∧ ∀ x, differential_field_condition_11 e G q x
end
theorem iff_exists_bounded_block_data {N : ℕ} {J : Type} (n a b e : ℕ) (G : J → is_polynomial_map N ℂ) : polynomial_map_bounds n a b e G ↔
    ∃ q : compatible_level_coordinates N (n + 1) a → is_polynomial_map N ℂ, (∀ u, (q u).totalDegree ≤ e + a * (n + 1) + b) ∧ block_matrix_data e G q (e + a * (n + 1) + b) :=
  ⟨fun ⟨γ, h1, h2⟩ => ⟨fun u => γ u.1 u.2, fun _ => (h1 _ _).totalDegree_le, fun _ => h1 _ _, fun x p => ⟨fun z => (h2 x p).1.elim fun l ⟨S, s⟩ => s (z (l, S)),
    fun w t v => (h2 x p).2 (fun i m => w (i, m)) (fun i j => t (i, j)) v.1.1 v.2.1 v.1.2 v.2.2⟩⟩,
  fun ⟨q, _, h1, h2⟩ => ⟨fun l S => q (l, S), fun _ _ => h1 _, fun x p => ⟨(not_forall.1 (h2 x p).1).elim fun u s => ⟨u.1, u.2, s⟩,
    fun w t l l' S S' => (h2 x p).2 (fun u => w u.1 u.2) (fun u => t u.1 u.2) ((l, S), (l', S'))⟩⟩⟩
structure IrreducibleChartCriterion (Γ : BoundedCoefficientFamily) {J : Γ.α → Type} [∀ z, period_endomorphism_algebra (J z)] {N p a : Γ.α → ℕ} (e : Γ.α → ℕ) (G : ∀ z, J z → is_polynomial_map (N z) ℂ) (q : ∀ z, compatible_level_coordinates (N z) (p z) (a z) → is_polynomial_map (N z) ℂ) : Prop where
  t : SelfAdjointLieProjection Γ J
  N : GeometricallyPrimeLinearPresentation Γ N
  p : GeometricallyPrimeLinearPresentation Γ p
  a : GeometricallyPrimeLinearPresentation Γ a
  e : GeometricallyPrimeLinearPresentation Γ e
  G : InseparableResidueComparison Γ G
  q : InseparableResidueComparison Γ q
variable (K : NormalLevelSubgroup) (M : laurent_arithmetic_geometry_condition) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, period_endomorphism_algebra (J z)] {N p a e : Γ.α → ℕ} {G : ∀ z, J z → is_polynomial_map (N z) ℂ}
  {q : ∀ z, compatible_level_coordinates (N z) (p z) (a z) → is_polynomial_map (N z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {w : ∀ z, Fin (p z) × Fin (N z) → ℂ}
include K
theorem coordinate_field_condition_of_hypersurface (m : DifferentialLieComparison Γ Δ σ) (h : InseparableResidueComparison Γ G) {j : ∀ b, J (σ b)} (hj : IsHypersurfacePresentation Δ j) : complex_coordinate_families_condition Δ fun b => G (σ b) (j b) := (coordinate_components_invariant_1 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem residue_comparison_comp (m : DifferentialLieComparison Γ Δ σ) (h : InseparableResidueComparison Γ G) : InseparableResidueComparison Δ fun b => G (σ b) := (coordinate_field_condition_of_hypersurface K (com_124 K m (eq_of_pairing_eq_on_submodule K Δ fun b => J (σ b))) h (is_hypersurface_presentation_snd K Δ fun b => J (σ b)) :)
theorem coordinate_field_of_hypersurface_1 (h : InseparableResidueComparison Γ G) {j : ∀ b, J b} (hj : IsHypersurfacePresentation Γ j) : complex_coordinate_families_condition Γ fun b => G b (j b) := (coordinate_field_condition_of_hypersurface K (K.mor Γ J).1 h hj :)
theorem self_adjoint_projection_of_coordinates (hN : GeometricallyPrimeLinearPresentation Γ N) (hp : GeometricallyPrimeLinearPresentation Γ p) (ha : GeometricallyPrimeLinearPresentation Γ a) : SelfAdjointLieProjection Γ fun z => compatible_level_coordinates (N z) (p z) (a z) := pri_110 K (analytic_relation_fraction K hN) (projection_option_family K (projection_option_family K (analytic_relation_fraction K hN) hp) ha)
theorem IrreducibleChartCriterion.exists_simple_lie_algebra_realization (h : IrreducibleChartCriterion Γ e G q) (m : DifferentialLieComparison Γ Δ σ) : IrreducibleChartCriterion Δ (fun b => e (σ b)) (fun b => G (σ b)) fun b => q (σ b) :=
  ⟨self_adjoint_lie_projection_reindex K m h.t, mul_le_small_rpow K m h.N, mul_le_small_rpow K m h.p, mul_le_small_rpow K m h.a, mul_le_small_rpow K m h.e, (residue_comparison_comp K m h.G :), (residue_comparison_comp K m h.q :)⟩
theorem exists_product_coeff_of_bounded_degree (h : IrreducibleChartCriterion Γ e G q) (hx : complex_coordinate_condition Γ x) (hw : complex_coordinate_condition Γ w) {v : ∀ z, Fin (p z) × J z} (wed_100 : IsHypersurfacePresentation Γ v) : DefinableFormula Γ fun z => ∑ m, eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m) = 0 := by
  have g : complex_coordinate_families_condition Γ fun z => G z (v z).2 := coordinate_field_of_hypersurface_1 K h.G (hypersurface_presentation_fst_snd K wed_100).2
  have r : complex_coordinate_condition Γ fun z m => w z ((v z).1, m) := valuation_prod_mul_det_le K hw (hypersurface_presentation_fst_snd K wed_100).1
  have s : complex_coordinate_condition Γ fun z m => eval (x z) (pderiv m (G z (v z).2)) := coordinate_condition_of_hypersurfaces K fun _ _ m _ hi => by
    have y := analytic_relation_fraction K (mul_le_small_rpow K m h.N)
    have g' := coordinate_components_invariant_1 K m g
    have x' := coordinate_condition_comp K m hx
    have d := coordinate_field_condition_pderiv_1 K y g' hi
    exact (flat_step_of_bounded_projectors K y d x' :)
  exact eq K (K.homogeneous_term_weight.2.2.2 Γ _ (analytic_relation_fraction K h.N) (fun z m => eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m)) (exists_bounded_conjugate_cocharacter K s r)).1 (adjoint_relation_of_comparison K Γ)
include M
theorem determinant_spectral_bound (hp : GeometricallyPrimeLinearPresentation Γ p) (hw : complex_coordinate_condition Γ w) {S : ∀ z, Fin (p z) → Fin (N z)} (hS : IsHypersurfacePresentation Γ S) : IsTerm Γ fun z => (Matrix.of fun i j => w z (i, S z j)).det :=
  M.2.2.2 Γ p (fun z u => w z (u.1, S z u.2)) hp (coordinate_condition_of_hypersurfaces K fun _ _ m _ hu => (is_term_of_coordinate_selection K m hw (bounded_bilinear_relation_complexity K (hypersurface_presentation_fst_snd K hu).1 (padic_differential_relation K (map_polynomial_coefficients_2 K m hS) (hypersurface_presentation_fst_snd K hu).2)) :))
theorem sd (h : IrreducibleChartCriterion Γ e G q) (hx : complex_coordinate_condition Γ x) (hw : complex_coordinate_condition Γ w) {u u' : ∀ z, compatible_level_coordinates (N z) (p z) (a z)} (hu : IsHypersurfacePresentation Γ u) (hu' : IsHypersurfacePresentation Γ u') : IsTerm Γ fun z => max_101 (e z) (q z) (x z) (w z) (u z) (u' z) := by
  have r : IsHypersurfacePresentation Γ fun z => (u' z).2 := (hypersurface_presentation_fst_snd K hu').2
  have s : complex_coordinate_condition Γ fun z t => (Matrix.of fun i j => w z (i, (u' z).2 t j)).det := coordinate_condition_of_hypersurfaces K fun _ _ m _ ht => (determinant_spectral_bound K M (mul_le_small_rpow K m h.p) (coordinate_condition_comp K m hw) (padic_differential_relation K (map_polynomial_coefficients_2 K m r) ht) :)
  exact exists_bounded_conjugate_cocharacter K (exists_bounded_conjugate_cocharacter K (exists_uniform_valuation_bound_of_is_algebraic K (is_term_eval_section K hx (hypersurface_presentation_fst_snd K hu').1) h.e) (K.homogeneous_term_weight.2.2.2 Γ _ (analytic_relation_fraction K h.a) _ s).2.1) (flat_step_of_bounded_projectors K (analytic_relation_fraction K h.N) (coordinate_field_of_hypersurface_1 K h.q hu) hx)
variable [∀ z, Fintype (J z)]
theorem evr_100 (h : IrreducibleChartCriterion Γ e G q) (hx : complex_coordinate_condition Γ x) (hw : complex_coordinate_condition Γ w) : DefinableFormula Γ fun z => vector_submodule_of_matrix (e z) (G z) (q z) (x z) (w z) := by
  have y := self_adjoint_projection_of_coordinates K h.N h.p h.a
  have s : DefinableFormula Γ fun z => ∀ v : Fin (p z) × J z, ∑ m, eval (x z) (pderiv m (G z v.2)) * w z (v.1, m) = 0 :=
    definable_formula_forall_of_reindex K (pri_110 K (analytic_relation_fraction K h.p) h.t) fun _ _ m _ wed_100 => (exists_product_coeff_of_bounded_degree K (h.exists_simple_lie_algebra_realization K m) (coordinate_condition_comp K m hx) (coordinate_condition_comp K m hw) wed_100 :)
  have r : DefinableFormula Γ fun z => ∀ v : compatible_level_coordinates (N z) (p z) (a z) × compatible_level_coordinates (N z) (p z) (a z), max_101 (e z) (q z) (x z) (w z) v.1 v.2 = max_101 (e z) (q z) (x z) (w z) v.2 v.1 :=
    definable_formula_forall_of_reindex K (pri_110 K y y) fun _ _ m _ wed_100 => (eq K (sd K M (h.exists_simple_lie_algebra_realization K m) (coordinate_condition_comp K m hx) (coordinate_condition_comp K m hw) (hypersurface_presentation_fst_snd K wed_100).1 (hypersurface_presentation_fst_snd K wed_100).2)
      (sd K M (h.exists_simple_lie_algebra_realization K m) (coordinate_condition_comp K m hx) (coordinate_condition_comp K m hw) (hypersurface_presentation_fst_snd K wed_100).2 (hypersurface_presentation_fst_snd K wed_100).1) :)
  exact res_100 K s r
theorem blm_100 (pf : mv_polynomial_data_condition) (h : IrreducibleChartCriterion Γ e G q) (hx : complex_coordinate_condition Γ x) : DefinableFormula Γ fun z => differential_field_condition_11 (e z) (G z) (q z) (x z) := by
  have s : DefinableFormula Γ fun z => ∀ u, eval (x z) (q z u) = 0 :=
    definable_formula_forall_of_reindex K (self_adjoint_projection_of_coordinates K h.N h.p h.a) fun Δ _ m _ hu => (eq K (flat_step_of_bounded_projectors K (analytic_relation_fraction K (mul_le_small_rpow K m h.N)) (coordinate_field_condition_of_hypersurface K m h.q hu) (coordinate_condition_comp K m hx)) (adjoint_relation_of_comparison K Δ) :)
  have r : DefinableFormula Γ fun z => ∀ w, vector_submodule_of_matrix (e z) (G z) (q z) (x z) w := measure_estimate_of_continuous_graph K (pri_110 K (analytic_relation_fraction K h.p) (analytic_relation_fraction K h.N)) fun _ _ m _ hw => (evr_100 K M (h.exists_simple_lie_algebra_realization K m) (coordinate_condition_comp K m hx) hw :)
  have c : DefinableFormula Γ fun z => WittCoordinateLift (G z) (x z) := pow_mul_mem_of_span_mul_le K (analytic_relation_fraction K h.N) (S := fun z => {x | WittCoordinateLift (G z) x}) (pf.2 Γ J h.t N G h.N h.G).1 hx
  exact res_100 K c (ana_103 K (not_adjoint_spectral_of_saturation K s) r)
theorem def_100 (matrix_coordinate_polynomial_of_nondegenerate : mv_polynomial_relation_hypothesis) (pf : mv_polynomial_data_condition) (h : IrreducibleChartCriterion Γ e G q) {D : Γ.α → ℕ} (hD : GeometricallyPrimeLinearPresentation Γ D) : DefinableFormula Γ fun z => block_matrix_data (e z) (G z) (q z) (D z) := by
  have s : DefinableFormula Γ fun z => ∀ u, (q z u).IsHomogeneous (D z) := definable_formula_forall_of_reindex K (self_adjoint_projection_of_coordinates K h.N h.p h.a) fun Δ _ m _ hu =>
    have k := matrix_coordinate_polynomial_of_nondegenerate.1 Δ _ (analytic_relation_fraction K (mul_le_small_rpow K m h.N))
    ((k.2 _ _ _ (k.1 (fun _ _ => 0) (adjoint_relation_of_comparison K _)) (coordinate_field_condition_of_hypersurface K m h.q hu) (mul_le_small_rpow K m hD)).2.2.1 :)
  have r : DefinableFormula Γ fun z => ∀ x, differential_field_condition_11 (e z) (G z) (q z) x := measure_estimate_of_continuous_graph K (analytic_relation_fraction K h.N) fun _ _ m _ hx => (blm_100 K M pf (h.exists_simple_lie_algebra_realization K m) hx :)
  exact ana_103 K s r
end dedekind_weierstrass_of_integrality
open dedekind_weierstrass_of_integrality in
theorem polynomial_bound_of_level_relations : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → polynomial_degree_condition_8 := fun f matrix_coordinate_polynomial_of_nondegenerate pf Γ J _ _ t N G hN hG n a b e hn ha hb he => by
  have K := f.toNormalLevelSubgroup
  have hp : GeometricallyPrimeLinearPresentation Γ fun z => n z + 1 := prime_linear_presentation_add K hn (algebraic_relation_of_cofinite_specializations 1)
  have hD : GeometricallyPrimeLinearPresentation Γ fun z => e z + a z * (n z + 1) + b z := prime_linear_presentation_add K (prime_linear_presentation_add K he (prime_presentation_mul K ha hp)) hb
  exact symplectic_similitude_restriction (matrix_coordinate_polynomial_of_nondegenerate.2.2 Γ _ (self_adjoint_projection_of_coordinates K hN hp ha) N _ (fun z q => block_matrix_data (e z) (G z) q (e z + a z * (n z + 1) + b z)) hN hD fun _ _ q m hq =>
    (def_100 K f.more matrix_coordinate_polynomial_of_nondegenerate pf ⟨self_adjoint_lie_projection_reindex K m t, mul_le_small_rpow K m hN, mul_le_small_rpow K m hp, mul_le_small_rpow K m ha, mul_le_small_rpow K m he, (residue_comparison_comp K m hG :), hq⟩ (mul_le_small_rpow K m hD) :)) fun z => iff_exists_bounded_block_data _ _ _ _ _
end ProjectiveVarieties_1.E
