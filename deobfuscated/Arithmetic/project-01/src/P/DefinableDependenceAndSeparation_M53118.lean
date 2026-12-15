import P.HomogeneousGradientEstimate_M24009
import P.DefinableIrreducibleChartCriterion_M87917
import P.AuxiliaryQuarticBounds_M18829
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ParametricPolynomialCharts
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22 UniformPoints_1.RecursivePolynomials
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation NaturalScalarFamilyCondition)
open SmoothHypersurfaces_1.EffectiveForm_1.RecursiveMeasure (not_countable_image_ball pm)
def mutual_dependence_and_separation_1 {s r : ℕ} (n : ℕ) (y : Fin n → ℂ) (u v : Fin s ⊕ Fin r → ℂ) : Prop :=
  (∃ a : Fin n → ℂ, (∀ l, NaturalScalarFamilyCondition n y (a l)) ∧ ∀ o, bounded_family_relation n (Sum.elim a u) (v o) ∧ bounded_family_relation n (Sum.elim a v) (u o)) ∧ (u = v ∨ ∃ P, ChainMatrixConditions n y P ∧ eval u P = 0 ∧ eval v P ≠ 0)
def complex_sequence_estimate {N s r : ℕ} (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) (i : ℕ) : Prop :=
  ¬ IrreducibleChartCriterion m (homogeneous_gradient_estimate C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, ChainMatrixConditions n (pre e n) A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, Int_100 n (pre e n) (η i) m (f i o)) ∨
    ∃ j ≤ n, j ≠ i ∧ mutual_dependence_and_separation_1 n (pre e n) (η i) (η j)
section
variable {Γ : BoundedCoefficientFamily} {n m C N s r i : Γ.α → ℕ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, ℕ → Fin (s a) ⊕ Fin (r a) → ℂ} {f : ∀ a, ℕ → Option (Fin (r a)) → ℂ} (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup)
include K
theorem definable_dependence_and_separation {y : ∀ a, Fin (n a) → ℂ} {u v : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} (hn : GeometricallyPrimeLinearPresentation Γ n) (hs : GeometricallyPrimeLinearPresentation Γ s) (hr : GeometricallyPrimeLinearPresentation Γ r) (hy : complex_coordinate_condition Γ y) (hu : complex_coordinate_condition Γ u) (wed_100 : complex_coordinate_condition Γ v) :
    DefinableFormula Γ fun a => mutual_dependence_and_separation_1 (n a) (y a) (u a) (v a) := by
  have projection_bound_of_split_quotient := self_adjoint_of_geometrically_prime K hn
  have ye := cont_diff_at_smul_fderiv_apply K (self_adjoint_of_geometrically_prime K hs) (self_adjoint_of_geometrically_prime K hr)
  have a1 := mem_of_determinant_product_equations K projection_bound_of_split_quotient (Φ := fun a c => (∀ l, NaturalScalarFamilyCondition (n a) (y a) (c l)) ∧ ∀ o, bounded_family_relation (n a) (Sum.elim c (u a)) (v a o) ∧ bounded_family_relation (n a) (Sum.elim c (v a)) (u a o)) fun Δ σ μ c hc => by
    have n₁ := mul_le_small_rpow K μ hn
    have t₁ := lie_projection_bound_mono K μ projection_bound_of_split_quotient
    have t₂ := lie_projection_bound_mono K μ ye
    have y₁ := valuation_nat_eq_one_of_comap_eq K μ hy
    have u₁ := valuation_nat_eq_one_of_comap_eq K μ hu
    have v₁ := valuation_nat_eq_one_of_comap_eq K μ wed_100
    have evr_100 := dependent_add_iterate K t₁ t₁ n₁ y₁ hc
    have blm_100 := definable_forall_bounded_relation K (cont_diff_at_smul_fderiv_apply K t₁ t₂) t₂ n₁ (bounded_aeval_of_common_denominator K t₁ hc u₁) v₁
    have def_100 := definable_forall_bounded_relation K (cont_diff_at_smul_fderiv_apply K t₁ t₂) t₂ n₁ (bounded_aeval_of_common_denominator K t₁ hc v₁) u₁
    have b := ana_103 K evr_100 (ana_103 K blm_100 def_100)
    exact symplectic_similitude_restriction b fun _ => and_congr_right' forall_and.symm
  have a2 := definable_eq K ye hu wed_100
  have a3 := definable_formula_substitution K projection_bound_of_split_quotient ye hn hy (Φ := fun a P => eval (u a) P = 0 ∧ eval (v a) P ≠ 0) fun Δ σ μ P hP => by
    have t₂ := lie_projection_bound_mono K μ ye
    have u₁ := valuation_nat_eq_one_of_comap_eq K μ hu
    have v₁ := valuation_nat_eq_one_of_comap_eq K μ wed_100
    have b := ana_103 K (tendsto_padic_of_pow_dvd_sub K (is_term_eval K t₂ hP u₁)) (o153732 K (tendsto_padic_of_pow_dvd_sub K (is_term_eval K t₂ hP v₁)))
    exact b
  have a := ana_103 K a1 (definable_formula_or K a2 a3)
  exact a
theorem definable_gradient_estimate (he : complex_coordinate_condition Γ e) (hi : GeometricallyPrimeLinearPresentation Γ i) : complex_coordinate_condition Γ fun a => homogeneous_gradient_estimate (C a) (e a) (i a) :=
  coordinate_condition_of_terms K (x := fun a => homogeneous_gradient_estimate (C a) (e a) (i a)) fun Δ σ μ l hl => by
    have l' : GeometricallyPrimeLinearPresentation Δ fun z => (l z).1 := (presentation_iff_geometry_fst K (n := fun z => C (σ z))).1 hl
    have p := prime_presentation_pair K (mul_le_small_rpow K μ hi) l'
    have a := is_term_of_hypersurface K μ he p
    exact a
variable (hn : GeometricallyPrimeLinearPresentation Γ n) (hm : GeometricallyPrimeLinearPresentation Γ m) (hC : GeometricallyPrimeLinearPresentation Γ C) (hN : GeometricallyPrimeLinearPresentation Γ N) (hs : GeometricallyPrimeLinearPresentation Γ s) (hr : GeometricallyPrimeLinearPresentation Γ r) (he : complex_coordinate_condition Γ e) (hξ : complex_coordinate_condition Γ ξ) (hη : InvolutionPreservingRepresentation Γ η) (hf : InvolutionPreservingRepresentation Γ f)
include hn hm hC hN hs hr he hξ hη hf
theorem definable_sequence_estimate (hi : GeometricallyPrimeLinearPresentation Γ i) : DefinableFormula Γ fun a => complex_sequence_estimate (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) (i a) := by
  have t := self_adjoint_of_geometrically_prime K hn
  have y := complex_coordinate_precompose K (n := n) he
  have u := coordinate_condition_of_presentation K hη hi
  have g := coordinate_condition_of_presentation K hf hi
  have a0 := o153732 K (definable_irreducible_chart_criterion K hm hC hN hs hr (definable_gradient_estimate K he hi) hξ u g)
  have a1 := exists_vanishing_chart_polynomial K t hn y hr g
  have a2 := exists_integral_lie_realization K t hn y hm hs hr u g
  have a3 := exists_scale_matrix_representation K hn (Φ := fun a j => j ≠ i a ∧ mutual_dependence_and_separation_1 (n a) (pre (e a) (n a)) (η a (i a)) (η a j)) fun Δ σ μ j hj => by
    have i₁ := mul_le_small_rpow K μ hi
    have y₁ := valuation_nat_eq_one_of_comap_eq K μ y
    have u₁ := valuation_nat_eq_one_of_comap_eq K μ u
    have η₁ := representation_reindex K μ hη
    have v₁ := coordinate_condition_of_presentation K η₁ hj
    have evr_100 := o153732 K (definable_hypersurface_equality K hj i₁)
    have blm_100 := definable_dependence_and_separation K (mul_le_small_rpow K μ hn) (mul_le_small_rpow K μ hs) (mul_le_small_rpow K μ hr) y₁ u₁ v₁
    have b := ana_103 K evr_100 blm_100
    exact b
  have a := definable_formula_or K a0 (definable_formula_or K a1 (definable_formula_or K a2 a3))
  exact a
theorem definable_finite_parameter_condition : DefinableFormula Γ fun a => complex_coefficient_condition (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) := by
  have a := exists_scale_matrix_representation K hn (Φ := fun a i => complex_sequence_estimate (n a) (m a) (C a) (e a) (ξ a) (η a) (f a) i) fun Δ σ μ i hi => by
    have e₁ := valuation_nat_eq_one_of_comap_eq K μ he
    have ξ₁ := valuation_nat_eq_one_of_comap_eq K μ hξ
    have η₁ := representation_reindex K μ hη
    have f₁ := representation_reindex K μ hf
    have b := definable_sequence_estimate K (mul_le_small_rpow K μ hn) (mul_le_small_rpow K μ hm) (mul_le_small_rpow K μ hC) (mul_le_small_rpow K μ hN) (mul_le_small_rpow K μ hs) (mul_le_small_rpow K μ hr) e₁ ξ₁ η₁ f₁ hi
    exact b
  exact a
end
def level_lattice_pair (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  complex_coefficient_condition n m C (auxiliary_quartic_bounds 0 t ℕ) (auxiliary_quartic_bounds 1 t (Fin N)) (Function.curry (auxiliary_quartic_bounds 2 t (ℕ × (Fin s ⊕ Fin r)))) (Function.curry (auxiliary_quartic_bounds 3 t (ℕ × Option (Fin r))))
def Sc (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  level_lattice_pair c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem decode_level_lattice_pair (m C N s r : ℕ) : Sc (m.pair (C.pair (N.pair (s.pair r)))) = level_lattice_pair m C N s r := by
  simp only [Sc, Nat.unpair_pair]
theorem definable_level_lattice_pair (K : NormalLevelSubgroup) (Γ : BoundedCoefficientFamily) {n m C N s r : Γ.α → ℕ} (hn : GeometricallyPrimeLinearPresentation Γ n) (hm : GeometricallyPrimeLinearPresentation Γ m) (hC : GeometricallyPrimeLinearPresentation Γ C) (hN : GeometricallyPrimeLinearPresentation Γ N) (hs : GeometricallyPrimeLinearPresentation Γ s) (hr : GeometricallyPrimeLinearPresentation Γ r) :
    DefinableFormula Γ fun a => level_lattice_pair (m a) (C a) (N a) (s a) (r a) (Γ.arr a) (n a) := by
  have v2 : InvolutionPreservingRepresentation Γ fun a => Function.curry (auxiliary_quartic_bounds 2 (Γ.arr a) (ℕ × (Fin (s a) ⊕ Fin (r a)))) := complex_coordinate_auxiliary_bound K Γ 2 fun a => ℕ × (Fin (s a) ⊕ Fin (r a))
  have v3 : InvolutionPreservingRepresentation Γ fun a => Function.curry (auxiliary_quartic_bounds 3 (Γ.arr a) (ℕ × Option (Fin (r a)))) := complex_coordinate_auxiliary_bound K Γ 3 fun a => ℕ × Option (Fin (r a))
  have a := definable_finite_parameter_condition K hn hm hC hN hs hr (complex_coordinate_auxiliary_bound K Γ 0 fun _ => ℕ) (complex_coordinate_auxiliary_bound K Γ 1 fun a => Fin (N a)) v2 v3
  exact a
theorem definable_encoded_lattice_condition (K : NormalLevelSubgroup) (Γ : BoundedCoefficientFamily) {c n : Γ.α → ℕ} (hc : GeometricallyPrimeLinearPresentation Γ c) (hn : GeometricallyPrimeLinearPresentation Γ n) : DefinableFormula Γ fun a => Sc (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have mem_subfield_of_algebraic_sequence : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := not_countable_image_ball mem_subfield_of_algebraic_sequence hc
  have c2 := not_countable_image_ball mem_subfield_of_algebraic_sequence c1
  have curve_point_vanishing_of_fiber_hypotheses := not_countable_image_ball mem_subfield_of_algebraic_sequence c2
  have a := definable_level_lattice_pair K Γ hn (not_countable_image_ball u1 hc) (not_countable_image_ball u1 c1) (not_countable_image_ball u1 c2) (not_countable_image_ball u1 curve_point_vanishing_of_fiber_hypotheses) (not_countable_image_ball mem_subfield_of_algebraic_sequence curve_point_vanishing_of_fiber_hypotheses)
  exact a
theorem chart_descent_of_primitive_recursion (log : estimate_le_of_index_le.ConvexCoordinateChart.polynomial_relation_condition_18) (exists_map_of_projective_relations : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) (chart_primitive_recursive : estimate_le_of_index_le.ConvexCoordinateChart.computable_uniform_bound_condition) : UniformPoints_1.uniform_witness_bound_of_existence := by
  intro sum_mul_map_sub_sum
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : GeometricallyPrimeLinearPresentation (((top L).reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := definable_encoded_lattice_condition exists_map_of_projective_relations _ k (exists_map_of_projective_relations.mor ((top L).reindex_sigma_of_admissible fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (exists_map_of_projective_relations.bdd ((top L).reindex_sigma_of_admissible fun _ => ℕ) (fun _ => Unit) (exists_map_of_projective_relations.prime_power_move_estimate _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (exists_map_of_projective_relations.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Sc z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, level_lattice_pair m C N s r t n := fun m C N s r t => sum_mul_map_sub_sum m C N s r _ _ _ _
  obtain ⟨G, c, h⟩ := chart_primitive_recursive L (fun a M => ∃ b ≤ M, Sc a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r e ξ η v l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, wei_121, tez_100, twm_100, analytic_tensor_entry⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend period_endomorphism_algebra.cd e 0 ∧ W 1 = Function.extend period_endomorphism_algebra.cd ξ 0 ∧ W 2 = Function.extend period_endomorphism_algebra.cd (Function.uncurry η) 0 ∧
      W 3 = Function.extend period_endomorphism_algebra.cd (Function.uncurry v) 0 :=
    ⟨fun j => [Function.extend period_endomorphism_algebra.cd e 0, Function.extend period_endomorphism_algebra.cd ξ 0, Function.extend period_endomorphism_algebra.cd (Function.uncurry η) 0, Function.extend period_endomorphism_algebra.cd (Function.uncurry v) 0].getD j 0,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : Sc (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [decode_level_lattice_pair, level_lattice_pair, auxiliary_bound_unpair W 0 e wei_121, auxiliary_bound_unpair W 1 ξ tez_100, auxiliary_bound_unpair W 2 _ twm_100, auxiliary_bound_unpair W 3 _ analytic_tensor_entry, Function.curry_uncurry, Function.curry_uncurry] at q'
  exact ⟨b, lb, q'⟩
end UniformPoints_1.ParametricPolynomialCharts
