module
public import P.ArithmeticChartSizeBound_M88496
import P.ApproximationBoundAevalAeval_M00066
import P.ApproximationBoundDerivSelfDiv_M23640

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : Num_100 G) (hs : s.UniformBasisBound b) (h : C.ArithmeticChartSizeBound J b)
include hG hs h

omit hs h in
private theorem le_jump_iterate_of_le_iterate {x n k : ℕ} (hn : n ≤ 10 ^ 9) (hk : 1 ≤ k) (hx : x ≤ G^[n] b) :
    x ≤ jump_1^[k] G b :=
  hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate hn hx) hk

omit hs in
private theorem valuation_level_change_index {c : s.σ.Γ} {w : X.K} {i : ℕ} (hw : C.valuation_level J c (G^[i] b) w) (c' : s.σ.Γ) :
    C.valuation_level J c' (G^[i + 11] b) w :=
  algebraic_approximation_bound.trans hG hw ((h.x_coord c' c).mono (hG.hei_100 i le_rfl)) ((h.affine_y c' c).mono (hG.hei_100 i le_rfl))

omit hs in
private theorem valuation_level_regular_away (c c' : s.σ.Γ) : C.valuation_level J c (G^[14] b) (C.regular_away_from_pole_criterion c') :=
  algebraic_approximation_bound.approximation_bound_aeval_aeval hG (i := 4) ((h.x_coord c c').mono (hG.hei_100 4 le_rfl))
    ((h.affine_y c c').mono (hG.hei_100 4 le_rfl)) ((field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (i := 0) (h.exists_local_hypersurface_presentation c'))

omit hs in
theorem ArithmeticChartSizeBound.regular_away_from_pole_criterion (c c' : s.σ.Γ) : C.valuation_level J c (jump_1 G b) (C.regular_away_from_pole_criterion c') :=
  (valuation_level_regular_away hG h c c').mono (le_jump_iterate_of_le_iterate hG (k := 1) (by norm_num) le_rfl le_rfl)

omit hs in
private theorem valuation_level_normalized_coordinate (c : s.σ.Γ) (η : s.polynomial_family_index_1) : C.valuation_level J c (G^[7] b) (C.normalized_coordinate_value η) := by
  rcases η with c' | v
  · exact (h.x_coord c c').mono (hG.hei_100 7 le_rfl)
  · have hπ : C.valuation_level J c (G^[5] b) (aeval (C.x_coord s.σ.subfield_degree_condition_holds_1) C.π) :=
      algebraic_approximation_bound.aeval hG (i := 0) (h.x_coord c _) h.poly
    have ha : (field_weight_filtration X.F J).size (C.a v.1.2.1) ≤ G^[5] b := hG.hei_100 5 (h.value _)
    have hd : (field_weight_filtration X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[6] b :=
      hG.up ((field_weight_filtration X.F J).functional_sub_le_of_replacement hG (i := 0) (h.value _) (h.value _)) (by omega)
    exact algebraic_approximation_bound.hol_100 hG (algebraic_approximation_bound.fg_adjoin_and_is_transcendence_basis hG hπ (algebraic_approximation_bound.const ha)) (algebraic_approximation_bound.const hd)

private theorem valuation_level_frame_pole (c : s.σ.Γ) (η : s.polynomial_family_index_1) : C.valuation_level J c (G^[15] b) (C.frame_pole_value η) := by
  rcases η with c' | v
  · exact algebraic_approximation_bound.pow hG (valuation_level_regular_away hG h c c') (hG.up (hs.model.genus_expression_le_iterate_add_three hG (i := 0)) (by omega))
  · have hr : ∀ q, (field_weight_filtration X.F J).size (FramePoleData.cross_ratio C.a q) ≤ G^[2] b := fun q => by
      unfold FramePoleData.cross_ratio
      exact (size_div_le _ _).trans (hG.lev_100 ((field_weight_filtration X.F J).functional_sub_le_of_replacement hG (i := 0) (h.value _) (h.value _))
        ((field_weight_filtration X.F J).functional_sub_le_of_replacement hG (i := 0) (h.value _) (h.value _)))
    have hp := (field_weight_filtration X.F J).size_indexed_polynomial_le hG (hG.up (hG.card_fin_le_iterate (i := 0) hs.branch.values) (by omega)) hr v
    exact (algebraic_approximation_bound.aeval hG (i := 7) (valuation_level_normalized_coordinate hG h c (.inr v)) hp).mono (hG.up le_rfl (by omega))

private theorem valuation_level_trivialization (c : s.σ.Γ) (η : s.polynomial_family_index_1) {k : ℕ} (hk : k ≤ G^[5] b) {t : X.K}
    (ht : X.SmallSectionCondition J e (la s.σ.subfield_degree_condition_holds_1) k (G^[5] b) t) : C.valuation_level J c (G^[55] b) ((C.valuation_comparison_of_linear_forms η).triv k t) := by
  have hE : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (C.G s.σ.subfield_degree_condition_holds_1) ≤ G^[15] b := hG.hei_100 15 (h.exists_local_hypersurface_presentation _)
  have hr := (C.smooth_coordinates_of_affine_open s.σ.subfield_degree_condition_holds_1).coordinate_data_of_field_condition.approximation_bound_normalized_deriv hG hE (rat_func_derivation X.F X.x)
    ((valuation_level_normalized_coordinate hG h s.σ.subfield_degree_condition_holds_1 η).mono (hG.up le_rfl (by omega)))
  have hk' : k ≤ G^[41] b := hG.up hk (by omega)
  have hM : C.valuation_level J s.σ.subfield_degree_condition_holds_1 (G^[41] b) (C.frame_pole_value η) :=
    (valuation_level_frame_pole hG hs h s.σ.subfield_degree_condition_holds_1 η).mono (hG.up le_rfl (by omega))
  have hw := algebraic_approximation_bound.mul hG (i := 43)
    (algebraic_approximation_bound.mul hG (i := 42) (ht.small.mono (hG.up le_rfl (by omega))) (algebraic_approximation_bound.pow hG hM hk'))
    ((algebraic_approximation_bound.pow hG (algebraic_approximation_bound.exi_104 hr) hk').mono (hG.up le_rfl (by omega)))
  have heq : (C.valuation_comparison_of_linear_forms η).triv k t = t / rat_func_derivation X.F X.x (C.x_coord s.σ.subfield_degree_condition_holds_1) ^ k * C.frame_pole_value η ^ k *
      (rat_func_derivation X.F X.x (C.normalized_coordinate_value η) / rat_func_derivation X.F X.x (C.x_coord s.σ.subfield_degree_condition_holds_1))⁻¹ ^ k := by
    obtain ⟨h1, h2⟩ := C.normalized_derivation_mul_eq_one η
    have h0 := (C.smooth_coordinates_of_affine_open s.σ.subfield_degree_condition_holds_1).local_factor_congruence.2.2
    have hq := right_ne_zero_of_mul_eq_one h2
    have hT := eq_inv_of_mul_eq_one_left h2
    simp only [Frame.triv_eq_mul_pow, LocalPolynomialData.valuation_comparison_of_linear_forms]
    rw [hT]
    field_simp
    ring
  rw [heq]
  exact valuation_level_change_index hG h (i := 44) hw c

theorem ArithmeticChartSizeBound.triv (c : s.σ.Γ) (η : s.polynomial_family_index_1) {k : ℕ} (hk : k ≤ b) {t : X.K}
    (ht : X.SmallSectionCondition J e (la s.σ.subfield_degree_condition_holds_1) k b t) : C.valuation_level J c (jump_1^[3] G b) ((C.valuation_comparison_of_linear_forms η).triv k t) :=
  (valuation_level_trivialization hG hs h c η (hG.hei_100 5 hk) (ht.mono (hG.hei_100 5 le_rfl))).mono
    (le_jump_iterate_of_le_iterate hG (k := 3) (by norm_num) (by norm_num) le_rfl)

theorem ArithmeticChartSizeBound.transformed_coordinate_bound (c : s.σ.Γ) (η : s.polynomial_family_index_1) {f : chart_finite_index s.σ.g → X.K}
    (hf : ∀ a, X.SmallSectionCondition J e (la s.σ.subfield_degree_condition_holds_1) a.1.1 b (f a)) (a : dimension_indexed_polynomial_indices s.σ.g) :
    C.valuation_level J c (jump_1^[4] G b) (C.transformed_coordinate_bound f η a) := by
  refine algebraic_approximation_bound.mono ?_ (le_jump_iterate_of_le_iterate hG (n := 55) (k := 4) (by norm_num) (by norm_num) le_rfl)
  rcases a with a | _ | _
  · exact valuation_level_trivialization hG hs h c η (exponent_le_sum_exponent_of_injective hG (i := 0) hs.model.prime_matrix_condition_of_siegel_geometry a.1) ((hf a).mono (hG.hei_100 5 le_rfl))
  · exact (h.affine_y c _).mono (hG.hei_100 55 le_rfl)
  · exact (valuation_level_frame_pole hG hs h c η).mono (hG.up le_rfl (by omega))

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
