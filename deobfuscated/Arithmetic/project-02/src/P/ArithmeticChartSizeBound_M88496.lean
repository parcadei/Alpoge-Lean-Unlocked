module
public import P.UniformBasisBound_M84485
public import P.UniformBasisBound_M24525
public import P.LeJumpOfLeIterate_M54223
public import P.PolynomialRelationOfIndependentSubfami_M33752
public import P.ScaledBallMeanLeIntegral_M76085
public import P.LabelledQuotientBound_M81804

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) (J : ℝ)

abbrev valuation_level (c : s.σ.Γ) (n : ℕ) (w : X.K) : Prop := algebraic_approximation_bound X.F J (C.x_coord c) (C.affine_y c) n w

structure ArithmeticChartSizeBound (n : ℕ) : Prop where
  exists_local_hypersurface_presentation : ∀ c, (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (C.G c) ≤ n
  poly : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size C.π ≤ n
  value : ∀ a, (field_weight_filtration X.F J).size (C.a a) ≤ n
  x_coord : ∀ c c', C.valuation_level J c n (C.x_coord c')
  affine_y : ∀ c c', C.valuation_level J c n (C.affine_y c')
  ratio : ∀ c c' j, C.valuation_level J c n (C.local_pair_coordinate c c' j)

variable {C J}

theorem ArithmeticChartSizeBound.mono {m n : ℕ} (h : C.ArithmeticChartSizeBound J m) (hm : m ≤ n) : C.ArithmeticChartSizeBound J n :=
  ⟨fun c => (h.exists_local_hypersurface_presentation c).trans hm, h.poly.trans hm, fun a => (h.value a).trans hm,
    fun c c' => (h.x_coord c c').mono hm, fun c c' => (h.affine_y c c').mono hm, fun c c' j => (h.ratio c c' j).mono hm⟩

end LocalPolynomialData

theorem WeightedTranslationFamily.UniformBasisBound.chart_size_of_uniform_basis_bound {G : ℕ → ℕ} (hG : Num_100 G) {s : WeightedBasisData} {d b : ℕ} {Ω : Type}
    (hs : s.UniformBasisBound b) (hd : d ≤ b) {V : WeightedTranslationFamily s d Ω} (hV : V.UniformBasisBound b) (o : Ω) :
    (V.C o).ArithmeticChartSizeBound (V.J o) (jump_1^[5] G b) := by
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hgb : s.σ.g ≤ G^[5] b := hG.hei_100 5 hs.model.prime_matrix_condition_of_siegel_geometry
  have hdb : d ≤ G^[5] b := hG.hei_100 5 hd
  have hcb : genus_dimension s.σ.g ≤ G^[5] b := genus_dimension_le_iterate_add_five hG (i := 0) (hG.hei_100 0 hs.model.prime_matrix_condition_of_siegel_geometry)
  have he := V.bounded_section_generators o
  have blo_104 : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ jump_1^[5] G b := fun n hn hx =>
    hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate hn hx) (by norm_num)
  have hb : ∀ {x : ℕ}, x ≤ b → x ≤ jump_1^[5] G b := fun hx => hG.le_iterate_jump 5 hx
  have hE := fun c => (V.C o).smooth_coordinates_of_affine_open c
  refine ⟨fun c => blo_104 (5 + 30) (by norm_num) (ApproximateRootTranslations.labelled_polynomial_condition.power_window_endpoint_bound hG hg hgb hdb hcb he (hE c)),
    hb (hV.poly o), fun a => hb (hV.value o a), fun c c' => ?_, fun c c' => ?_, fun c c' j => ?_⟩
  · exact (ApproximateRootTranslations.labelled_polynomial_condition.monomial_triple_invariant_bound hG hg hgb hdb hcb he (hE c) hcb (V.eq_zero_of_grid_vanishing c')).mono
      (blo_104 (5 + 74) (by norm_num) le_rfl)
  · exact (ApproximateRootTranslations.labelled_polynomial_condition.ternary_monomial_approximation hG hg hgb hdb hcb he (hE c) hcb (V.eq_zero_of_grid_vanishing c')).mono
      (blo_104 (5 + 74) (by norm_num) le_rfl)
  · exact (ApproximateRootTranslations.labelled_polynomial_condition.labelled_quotient_bound hG hg hgb hdb hcb he (hE c) hcb (V.eq_zero_of_grid_vanishing c' j)
      (V.eq_zero_of_grid_vanishing c 0)).mono (blo_104 (5 + 74) (by norm_num) le_rfl)

end w_arith.scalar_extension_condition_1
