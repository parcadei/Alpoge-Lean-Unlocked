import P.Bounded_M84505

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module IntermediateField Polynomial WithZero SmoothCurve_1 separates_subsets PolynomialLinearAlgebra_1
open scoped Classical LaurentSeries

namespace PolynomialExtension_1

theorem mem_regular_algebra_iff {k M : Type} [Field k] [Field M] [Algebra k M] (j : M →ₐ[k] k⸨X⸩) (a : k⸨X⸩) :
    a ∈ regular_away_from_pole_algebra j ↔ ∃ f, Field.regular_at_laurent_place j f ∧ j f = a := by
  refine ⟨fun h => ?_, fun ⟨f, h, e⟩ => Algebra.subset_adjoin ⟨f, h, e⟩⟩
  replace h : a ∈ Algebra.adjoin k (j '' {f | Field.regular_at_laurent_place j f}) := h
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c => exact ⟨_, fun _ h _ => h c, j.commutes c⟩
  | add _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f + g, fun W a b => add_mem (h W a b) (h' W a b), map_add _ _ _⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f * g, fun W a b => mul_mem (h W a b) (h' W a b), map_mul _ _ _⟩

def exists_equivariant_coordinate_algebra (k : Type) [Field k] : k⸨X⸩ →*₀ k where
  toFun := HahnSeries.leadingCoeff
  map_zero' := HahnSeries.leadingCoeff_zero
  map_one' := HahnSeries.leadingCoeff_one
  map_mul' x y := HahnSeries.leadingCoeff_mul x y

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : PadicComplexValuation K L} {J : L →ₐ[K] K⸨X⸩}

theorem dirichlet_series_factorization (h : ∀ f, x.1 f ≤ 1 ↔ 0 ≤ (J f).order) {τ : L} (hτ : (J τ).order = 1) (z : L) :
    (J z).order = x.valuation_pow_degree_le_of_total_degree_le z := by
  have t0 : τ ≠ 0 := fun e => by simp [e] at hτ
  have ne : ∀ {z : L}, z ≠ 0 → J z ≠ 0 := fun e => (map_ne_zero J).2 e
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ n : ℤ, (J (τ ^ n)).order = n := fun n => by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [HahnSeries.order_pow, hτ]
    · rw [zpow_neg, map_inv₀, dedekind_valuation_bound_1.order_map_inv_1 (ne (zpow_ne_zero _ t0))]
      simp [HahnSeries.order_pow, hτ]
  have one : ∀ z ≠ 0, (J z).order = 0 → x.valuation_pow_degree_le_of_total_degree_le z = 0 := fun z z0 e => by
    have a := (x.valuation_exponent_nonneg z).2 ((h z).2 e.ge)
    have b := (x.valuation_exponent_nonneg z⁻¹).2 ((h _).2 (by rw [map_inv₀, dedekind_valuation_bound_1.order_map_inv_1 (ne z0), e, neg_zero]))
    rw [← zpow_neg_one, x.valuation_exponent_zpow_1] at b
    omega
  have key : ∀ z ≠ 0, x.valuation_pow_degree_le_of_total_degree_le z = (J z).order * x.valuation_pow_degree_le_of_total_degree_le τ := fun z z0 => by
    have p := zpow_ne_zero (-(J z).order) t0
    have := one _ (mul_ne_zero z0 p) (by rw [map_mul, HahnSeries.order_mul (ne z0) (ne p), exists_uniform_valuation_bound_of_is_algebraic, add_neg_cancel])
    rw [x.valuation_exponent_mul z0 p, x.valuation_exponent_zpow_1] at this
    linarith
  have e := key _ x.uniformizer_spec.2.2
  rw [x.uniformizer_spec.2.1] at e
  have e' := Int.eq_one_of_mul_eq_one_left ((x.valuation_exponent_nonneg τ).2 ((h τ).2 (by omega))) e.symm
  rcases eq_or_ne z 0 with rfl | z0
  · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  · rw [key z z0, e', mul_one]

theorem eval_eq_quadratic_remainder (h : ∀ z, (J z).order = x.valuation_pow_degree_le_of_total_degree_le z) {z : L} (hz : x.valuation_pow_degree_le_of_total_degree_le z = 0) : x.ev z = exists_equivariant_coordinate_algebra K (J z) := by
  refine x.eval_eq_quadratic_remainder ?_
  set w := z - algebraMap K L (exists_equivariant_coordinate_algebra K (J z)) with hw
  rcases eq_or_ne w 0 with e | wei_121
  · simp [e]
  rw [← x.valuation_factor_pos_of_finite wei_121, ← h]
  by_contra! c
  refine dedekind_valuation_bound_1.order_coeff_ne_zero ((map_ne_zero J).2 wei_121) ?_
  generalize (J w).order = n at c
  rw [hw, map_sub, J.commutes, dedekind_valuation_bound_1.laurent_algebra_map_eq_constant_1 K K, HahnSeries.coeff_sub, HahnSeries.C_apply]
  rcases c.eq_or_lt with rfl | c
  · rw [HahnSeries.coeff_single_same, sub_eq_zero]
    change _ = (J z).leadingCoeff
    rw [HahnSeries.leadingCoeff_eq, h, hz]
  · rw [HahnSeries.coeff_single_of_ne c.ne, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rwa [h, hz])

theorem exists_section_with_prescribed_valuation : ∃ τ, x.valuation_pow_degree_le_of_total_degree_le τ = 1 ∧ exists_equivariant_coordinate_algebra K (J τ) = 1 := by
  have c : exists_equivariant_coordinate_algebra K (J x.u) ≠ 0 := (_root_.map_ne_zero _).2 ((map_ne_zero J).2 x.uniformizer_spec.2.2)
  refine ⟨algebraMap K L (exists_equivariant_coordinate_algebra K (J x.u))⁻¹ * x.u, ?_, ?_⟩
  · rw [x.valuation_exponent_mul (by simpa using x.uniformizer_spec.2.2) x.uniformizer_spec.2.2, x.order_constant_eq_zero, x.uniformizer_spec.2.1, zero_add]
  · rw [map_mul, map_mul, J.commutes, dedekind_valuation_bound_1.laurent_algebra_map_eq_constant_1 K K]
    change HahnSeries.leadingCoeff _ * _ = _
    rw [HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]
    exact inv_mul_cancel₀ c

theorem uniform_criterion_iff_congruent [IsAlgClosed K] [Mie_100 K L] (h : ∀ z, (J z).order = x.valuation_pow_degree_le_of_total_degree_le z) (z : L) :
    Field.regular_at_laurent_place J z ↔ ∀ P ≠ x, P.1 z ≤ 1 := by
  refine ⟨fun H P hP => ?_, fun H W hW ⟨y, hy, hy'⟩ => ?_⟩
  · obtain ⟨w, a, b⟩ := exists_separating_element_2 hP.symm
    refine H P.1.valuationSubring (valuation_algebra_map_le_one_3 P) ⟨w, b.le, ?_⟩
    rw [h, ← not_le, x.valuation_exponent_nonneg, not_le]
    exact a
  · rcases eq_or_ne W ⊤ with rfl | t
    · trivial
    obtain ⟨P, hP⟩ := exists_coefficient_list W t hW
    refine (hP z).2 (H P ?_)
    rintro rfl
    rw [h, ← not_le, P.valuation_exponent_nonneg] at hy'
    exact hy' ((hP y).1 hy)

theorem dedekind_valuation_transfer [IsAlgClosed K] [Mie_100 K L] {F : Type} [Field F] [Algebra F K] (A : Subalgebra F F⸨X⸩)
    [Algebra.FiniteType F A] (ψ : A →+* L) (h : ∀ z, (J z).order = x.valuation_pow_degree_le_of_total_degree_le z)
    (hψ : ∀ a, J (ψ a) = dedekind_valuation_bound_1.map_laurent_coefficients F K a) (hA : regular_away_from_pole_algebra J = exists_countable_compatible_extension A K) :
    ∃ τ, DifferentialAffineModel A ψ x τ := by
  obtain ⟨τ, h1, h2⟩ := exists_section_with_prescribed_valuation (x := x) (J := J)
  have t0 : τ ≠ 0 := fun e => by simp [e] at h2
  have hA' : regular_away_from_pole_algebra J = (Algebra.adjoin K (Set.range ψ)).map J := by
    rw [hA, AlgHom.map_adjoin]
    change Algebra.adjoin K ((fun y : F⸨X⸩ => y.map (algebraMap F K)) '' A) = _
    congr 1
    ext s
    exact ⟨fun ⟨a, b, e⟩ => ⟨_, ⟨⟨a, b⟩, rfl⟩, (hψ _).trans e⟩, fun ⟨_, ⟨a, rfl⟩, e⟩ => ⟨a, a.2, (hψ a).symm.trans e⟩⟩
  have hm : ∀ z, z ∈ Algebra.adjoin K (Set.range ψ) ↔ ∀ P ≠ x, P.1 z ≤ 1 := fun z => by
    rw [← uniform_criterion_iff_congruent h]
    refine ⟨fun H => ?_, fun H => ?_⟩
    · obtain ⟨f, a, e⟩ := (mem_regular_algebra_iff J (J z)).1 (hA' ▸ ⟨z, H, rfl⟩)
      exact J.injective e ▸ a
    · obtain ⟨f, a, e⟩ : J z ∈ (Algebra.adjoin K (Set.range ψ)).map J := hA' ▸ (mem_regular_algebra_iff J (J z)).2 ⟨z, H, rfl⟩
      exact J.injective e ▸ a
  have o : ∀ a, x.valuation_pow_degree_le_of_total_degree_le (ψ a) = a.1.order := fun a => by rw [← h, hψ, dedekind_valuation_bound_1.order_map_extension]
  refine ⟨τ, fun c => J.injective ?_, ‹_›, h1, fun a => ⟨o a, ?_⟩,
    fun a => (hm _).1 (Algebra.subset_adjoin ⟨a, rfl⟩), fun k z hz => ?_⟩
  · change J _ = J _
    rw [hψ, J.commutes, Subalgebra.coe_algebraMap, AlgHom.commutes, dedekind_valuation_bound_1.laurent_algebra_map_eq_constant_1 K K,
      dedekind_valuation_bound_1.laurent_algebra_map_eq_constant_1 F K]
    rfl
  · rw [eval_eq_quadratic_remainder h, map_div₀, map_div₀, map_zpow₀, map_zpow₀, h2, one_zpow, div_one, hψ]
    · change (dedekind_valuation_bound_1.map_laurent_coefficients F K a).leadingCoeff = _
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, dedekind_valuation_bound_1.order_map_extension]
      rfl
    · rcases eq_or_ne (ψ a) 0 with e | e
      · simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
      · rw [div_eq_mul_inv, ← zpow_neg, x.valuation_exponent_mul e (zpow_ne_zero _ t0), x.valuation_exponent_zpow_1, o, h1]
        ring
  · have : z ∈ (Algebra.adjoin K (Set.range ψ)).toSubmodule := (hm z).2 fun P hP => by
      simpa [hP] using mem_divisor_space_iff.1 hz P
    rw [Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono ?_ this
    exact (Submonoid.closure_le (S := ψ.range.toSubmonoid)).2 subset_rfl

end PolynomialExtension_1
open PolynomialExtension_1

theorem finite_span_of_prime_residue (_h : PrimeResidueSpanHypotheses) : FiniteSpanBounds.number_field_absolute_value_condition_8 := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y j I G hj hI
  let _ : Algebra P.C.field L := ι.toAlgebra
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field L := .of_algebraMap_eq fun c => (G.const c).symm
  obtain ⟨J, h1, h2, h3⟩ := dedekind_valuation_bound_1 valuation_growth_of_auxiliary_bounds (base_change_auxiliary_hypothesis valuation_growth_of_auxiliary_bounds) F P.C.field K L
    (bound_index.words' F P.C).1 ‹_› G.top j hj.1
  obtain ⟨hA, I', hI', -, -, hd⟩ := bound_index.field_property F P j hj
  choose g hg using fun a : regular_away_from_pole_algebra j => ((mem_regular_algebra_iff j a).1 a.2).imp fun _ h => h.2
  have inj : Function.Injective j := j.injective
  let φ : regular_away_from_pole_algebra j →+* P.C.field :=
    { toFun := g
      map_one' := inj (by simp [hg])
      map_mul' := fun a b => inj (by simp [hg])
      map_zero' := inj (by simp [hg])
      map_add' := fun a b => inj (by simp [hg]) }
  obtain ⟨t, ht⟩ := hj.1
  have ho := dirichlet_series_factorization (x := x) (h3 x.1.valuationSubring fun f => (G.point f).trans (hj.2 f).symm) (τ := ι t)
    ((congrArg _ (h1 t)).trans ((dedekind_valuation_bound_1.order_map_extension F K _).trans ht))
  have := hA.1
  obtain ⟨τ, hτ⟩ := dedekind_valuation_transfer (regular_away_from_pole_algebra j) (ι.comp φ) ho
    (fun a => (h1 (g a)).trans (congrArg (dedekind_valuation_bound_1.map_laurent_coefficients F K) (hg a))) h2
  obtain rfl : I = I' := Ideal.ext fun a => (hI _ a (hg a)).trans (hI' _ a (hg a)).symm
  exact ⟨_, τ, hτ, G.degree.trans hd.symm, fun a ha => G.divisor _ ((hI _ a (hg a)).1 ha)⟩

end w_arith.UniformTestBounds.FiniteSpanBounds
