import P.Bounded_M84505
import P.IntegralBasisComparison_M83612
import P.EventuallyConstantAdjoinOfUltralimit_M86093

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module IntermediateField CategoryTheory AlgebraicGeometry WithZero
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor separates_subsets IntermediateFieldValuations_1

namespace NumberFieldIntermediateField_1

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [Mie_100 K L]

theorem derivation_bound_of_gauss_valuation (d : Derivation K L L) (P : PadicComplexValuation K L) (v : L) : P.1 (d v / v) ≤ P.1 (d P.u / P.u) := by
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨u1, -, u0⟩ := P.uniformizer_spec
  obtain ⟨w, n, hw, rfl⟩ : ∃ (w : L) (n : ℤ), P.1 w = 1 ∧ v = w * P.u ^ n := by
    refine ⟨v / P.u ^ P.valuation_pow_degree_le_of_total_degree_le v, P.valuation_pow_degree_le_of_total_degree_le v, ?_, (div_mul_cancel₀ _ (zpow_ne_zero _ u0)).symm⟩
    rw [map_div₀, map_zpow₀, u1, P.valuation_eq_exp_neg_valuation_exponent v0, ← exp_zsmul]
    simp
  have wei_121 : w ≠ 0 := left_ne_zero_of_mul v0
  have e : d (w * P.u ^ n) / (w * P.u ^ n) = algebraMap K L n * (d P.u / P.u) + d w / w := by
    rw [d.leibniz, d.leibniz_zpow, zpow_sub_one₀ u0]
    simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
    field_simp
  rw [e]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul]
    exact mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P _)
  · rw [map_div₀, hw, div_one, map_div₀, le_div_iff₀ ((P.1.pos_iff).2 u0)]
    exact (mul_le_of_le_one_right' (uniformizer_valuation_below_one P).le).trans (linear_map_bracket_condition d P hw.le)

theorem large_degree_power_bounds {d : Derivation K L L} (hd : d ≠ 0) (P : PadicComplexValuation K L) {κ a : L} (com_109 : κ / a ≠ 0)
    (m : a ∈ P.1.valuationSubring)
    (h₁ : ∀ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) ≤ P.1.valuationSubring.valuation κ)
    (h₂ : ∃ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) = P.1.valuationSubring.valuation κ) :
    (∀ v, P.1 v ≤ 1 → P.1 (d v) ≤ P.1 (κ / a)) ∧ (P.1 a < 1 → ∀ v, P.1 (d v / v) ≤ P.1 (κ / a)) ∧
      (¬ P.1 a < 1 → ∀ τ, P.valuation_pow_degree_le_of_total_degree_le τ = 1 → P.1 (d τ) = P.1 (κ / a)) := by
  have q := P.1.isEquiv_valuation_valuationSubring
  obtain ⟨f, hf, e⟩ := h₂
  have prime_bound_of_valuation_reduction : P.1 κ = P.1 (d P.u) :=
    le_antisymm (((q _ _).2 e.ge).trans (linear_map_bracket_condition d P hf)) ((q _ _).2 (h₁ _ (uniformizer_valuation_below_one P).le))
  have pa : 0 < P.1 a := (P.1.pos_iff).2 (div_ne_zero_iff.1 com_109).2
  have m' : P.1 a ≤ 1 := m
  rw [map_div₀, prime_bound_of_valuation_reduction]
  refine ⟨fun v wed_100 => ?_, fun c v => (derivation_bound_of_gauss_valuation d P v).trans ?_, fun c τ hτ => ?_⟩
  · rw [le_div_iff₀ pa]
    exact (mul_le_of_le_one_right' m').trans (linear_map_bracket_condition d P wed_100)
  · rw [map_div₀]
    refine div_le_div_of_nonneg_left zero_le pa ?_
    rw [P.uniformizer_spec.1, P.valuation_eq_exp_neg_valuation_exponent (div_ne_zero_iff.1 com_109).2, exp_le_exp, neg_le_neg_iff]
    exact (P.valuation_factor_pos_of_finite (div_ne_zero_iff.1 com_109).2).2 c
  · rw [m'.antisymm (not_lt.1 c), div_one, (valuation_derivative_uniformizer_1 hd P hτ).2]

end

theorem split {F E : Type} (K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K]
    [IsAlgClosed K] [Algebra F K] [Algebra.IsAlgebraic F K] {P : Pair F} {m : ℕ} (σ : P.MatrixSplittingConditions E m) :
    Nonempty (P.MatrixSplittingConditions K m) := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq fun a => (ψ.commutes a).symm
  have : Algebra.IsAlgebraic E K := .tower_top (K := F) E
  obtain ⟨C, p, -, e, hp, -, -, -, he, -⟩ := exists_basis_change_height_bound (E' := K) σ.C
  exact ⟨curve_cover_data σ e hp he⟩

end NumberFieldIntermediateField_1
open NumberFieldIntermediateField_1

theorem exists_specialization_of_algebraic_indep (h : EffectiveSpanHypotheses) : FiniteSpanBounds.SmoothHomogeneousPresentation := by
  intro Φ m F K _ _ _ _ _ _ P w hw
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hm, ⟨τ⟩⟩ : m = P.residue_degree_eq_finrank_of_surjective ∧ Nonempty (P.MatrixSplittingConditions K m) := by
    obtain ⟨E, _, _, _, σ, -⟩ := hw
    exact ⟨(swap_compatibility_equiv F P E).1 m σ, split K σ⟩
  obtain ⟨C, p, x, y, hp, hx, inj, hy⟩ := τ
  have : Mie_100 K C.field := ⟨(bound_index.dedekind_domain_data_1 K C).1⟩
  obtain ⟨t, i, hi, int_109, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.measure_data Φ m F K P w C p x hw hp hx
  obtain ⟨d, hd⟩ := ValuedRoots.period_derivation C
  have off : x.exists_balanced_affine_rescaling ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  have on : ∀ j, (y j).exists_balanced_affine_rescaling ∈ p ⁻¹' P.Δ := fun j => hy.ge ⟨j, rfl⟩
  obtain ⟨S, hq, hS⟩ := h.valued_field_condition_19 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (int_109 ▸ e))
  obtain ⟨π, πi, hπ⟩ := coprime_curve_degree_criterion C
  obtain ⟨ι, h1, h2, h3⟩ := core_data_of_valuation_growth.integral_subfield_condition F K P.C C p hp
  obtain ⟨r₁, r₂⟩ := h.field_valuation_compatibility_1 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (hπ x) ha hb
  have q := fun Q : PadicComplexValuation K C.field => Q.1.isEquiv_valuation_valuationSubring
  refine ⟨C.field, inferInstance, inferInstance, inferInstance, ι, π x, fun j => π (y j), d, S, E, inferInstance,
    inferInstance, σ, a, b, ⟨h1, h2, ?_, hm, ⟨?_, πi.comp inj⟩, fun f => ?_, fun f hf j => ?_⟩,
    hq ▸ (field_relation_of_valuation bound_index _ K ⟨C, t, i, hi⟩).1.2.1, ⟨fun Q v wed_100 => ?_, fun j v => ?_⟩, fun τ hτ => ?_,
    r₁, r₂, rfl⟩
  · rw [integral_basis_comparison h.closure (differential_membership_iff K C).2.2.1, ((bound_index.sharp_mordell_conjecture_holds_3 F K P.C).2 C p hp).1]
  · rintro ⟨j, e⟩
    exact off (πi e ▸ on j)
  · rw [← hx, ← (h3 _ f).1, ← hπ]
    exact Iff.rfl
  · exact (q _).lt_one_iff_lt_one.2 (((core_data_of_valuation_growth.frobenius_lift_approximation K C _ _ (hπ (y j))).1 _).1 ((h3 _ f).2.2 (hf _ (on j))))
  · obtain ⟨-, e, he⟩ := bound_index.dedekind_domain_data_1 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨Q.1.valuationSubring, valuation_algebra_map_le_one_3 Q⟩
    obtain ⟨κ, α, m₁, s, h₁, h₂, -⟩ := hS z Q.1.valuationSubring (by rw [← (he z).1, hz])
    exact (h.span_valuation_bound K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((large_degree_power_bounds hd Q s.1 m₁ h₁ h₂).1 v wed_100))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ (y j))
    exact (h.span_valuation_bound K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((large_degree_power_bounds hd _ s.1 m₁ h₁ h₂).2.1
      ((q _).lt_one_iff_lt_one.2 (h₄.2 (int_109.ge (on j)))) v))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ x)
    have e := (large_degree_power_bounds hd _ s.1 m₁ h₁ h₂).2.2 (fun c => off (int_109.le (h₄.1 ((q _).lt_one_iff_lt_one.1 c)))) τ hτ
    refine ⟨(valuation_derivative_uniformizer_1 hd _ hτ).1, ?_⟩
    rw [le_antisymm ((q _ _ _).1 e.le) ((q _ _ _).1 e.ge)]
    exact s.2

end w_arith.UniformTestBounds.FiniteSpanBounds
