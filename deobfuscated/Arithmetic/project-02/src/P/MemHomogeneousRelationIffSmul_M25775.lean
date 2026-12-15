import P.CommuteOrBoundedCommonMultiple_M03498
import P.ContainsSpecialLinear_M70313

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace polynomial_descent_of_closed

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem mem_homogeneous_relation_iff_smul {V : ValuationSubring K} {G : Set W} {c : K} (hc : c ≠ 0) {s : V.ValueGroup}
    (hs : V.valuation c = s) (y : W) : y ∈ pow_mul_mem_of_span_mul_le V s G ↔ c⁻¹ • y ∈ pow_mul_mem_of_span_mul_le V 1 G := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  constructor
  · intro h
    exact smul_mem_series_bound c⁻¹ (by rw [map_inv₀, hs, ← hs, inv_mul_cancel₀ h0]) h
  · intro h
    have := smul_mem_series_bound (γ' := s) c (by rw [mul_one, hs]) h
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at this

theorem rational_grid_scaling_identity {V : ValuationSubring K} {c : K} (hc : c ≠ 0) {s m : V.ValueGroup}
    (hs : V.valuation c = s) (a : K) : V.valuation (c⁻¹ * a) ≤ m ↔ V.valuation a ≤ m * s := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  rw [map_mul, map_inv₀, hs]
  subst hs
  constructor
  · intro h
    calc V.valuation a = V.valuation c * ((V.valuation c)⁻¹ * V.valuation a) := by
          rw [mul_inv_cancel_left₀ h0]
      _ ≤ V.valuation c * m := mul_le_mul_right h _
      _ = m * V.valuation c := mul_comm _ _
  · intro h
    calc (V.valuation c)⁻¹ * V.valuation a ≤ (V.valuation c)⁻¹ * (m * V.valuation c) :=
          mul_le_mul_right h _
      _ = m := by rw [mul_comm m, inv_mul_cancel_left₀ h0]

end polynomial_descent_of_closed

theorem polynomial_descent_of_closed : intermediate_polynomial_extension := by
  intro hSub L Ω K _ _ _ _ _ t x ht hx W W' _ _ _ _ _ G A' π
  have := hx.closed
  obtain ⟨G₀, S, h_loc_19802, hG₀⟩ := hSub L Ω K t x ht hx W G A'
  have hA' : ∀ V γ y, y ∈ pow_mul_mem_of_span_mul_le V γ (G₀ : Set W) → y ∈ A' := fun V γ y h => ((hG₀ V γ y).mp h).1
  refine ⟨G₀.image π, is_algebraic_of_mem_adjoin_1 K S, fun hG => ?_, fun A w hw M hk hA => ?_⟩
  · rw [Finset.coe_image, Submodule.span_image]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro g hg
      exact hA' ⊤ 1 g (mem_unit_valuation_span hg)
    · intro y hy
      have h_loc_24887 : y ∈ Submodule.span K (G : Set W) := hG ▸ Submodule.mem_top
      obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).mp h_loc_24887
      have h1 : y ∈ pow_mul_mem_of_span_mul_le (⊤ : ValuationSubring K) 1 (G : Set W) :=
        valuation_base_change_of_order_one.mpr ⟨f, fun g _ => (⊤ : ValuationSubring K).valuation_le_one ⟨f g, trivial⟩,
          hf.2.symm⟩
      have h2 : y ∈ pow_mul_mem_of_span_mul_le (⊤ : ValuationSubring K) ((hom_100 (is_algebraic_of_mem_adjoin_1 K S) ⊤)⁻¹ * hom_100 (is_algebraic_of_mem_adjoin_1 K S) ⊤)
          (G : Set W) := by
        rwa [inv_mul_cancel₀ (vanishing_bound_ne_zero _ _)]
      exact mem_span_of_valuation_tests ((hG₀ ⊤ _ y).mpr ⟨hy, h2⟩)
  · unfold SiegelGeneratorStep
    have h_lt_62 : w ∉ A ↔ π w ∉ A.map π := by
      refine not_congr ⟨fun h => ⟨w, h, rfl⟩, fun ⟨z, hz, e⟩ => ?_⟩
      have hd : w - z ∈ A' ⊓ LinearMap.ker π :=
        ⟨sub_mem hw (hA hz), by simp [LinearMap.mem_ker, e]⟩
      simpa using add_mem (hk hd) hz
    have key : ∀ V (a : K) (c : K), c ≠ 0 → V.valuation c = hom_100 (is_algebraic_of_mem_adjoin_1 K S) V →
        ((∃ z ∈ A.map π, a • π w + z ∈ pow_mul_mem_of_span_mul_le V 1 ((G₀.image π : Finset W') : Set W')) ↔
          ∃ z ∈ A, (c⁻¹ * a) • w + z ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W)) := by
      intro V a c hc h_le_1258
      rw [Finset.coe_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        obtain ⟨y, hy, e⟩ := exists_preimage_of_relation_mem π h
        have hd : y - (a • w + z) ∈ A' ⊓ LinearMap.ker π :=
          ⟨sub_mem (hA' V 1 y hy) (add_mem (A'.smul_mem a hw) (hA hz)), by
            simp [LinearMap.mem_ker, e]⟩
        have hy' := ((hG₀ V 1 y).mp hy).2
        rw [one_mul, w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData.polynomial_descent_of_closed.mem_homogeneous_relation_iff_smul hc h_le_1258] at hy'
        refine ⟨c⁻¹ • (z + (y - (a • w + z))), A.smul_mem _ (add_mem hz (hk hd)), ?_⟩
        convert hy' using 1
        simp only [smul_add, smul_sub, mul_smul]
        abel
      · rintro ⟨z, hz, h⟩
        refine ⟨π (c • z), ⟨c • z, A.smul_mem c hz, rfl⟩, ?_⟩
        have hy : a • w + c • z ∈ pow_mul_mem_of_span_mul_le V 1 (G₀ : Set W) := by
          refine (hG₀ V 1 _).mpr ⟨add_mem (A'.smul_mem a hw) (hA (A.smul_mem c hz)), ?_⟩
          rw [one_mul, w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData.polynomial_descent_of_closed.mem_homogeneous_relation_iff_smul hc h_le_1258]
          convert h using 1
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
        have := variable_pow_eq_sum_iff_map π hy
        rw [map_add, map_smul] at this
        exact this
    constructor
    · rintro ⟨h_ne_zero_510, hst⟩
      refine ⟨h_lt_62.mp h_ne_zero_510, fun V hV a => ?_⟩
      obtain ⟨c, hc, h_le_1258⟩ := exists_valuation_realizer (is_algebraic_of_mem_adjoin_1 K S) V
      rw [key V a c hc h_le_1258, hst V hV, vanishing_bound_add, w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData.polynomial_descent_of_closed.rational_grid_scaling_identity hc h_le_1258]
    · rintro ⟨h_ne_zero_510, hst⟩
      refine ⟨h_lt_62.mpr h_ne_zero_510, fun V hV a => ?_⟩
      obtain ⟨c, hc, h_le_1258⟩ := exists_valuation_realizer (is_algebraic_of_mem_adjoin_1 K S) V
      have := hst V hV (c * a)
      rw [key V _ c hc h_le_1258, inv_mul_cancel_left₀ hc, vanishing_bound_add,
        ← w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData.polynomial_descent_of_closed.rational_grid_scaling_identity hc h_le_1258 (c * a), inv_mul_cancel_left₀ hc] at this
      exact this

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
