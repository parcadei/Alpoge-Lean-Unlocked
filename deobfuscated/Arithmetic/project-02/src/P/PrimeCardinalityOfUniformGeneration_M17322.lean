import P.TrdegOfIndependentCoordinatePolynomial_M72116

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IntegralValuedExtension
open scoped Classical

theorem prime_cardinality_of_uniform_generation (h : UniformGenerationHypotheses) : prime_cardinality_condition := by
  intro K L _ _ _ _ _ _ W hW m Q d hQ hg hd
  obtain ⟨C, hC⟩ := exists_frame_of_nonzero_derivation hd
  obtain ⟨_, ν, hν⟩ := exists_common_denominator_finset h hW hQ hg
  obtain ⟨_, ν, hν, ht⟩ := exists_meromorphic_unit_at_cusp_1 h hW ν hν
  obtain ⟨f, η, H⟩ := exists_controlled_moving_frame h hW hd hC ν hν ht
  obtain ⟨e, ind, sp, red, he⟩ := h.lattice K L W hW f H.trdeg_of_independent_coordinate_polynomials (galois_double_theta_translate (2 • (exists_monic_division_degree_bound K f)⁻)) inferInstance
  have H' : ∀ b : Bool, ControlledMovingFrame W Q d C (if b then f⁻¹ else f) (if b then η * f ^ 2 else η) := by
    rintro (_ | _)
    exacts [H, H.exi_104 h hW hd hC]
  choose s hs local_orbit_comparison using fun b => (H' b).exists_ring_model_of_galois_rat_func h hW hd hC
  let Δ : ApproximateRootTranslations K L m := ⟨_, fun i => η * e i, f, η, s⟩
  have h0 : ∀ y, bounded_adjoin_representation W.toSubring Δ.e y ↔ y ∈ galois_double_theta_translate (16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j))) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, y / η ∈ V.V := by
    intro y
    obtain ⟨y, rfl⟩ : ∃ x, y = η * x := ⟨y / η, (mul_div_cancel₀ _ H.ne).symm⟩
    rw [H.valuation_base_change_of_order_one, mul_div_cancel_left₀ _ H.ne, ← he]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    simp only [Δ, ← mul_smul_comm, ← Finset.mul_sum, mul_right_inj' H.ne]
  have h1 : ∀ b y, bounded_adjoin_representation W.toSubring Δ.e y ↔ y ∈ galois_double_theta_translate (16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j))) ∧
      ∀ V ∈ exists_bounded_irreducible_cover W (Δ.φ b), y / Δ.u b ∈ V.V := by
    rintro (_ | _) y
    · exact h0 y
    · rw [h0]
      change _ ↔ _ ∧ ∀ V ∈ exists_bounded_irreducible_cover W f⁻¹, y / (η * f ^ 2) ∈ V.V
      rw [(h.closure K L W hW f H.trdeg_of_independent_coordinate_polynomials).2.2.1]
      refine and_congr_right fun _ => forall₂_congr fun V hV => ?_
      simp only [← V.V.valuation_le_one_iff, map_div₀, map_mul, map_pow, valuation_eq_one_of_translated_frame hV, one_pow, mul_one]
  have ring : ∀ b, Δ.ring W.toSubring b = preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b) := fun b => (H' b).approximation_ring_eq h hW (h1 b)
  have int : ∀ b i, Δ.e i / Δ.u b ∈ preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b) := fun b i => (ring b).le (coordinate_mem_generated_field ⟨i, rfl⟩)
  have eval_product_coeff_relation : ∀ i, Δ.e i / Δ.η = e i := fun i => mul_div_cancel_left₀ _ H.ne
  refine ⟨Δ, H.trdeg_of_independent_coordinate_polynomials, ind.map' (LinearMap.mulLeft K η) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ H.ne)),
    fun C' hC' => ?_, fun b => ⟨(h1 b _).2 ⟨?_, fun V _ => ?_⟩, (ring b).ge (adjoin_member_satisfies_approximation _ _ (coordinate_mem_generated_field rfl))⟩, int,
    fun b => exists_invertible_matrix_of_composition h hW (H' b).trdeg_of_independent_coordinate_polynomials (ring b), fun b c hc => ?_, fun b => ?_, fun b => ?_, ?_⟩
  · obtain rfl : C' = C := Finsupp.ext fun P => (hC' P).trans (hC P).symm
    change Submodule.span K (Set.range (LinearMap.mulLeft K η ∘ e)) = _
    rw [Set.range_comp, Submodule.span_image, sp]
    ext y
    exact ⟨fun ⟨x, hx, c⟩ => c ▸ (H.valuation_base_change_of_order_one x).2 hx, fun c => ⟨y / η, (H.valuation_base_change_of_order_one _).1
      (by rwa [mul_div_cancel₀ _ H.ne]), mul_div_cancel₀ _ H.ne⟩⟩
  · refine (mem_divisor_space_iff_1 (H' b).ne).2 ?_
    rw [(H' b).div]
    exact nsmul_nonneg (negPart_nonneg _) 2
  · rw [div_self (a := Δ.u b) (H' b).ne]; exact one_mem _
  · obtain ⟨c₁, c₂, c₃, c₄⟩ := hs b c hc
    have c₀ : c.φ = Δ.φ b := c₁
    exact ⟨c₀, c₃, (ring b).ge (c₀ ▸ c₂.1), fun i => c₂.2.1 (c₀ ▸ int b i), c₄⟩
  · rw [ring]; exact local_orbit_comparison b
  · obtain ⟨β, p, i, a, a', a'', -⟩ := (h.frame K L W hW (Δ.φ b) (H' b).trdeg_of_independent_coordinate_polynomials).2.2
    exact ⟨β, p, i, fun j => (ring b).ge (a j), a', a''⟩
  · simp only [ring, eval_product_coeff_relation]
    exact exists_dual_coordinate_expansion h hW H.trdeg_of_independent_coordinate_polynomials (fun i => eval_product_coeff_relation i ▸ int false i) red

end w_arith.UniformTestBounds
