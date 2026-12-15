import P.Bounded_M84505
import P.ExistsCountableCompatibleExtension_M25540

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V NumberField Module SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate.number_field_abs_value_property FinitePlaces WithZero PolynomialLinearAlgebra_1
namespace NumberFieldFinset

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [Mie_100 K L] {x : PadicComplexValuation K L} {τ u : L} {ρ : K}

omit [IsAlgClosed K] [Mie_100 K L] in
theorem valuation_galois_action (hρ : ρ ≠ 0) (ou : x.valuation_pow_degree_le_of_total_degree_le u = 1) : x.valuation_pow_degree_le_of_total_degree_le (ρ⁻¹ • u) = 1 := by
  have u0 : u ≠ 0 := fun h => by simp [h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at ou
  rw [Algebra.smul_def, x.valuation_exponent_mul ((map_ne_zero _).2 (inv_ne_zero hρ)) u0, x.order_constant_eq_zero, ou, zero_add]

theorem ev_algebra_map_mul (h_loc_18393 : x.valuation_pow_degree_le_of_total_degree_le τ = 1) (ou : x.valuation_pow_degree_le_of_total_degree_le u = 1) : x.ev (τ / ρ⁻¹ • u) = x.ev (τ / u) * ρ := by
  have u0 : u ≠ 0 := fun h => by simp [h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at ou
  have h_lt_532 : τ ≠ 0 := fun h => by simp [h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at h_loc_18393
  rw [Algebra.smul_def, map_inv₀, mul_comm, ← div_div, div_inv_eq_mul, x.ev_mul_congr _ (valuation_algebra_map_le_one_3 x ρ),
    x.eval_eq_quadratic_remainder (f := algebraMap K L ρ) (a := ρ) (by simp)]
  rw [map_div₀, x.valuation_eq_exp_neg_valuation_exponent u0, x.valuation_eq_exp_neg_valuation_exponent h_lt_532, h_loc_18393, ou, div_self exp_ne_zero]

end

variable {E : Type} [Field E] [NumberField E]

theorem sum_infinite_log_nat_cast (M : ℕ) : ∑ v : InfinitePlace E, v.mult * Real.log (v (M : E)) = finrank ℚ E * Real.log M := by
  simp only [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem weighted_log_sum_bound {M M' : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) {μ : InfinitePlace E → E} {μ' : FinitePlace E → E}
    (h : ∀ v, μ v ≠ 0) (h' : ∀ v, μ' v ≠ 0) (fin : (Set.range μ').Finite) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v * (M : E)⁻¹)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v * M')) =
      ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v)) -
        finrank ℚ E * (Real.log M + Real.log M') := by
  have n : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have n' : (M' : E) ≠ 0 := Nat.cast_ne_zero.2 hM'
  have e : ∀ v : InfinitePlace E, Real.log (v (μ v * (M : E)⁻¹)) = Real.log (v (μ v)) - Real.log (v M) := fun v => by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv,
      Real.log_div (InfinitePlace.pos_iff.2 (h v)).ne' (InfinitePlace.pos_iff.2 n).ne']
  have e' : ∀ v : FinitePlace E, Real.log (v (μ' v * M')) = Real.log (v (μ' v)) + Real.log (v M') := fun v => by
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.2 (h' v)).ne' (FinitePlace.pos_iff.2 n').ne']
  have := sum_log_places_eq_zero n'
  simp only [e, e', mul_sub, Finset.sum_sub_distrib]
  rw [finsum_add_distrib (log_finite_place_has_finite_support fin h') (log_finite_place_has_finite_support Set.finite_range_const fun _ => n')]
  rw [sum_infinite_log_nat_cast] at this ⊢
  linarith

theorem finite_nonunit_places_of_finite_range {ν : FinitePlace E → E} (fin : (Set.range ν).Finite) (h : ∀ v, ν v ≠ 0) :
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite :=
  (log_finite_place_has_finite_support fin h).subset fun v wed_100 => Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.2 (h v)) wed_100

end NumberFieldFinset
open NumberFieldFinset

theorem directed_valuation_of_finite_bounds (h : FiniteAbsoluteValueBounds) : FiniteSpanBounds.DirectedValuationComplex := by
  classical
  intro N hN
  refine ⟨Real.log (8 * N ^ 5 : ℕ) + Real.log (N ^ 3 : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ A I ψ g m x y τ T H hg hm hA ap hI hT ⟨s, hs⟩
  subst hm
  have M0 : 8 * N ^ 5 ≠ 0 := by positivity
  have FreeGradedGenerators : N ^ 3 ≠ 0 := by positivity
  obtain ⟨s₁, h₁⟩ := h.field_point_functor K L F A ψ _ x y τ hA ap
  choose! s₂ h₂ using fun (ρ : K) (hρ : ρ ≠ 0) (Δ : PowerSeriesFrobeniusLift K L) (affine_combination_mem_target : Δ ∈ T) => h.finite_abs_value_condition_2 K L F A ψ g _ x y τ
    (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) hA ap (valuation_galois_action hρ (hT Δ affine_combination_mem_target).1.ord)
  obtain ⟨E, _, _, _, σ, sub⟩ := exists_common_field_of_definition F
    ((s ∪ s₁) ∪ (T.biUnion (s₂ ((8 * N ^ 5 : ℕ) : K)⁻¹) ∪ T.biUnion (s₂ (N ^ 3 : ℕ))))
  simp only [Finset.coe_union, Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion₂_subset_iff] at sub
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub.1.1
  obtain ⟨χ, inj, hχ⟩ := h₁ E σ sub.1.2
  have fin := finite_range_of_map_mem_finset (σ : E →+* K) T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩
  have d : ∀ v : InfinitePlace E, ∃ ι, local_character_expansion_condition g χ v.1 ι (μ v * ((8 * N ^ 5 : ℕ) : E)⁻¹) := fun v => by
    obtain ⟨Δ, affine_combination_mem_target, e, φ, hφ, w⟩ := hμ v
    refine h₂ _ (inv_ne_zero (Nat.cast_ne_zero.2 M0)) Δ affine_combination_mem_target E σ χ _ _ {a | ‖φ a‖ ≤ 1} (sub.2.1 Δ affine_combination_mem_target) hχ ?_
      (fun a m => (hφ a).ge.trans m)
      ((h.rational_ultrascale_1 K L g _ N x y Δ _ hg hN ap (hT Δ affine_combination_mem_target).1).2 φ (by push_cast; rfl) (hT Δ affine_combination_mem_target).2 w)
    rw [ev_algebra_map_mul hA.param (hT Δ affine_combination_mem_target).1.ord, map_mul, map_inv₀, map_natCast, ← e, RingHom.coe_coe]
  have d' : ∀ v : FinitePlace E, ∃ ι, local_character_expansion_condition g χ v.1 ι (μ' v * (N ^ 3 : ℕ)) := fun v => by
    obtain ⟨Δ, affine_combination_mem_target, e, W, hW, w⟩ := hμ' v
    refine h₂ _ (Nat.cast_ne_zero.2 FreeGradedGenerators) Δ affine_combination_mem_target E σ χ _ _ W.toSubring (sub.2.2 Δ affine_combination_mem_target) hχ ?_ (fun a m => (hW a).1 m)
      ((h.rational_ultrascale_1 K L g _ N x y Δ _ hg hN ap (hT Δ affine_combination_mem_target).1).1 W.toSubring (by push_cast; rfl) w)
    rw [ev_algebra_map_mul hA.param (hT Δ affine_combination_mem_target).1.ord, map_mul, map_natCast, ← e, RingHom.coe_coe]
  refine ⟨E, _, inferInstance, _, χ, _, _, inj, fun i f m => σ.injective ?_, d, d', finite_nonunit_places_of_finite_range
    ((fin.image (· * ((N ^ 3 : ℕ) : E))).subset ?_) fun v => (d' v).elim fun _ e => e.1, ?_⟩
  · exact ((hχ i f).trans (((y i).ev_eq_zero_iff_valuation_lt_one (hI f m i).le).2 (hI f m i))).trans (map_zero σ).symm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [weighted_log_sum_bound M0 FreeGradedGenerators (fun v => (d v).elim fun _ e => left_ne_zero_of_mul e.1)
    (fun v => (d' v).elim fun _ e => left_ne_zero_of_mul e.1) fin, ← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E),
    finrank_mul_finrank]
  linarith

end w_arith.UniformTestBounds.FiniteSpanBounds
