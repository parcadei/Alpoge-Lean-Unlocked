import P.Bounded_M84505
import P.EventuallyConstantAdjoinOfUltralimit_M86093

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module Polynomial Height
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor separates_subsets

namespace ValuedRoots

theorem mono {K L : Type} [Field K] [Field L] [Algebra K L] {g m N : ℕ} {x : PadicComplexValuation K L} {y : Fin m → PadicComplexValuation K L} {τ : L}
    {T : Finset (PowerSeriesFrobeniusLift K L)} {h h' : ℝ} (H : frobenius_lift_bound_1 g x y τ T N h) (le : h ≤ h') : frobenius_lift_bound_1 g x y τ T N h' := by
  obtain ⟨s, hs⟩ := H
  refine ⟨s, fun E _ _ σ hσ => ?_⟩
  obtain ⟨μ, μ', h₁, h₂, h₃⟩ := hs E σ hσ
  exact ⟨μ, μ', h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))⟩

theorem aeval_eq_zero_iff_of_split {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] (ψ : E →ₐ[F] K) {f : F[X]}
    {n : ℕ} {α : Fin n → E} (h : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (a : K) :
    aeval a f = 0 ↔ ∃ i, a = ψ (α i) := by
  have e : aeval a f = eval₂ (ψ : E →+* K) a (f.map (algebraMap F E)) := by
    rw [eval₂_map, ψ.comp_algebraMap, aeval_def]
  rw [e, h, eval₂_finsetProd, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end ValuedRoots
open ValuedRoots

theorem local_valuation_transfer_of_bounds (h : HomogeneousSpanBounds) : FiniteSpanBounds.Moc_101 := by
  intro g m hyp Φ₀ ν ν' s r k relative_function_field_iff_valuation_patch_cover pos mem_valuation_subring_of_monic
  let Φ : MarkedFamilyRationalFunctions := ⟨Φ₀, ν, ν', s, r, k, relative_function_field_iff_valuation_patch_cover, pos, mem_valuation_subring_of_monic⟩
  obtain ⟨N, hN⟩ := h.bounded_data Φ g m hyp
  obtain ⟨c₁, hc₁⟩ := h.prime_residue_condition_18 N N.pos
  obtain ⟨c₂, hc₂⟩ := h.finite_ideal_condition_3 N N.pos
  refine ⟨2 * Real.log N + max c₁ c₂, fun F _ _ P w hg hw => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨L, _, _, _, ι, x, y, d, S, E, _, _, σ, a, b, exists_iterate_stable_prime_subset, top, low, size, bounded_relation_complexity_of_section_coordinate, norm_leading_coeff_mul_le, e⟩ := h.smooth_homogeneous_presentation Φ m F K P w hw
  obtain ⟨T, good, hT⟩ := hN K L d S x y (exists_iterate_stable_prime_subset.prime_matrix_condition_of_siegel_geometry.trans hg) top exists_iterate_stable_prime_subset.exists_uniform_weight_relation low
  have coordinate_factor : ∀ τ, x.valuation_pow_degree_le_of_total_degree_le τ = 1 → ∀ c ≤ max c₁ c₂,
      frobenius_lift_bound_1 g x y τ T N (w + (2 * Real.log N + max c₁ c₂) - c) := fun τ hτ c hc => by
    obtain ⟨l, analytic_at_of_local_condition, hl⟩ := h.absolute_value_bound_3 K L Φ d S x τ _ _ hτ (size τ hτ) bounded_relation_complexity_of_section_coordinate norm_leading_coeff_mul_le
    let : Algebra E K := σ.toAlgebra
    have : Algebra.IsAlgebraic E K := .tower_top (K := ℚ) E
    refine mono (h.finite_log_bound_5 K L E g m _ _ Φ.k N x y τ T a b l pos (separates_subsets.ValuedRoots.eval_ne_zero_iff_eventually bounded_relation_complexity_of_section_coordinate.1) (separates_subsets.ValuedRoots.eval_ne_zero_iff_eventually norm_leading_coeff_mul_le.1) analytic_at_of_local_condition
      fun β hβ => ?_) (by rw [← e]; linarith)
    obtain ⟨Δ, hΔ, wi, lie_representation_subquotient⟩ := hT β hβ
    exact ⟨Δ, hΔ, wi, hl _ _ (good Δ hΔ).1.ord lie_representation_subquotient⟩
  refine ⟨fun E' _ _ _ u f n α hu hf => ?_, fun j I symmetric_shear_conjugation hj hI => ?_⟩
  · obtain ⟨z, mem, ord, inj, root⟩ := h.primitive_recursive_data K L F P ι m x y u f exists_iterate_stable_prime_subset hu
    obtain rfl : g = 0 := hg.symm.trans z
    have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let ψ : E' →ₐ[F] K := IsAlgClosed.lift
    let : Algebra E' K := ψ.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic E' K := .tower_top (K := ℚ) E'
    have o : x.valuation_pow_degree_le_of_total_degree_le (ι u)⁻¹ = 1 := by rw [← zpow_neg_one, x.valuation_exponent_zpow_1, ord]; rfl
    have two : ∃ i i', α i ≠ α i' := by
      obtain ⟨i, hi⟩ := (aeval_eq_zero_iff_of_split ψ hf _).1 ((root _).2 ⟨⟨0, by omega⟩, rfl⟩)
      obtain ⟨i', hi'⟩ := (aeval_eq_zero_iff_of_split ψ hf _).1 ((root _).2 ⟨⟨1, by omega⟩, rfl⟩)
      exact ⟨i, i', fun c => zero_ne_one (congrArg Fin.val (inj (hi.trans (c ▸ hi'.symm))))⟩
    have := hc₁ K L E' m n x y (ι u) T _ α mem ord exists_iterate_stable_prime_subset.exists_uniform_weight_relation two
      (fun i => (root _).1 ((aeval_eq_zero_iff_of_split ψ hf _).2 ⟨i, rfl⟩))
      (fun Δ hΔ => (good Δ hΔ).1) (coordinate_factor _ o c₁ (le_max_left _ _))
    rwa [sub_add_cancel] at this
  · obtain ⟨ψ, τ, ring, deg, exists_computable_phase_bound⟩ := h.finite_index_condition_35 K L F P ι m x y j I exists_iterate_stable_prime_subset hj hI
    subst hg
    have := hc₂ K L F _ I ψ _ m x y τ T _ symmetric_shear_conjugation deg ring exists_iterate_stable_prime_subset.exists_uniform_weight_relation exists_computable_phase_bound good (coordinate_factor τ ring.param c₂ (le_max_right _ _))
    rwa [sub_add_cancel] at this

end w_arith.UniformTestBounds.FiniteSpanBounds
