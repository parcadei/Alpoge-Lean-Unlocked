import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry witt_homogeneous_certificate SchemeFamilyOverRationals Filter

namespace scheme_theoretic_result
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem hol_100 (h : is_unit_at y f) (h' : is_unit_at y g) : is_unit_at y (f / g) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem mul (h : is_unit_at y f) (h' : is_unit_at y g) : is_unit_at y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

end scheme_theoretic_result
open scheme_theoretic_result

theorem scheme_theoretic_result : asymptotic_bound_condition := by
  intro b Φ
  have l := b.witt_integrality Φ.X
  have co : kernel_continuity_condition Φ.f := fun y => by
    obtain ⟨U, h, a, m, -, u⟩ := Φ.exists_local_hypersurface_presentation y
    filter_upwards [U.1.2.mem_nhds m, (l.1 _).2.1.mem_nhds (u y m)] with z hz e
    have := hol_100 (u z hz) e
    rwa [div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 (u y m).1).1] at this
  refine ⟨co, fun y => ?_, fun y => ?_⟩
  · filter_upwards [co y, (b.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals y).2.1] with z e e'
    have := hol_100 e' e
    rwa [div_div_div_comm] at this
  obtain ⟨U, h, a, m, k, u⟩ := Φ.exists_local_hypersurface_presentation y
  obtain ⟨n, n'⟩ := div_ne_zero_iff.1 (u y m).1
  obtain ⟨r, r'⟩ := l.2.2 U h a y m
  refine ⟨?_, ?_⟩
  · have := mul_mem r (u y m).2.2
    rwa [← div_eq_mul_inv, div_div_cancel₀ n] at this
  · have s : y ∈ Set.range Φ.z ↔ y ∉ Φ.X.basicOpen a := by
      rw [← Φ.z.isClosedEmbedding.isClosed_range.closure_eq, ← Φ.z.support_ker, SetLike.mem_coe,
        Scheme.IdealSheafData.mem_support_iff_of_mem m, k, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
      rfl
    rw [s, not_not, ← r']
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := mul (u y m) e
      rwa [div_mul_cancel₀ _ n'] at this
    · have := hol_100 e (u y m)
      rwa [div_div_cancel₀ n] at this

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
