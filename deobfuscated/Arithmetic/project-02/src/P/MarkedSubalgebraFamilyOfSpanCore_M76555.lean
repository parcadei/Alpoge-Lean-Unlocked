import P.CoprimeCurveDegreeCriterion_M52641

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module Filter WithZero
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate separates_subsets
open scoped Classical
open ValuationMoments

theorem marked_subalgebra_family_of_span_core (h : SpanCoreHypotheses) : FiniteSpanBounds.MarkedSubalgebraFamily := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc _ _ _ _ g hg M hM
  have := hM.fn
  choose π val using coprime_curve_degree_criterion h.exists_nonsingular_derivative_matrix he hl hc hg hM
  have reg : ∀ P (z : M) w, z = ℓ w → ((π P).1 z ≤ 1 ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ 1) := fun P z w => val P z w 0
  have surj : Function.Surjective π := fun Q => by
    obtain ⟨R, r1, r2⟩ := h.intermediate_valuation_condition_53 𝒰 E L K Ω e ℓ he hl hc inferInstance inferInstance M hM.fn
      Q.1.valuationSubring fun a => valuation_algebra_map_le_one_3 Q a
    have ex : ∀ k, ∃ P : PadicComplexValuation (E k) (L k), R k ≠ ⊤ → ∀ f, f ∈ R k ↔ P.1 f ≤ 1 := fun k => by
      by_cases c : R k = ⊤
      · exact ⟨Classical.arbitrary _, fun a => (a c).elim⟩
      · exact (exists_coefficient_list (R k) c (r1 k)).imp fun _ a _ => a
    choose P hP using ex
    obtain ⟨u, hu⟩ := hl.1 (Q.u⁻¹ : M)
    have ne : ∀ᶠ k in 𝒰, u k ∉ R k := Ultrafilter.eventually_not.2 fun a => by
      have := r2 _ _ hu.symm a
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, uniformizer_valuation_1, ← exp_neg, ← exp_zero, exp_le_exp] at this
      omega
    refine ⟨P, valuation_eq_of_unit_ball_subset fun z a => ?_⟩
    obtain ⟨w, hw⟩ := hl.1 z
    exact r2 z w hw.symm ((ne.and ((reg P z w hw.symm).1 a)).mono fun k c =>
      (hP k (fun t => c.1 (t ▸ trivial)) _).2 c.2)
  have inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k := fun P P' => by
    refine ⟨fun a => by_contra fun c => ?_, fun a => valuation_eq_of_unit_ball_subset fun z b => ?_⟩
    · choose b evr_100 blm_100 using fun k => exists_of_prescribed_valuation h.exists_nonsingular_derivative_matrix (P k) (n := 2 * g + 1) (by rw [hg]; omega)
      have := (reg P' ⟨_, linear_image_mem_of_pole_bounds hM evr_100⟩ b rfl).2 ((Ultrafilter.eventually_not.2 c).mono fun k d => by
        simpa [Finsupp.single_eq_of_ne' d] using mem_divisor_space_iff.1 (evr_100 k) (P' k))
      obtain ⟨k, d⟩ := ((reg P _ b rfl).1 (a ▸ this)).exists
      rw [blm_100, ← exp_zero, exp_le_exp] at d
      omega
    · obtain ⟨w, hw⟩ := hl.1 z
      exact (reg P' z w hw.symm).2 ((a.and ((reg P z w hw.symm).1 b)).mono fun k c => c.1 ▸ c.2)
  refine ⟨π, surj, inj, val, fun P z w hz => ?_, fun P z w n hz => ?_⟩
  · by_cases c : (π P).1 z ≤ 1
    · refine PadicComplexValuation.eval_eq_quadratic_remainder _ (ValuationExtension_1.valuation_comparison_of_uniformizer.2 ((val P _ (w - fun k => algebraMap _ _ ((P k).ev (w k))) _ ?_).2
        (((reg P z w hz).1 c).mono fun k a => ValuationExtension_1.valuation_comparison_of_uniformizer.1 ((P k).from_spec_eval_of_is_affine_open a))))
      rw [map_sub, ← hc, ← hz]
      rfl
    · rw [PadicComplexValuation.eval_eq_zero_of_one_lt _ (not_le.1 c), eq_comm, he.2]
      exact (Ultrafilter.eventually_not.2 fun a => c ((reg P z w hz).2 a)).mono fun k a => PadicComplexValuation.eval_eq_zero_of_one_lt _ (not_le.1 a)
  · have key : ∀ P', (π P').1 z ≤ exp ((n • field_range_le_of_ratios_generate (π P)) (π P')) ↔
        ∀ᶠ k in 𝒰, (P' k).1 (w k) ≤ exp ((n • field_range_le_of_ratios_generate (P k)) (P' k)) := fun P' => by
      refine (val P' z w _ hz).trans (eventually_congr ?_)
      by_cases c : π P = π P'
      · exact ((inj _ _).1 c).mono fun k a => by simp [c, a]
      · exact (Ultrafilter.eventually_not.2 fun a => c ((inj _ _).2 a)).mono fun k a => by
          simp [Finsupp.single_eq_of_ne' c, Finsupp.single_eq_of_ne' a]
    refine ⟨fun a => ?_, fun a => mem_divisor_space_iff.2 fun Q => ?_⟩
    · have ex : ∀ k, ∃ P' : PadicComplexValuation (E k) (L k), P'.1 (w k) ≤ exp ((n • field_range_le_of_ratios_generate (P k)) P') → w k ∈ galois_double_theta_translate (n • field_range_le_of_ratios_generate (P k)) :=
        fun k => by
          by_cases c : w k ∈ galois_double_theta_translate (n • field_range_le_of_ratios_generate (P k))
          · exact ⟨P k, fun _ => c⟩
          · exact (not_forall.1 (mt mem_divisor_space_iff.2 c)).imp fun _ b d => (b d).elim
      choose P' hP' using ex
      exact ((key P').1 (mem_divisor_space_iff.1 a _)).mono hP'
    · obtain ⟨P', rfl⟩ := surj Q
      exact (key P').2 (a.mono fun k b => mem_divisor_space_iff.1 b _)

end w_arith.UniformTestBounds.FiniteSpanBounds
