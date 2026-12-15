import P.MemPlaceRingIff_M59725

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} {b : AbsoluteValueExtensionPoint L t}
  {c c' : Ω} {l l' : L}

theorem square_corner_bounds_algebra_map (l : L) : SquareCornerBounds b.1 (algebraMap L Ω l) l := by simp [SquareCornerBounds]

theorem square_corner_bounds_int_cast (m : ℤ) : SquareCornerBounds b.1 (m : Ω) (m : L) := by simp [SquareCornerBounds]

theorem SquareCornerBounds.le (h : SquareCornerBounds b.1 c l) : b.1 c ≤ 1 := by
  simpa using b.1.map_add_le (le_of_lt h) (b.valuation_algebra_map_le_one l)

theorem SquareCornerBounds.add (h : SquareCornerBounds b.1 c l) (h' : SquareCornerBounds b.1 c' l') : SquareCornerBounds b.1 (c + c') (l + l') := by
  convert b.1.map_add_lt h h' using 1
  rw [SquareCornerBounds, map_add, add_sub_add_comm]

theorem SquareCornerBounds.fg_adjoin_and_is_transcendence_basis (h : SquareCornerBounds b.1 c l) (h' : SquareCornerBounds b.1 c' l') : SquareCornerBounds b.1 (c - c') (l - l') := by
  convert b.1.map_sub_lt h h' using 1
  rw [SquareCornerBounds, (algebraMap L Ω).map_sub, sub_sub_sub_comm]

theorem SquareCornerBounds.mul (h : SquareCornerBounds b.1 c l) (h' : SquareCornerBounds b.1 c' l') : SquareCornerBounds b.1 (c * c') (l * l') := by
  have e : c * c' - algebraMap L Ω (l * l') =
      c * (c' - algebraMap L Ω l') + algebraMap L Ω l' * (c - algebraMap L Ω l) := by
    rw [map_mul]
    ring
  rw [SquareCornerBounds, e]
  refine b.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right h.le (by simp) h'
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.valuation_algebra_map_le_one _) (by simp) h

theorem SquareCornerBounds.plane_interpolation_bound (h : SquareCornerBounds b.1 c l) (h' : SquareCornerBounds b.1 c l') : l = l' := by
  by_contra e
  have := h.fg_adjoin_and_is_transcendence_basis h'
  rw [SquareCornerBounds, sub_self, zero_sub, Valuation.map_neg, b.modular_multiplier_eq_one (sub_ne_zero.2 e)] at this
  exact lt_irrefl _ this

theorem SquareCornerBounds.eq_one_of_frame_mul_eq (h : SquareCornerBounds b.1 c l) (hl : l ≠ 0) : b.1 c = 1 :=
  h.le.antisymm (not_lt.1 fun e => hl (h.plane_interpolation_bound (by simpa [SquareCornerBounds] using e)))

theorem square_corner_bounds_sum_2 {κ : Type} (s : Finset κ) {f : κ → Ω} {g : κ → L} (h : ∀ x ∈ s, SquareCornerBounds b.1 (f x) (g x)) :
    SquareCornerBounds b.1 (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [SquareCornerBounds, map_sum, ← Finset.sum_sub_distrib]
  exact b.1.map_sum_lt one_ne_zero h

variable {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {X : Frame Ω F} (hM : IntegralProjectiveFamily X b.1 M) {n : ℤ} {i : S.ι} {q q' : F}
include hM

theorem residue_algebra_map_mul {f : F} (h : SquareCornerBounds b.1 c l) (hf : M.v i f ≤ 1) :
    M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f := by
  refine ⟨by rw [hM.toCompatibleValuationReductions.valuation_smul]; exact mul_le_one' h.le hf, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, hM.reduce_prime_pow_mul i _ _ (by rw [hM.ext]; exact h.le) hf,
    hM.toCompatibleValuationReductions.reduction_eq_of_close (b.valuation_algebra_map_le_one l) h]

theorem coordinate_functional_smul (c : Ω) (q : F) : M.complex_differentiable_iff_antilinear_zero X n i (c • q) = b.1 c * M.complex_differentiable_iff_antilinear_zero X n i q := by
  rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, smul_div_assoc, hM.toCompatibleValuationReductions.valuation_smul, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero]

theorem cusp_norm_smul (h : SquareCornerBounds b.1 c l) (hq : M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) :
    M.complex_differentiable_iff_antilinear_zero X n i (c • q) ≤ 1 ∧ M.cusp_norm_bounds X n (c • q) i = l • M.cusp_norm_bounds X n q i := by
  simpa only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, AnalyticLocalSection.cusp_norm_bounds, smul_div_assoc] using residue_algebra_map_mul hM h hq

theorem cusp_norm_add (hq : M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) (hq' : M.complex_differentiable_iff_antilinear_zero X n i q' ≤ 1) :
    M.complex_differentiable_iff_antilinear_zero X n i (q + q') ≤ 1 ∧ M.cusp_norm_bounds X n (q + q') i = M.cusp_norm_bounds X n q i + M.cusp_norm_bounds X n q' i := by
  simp only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, AnalyticLocalSection.cusp_norm_bounds, add_div] at *
  exact ⟨(M.v i).map_add_le hq hq', hM.residue_reduction_add i _ _ hq hq'⟩

theorem cusp_bounds_sub (hq : M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) (hq' : M.complex_differentiable_iff_antilinear_zero X n i q' ≤ 1) :
    M.complex_differentiable_iff_antilinear_zero X n i (q - q') ≤ 1 ∧ M.cusp_norm_bounds X n (q - q') i = M.cusp_norm_bounds X n q i - M.cusp_norm_bounds X n q' i := by
  simp only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, AnalyticLocalSection.cusp_norm_bounds, sub_div] at *
  exact ⟨(M.v i).map_sub_le hq hq', hM.toCompatibleValuationReductions.red_sub hq hq'⟩

theorem cusp_bounds_sum {κ : Type} (s : Finset κ) {f : κ → F} {g : κ → S.K i}
    (h : ∀ x ∈ s, M.complex_differentiable_iff_antilinear_zero X n i (f x) ≤ 1 ∧ M.cusp_norm_bounds X n (f x) i = g x) :
    M.complex_differentiable_iff_antilinear_zero X n i (∑ x ∈ s, f x) ≤ 1 ∧ M.cusp_norm_bounds X n (∑ x ∈ s, f x) i = ∑ x ∈ s, g x := by
  simp only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, AnalyticLocalSection.cusp_norm_bounds, Finset.sum_div] at *
  have := hM.toCompatibleValuationReductions.residue_sum_smul_2 s _ fun x hx => (h x hx).1
  exact ⟨this.2, this.1.trans (Finset.sum_congr rfl fun x hx => (h x hx).2)⟩

omit hM in
theorem unit_norm_and_coeff_le {V : Type} [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (h : valued_family_condition b ν e) : (∀ j, ν (e j) = 1) ∧ ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := by
  have h2 : ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := fun a j => by
    rw [h a]
    exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  refine ⟨fun j => le_antisymm ?_ (by simpa [Pi.single_apply] using h2 (Pi.single j 1) j), h2⟩
  have := h (Pi.single j 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  exact Finset.sup_le fun i _ => by split_ifs <;> simp

theorem finite_places_bound [IsCurveFunctionField Ω F] (definable_of_prime_presentations : DifferentialExactness) (ht : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (hn : 1 ≤ n)
    (hq : q ∈ X.R n 0) (s : ℝ≥0) : frame_valuation X n b.1 q ≤ s ↔ ∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ s := by
  simp [(definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.1 n hn q hq]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
