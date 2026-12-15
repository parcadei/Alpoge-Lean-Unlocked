import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M53115

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace valuation_of_polynomial_extension

theorem alg_111 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem invariant_siegel_family_mono_2 {n : ℕ} (X : Mie_100 n) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.Inv_100 g e) : X.Inv_100 g' e :=
  ⟨h.1.trans hg, fun i => alg_111 hg (h.2 i)⟩

theorem system_condition_mono {n : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} {g g' : ℕ}
    (hg : g ≤ g') (h : polynomial_direction_condition_1 g z) : polynomial_direction_condition_1 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => alg_111 hg (hw l), hgen⟩

theorem polynomial_size_bounds_mono_2 {n : ℕ} (P : LieWordEvaluationData n) {g g' : ℕ} (hg : g ≤ g') (h : P.Pol_100 g) :
    P.Pol_100 g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨system_condition_mono hg h1, invariant_siegel_family_mono_2 P.B hg h2, h3.trans hg, fun C hC => ?_⟩
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := h4 C hC
  exact ⟨system_condition_mono hg c1, invariant_siegel_family_mono_2 C.Y hg c2, alg_111 hg curve_point_vanishing_of_fiber_hypotheses⟩

theorem normalized_gap_basis_bound {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
    (hf : f ∈ is_unit_of_specialized_block_matrix e) (h0 : f ≠ 0) : ∃ l, e l ≠ 0 := by
  by_contra eva_108
  push Not at eva_108
  apply h0
  have : is_unit_of_specialized_block_matrix e = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨l, rfl⟩
    exact eva_108 l
  rw [this] at hf
  exact (Submodule.mem_bot ℚ).mp hf

theorem rec {G : ℕ → ℕ} (hG : Num_100 G) (hS : logarithmic_height_condition G) (s n L : ℕ) (P : LieWordEvaluationData n)
    (hP : P.Pol_100 s) (hs : L ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → P.B.K), k + N ≤ s → P.B.Inv_100 (G^[k] s) e →
      ∀ f ∈ is_unit_of_specialized_block_matrix e, f ≠ 0 → (∀ i, P.pair_decomposition_compatible_1 1 (P.y i * f)) →
        ∃ b ∈ is_unit_of_specialized_block_matrix e, b ≠ 0 ∧ Alg_102 (G^[s] s) P.B.τ b ∧ P.uniform_extension_property L b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := normalized_gap_basis_bound hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 hme_100
    by_cases hA : ∃ l, ¬ P.uniform_extension_property L (e l)
    · have hst : s ≤ G^[k] s := hG.le_iterate_of_growth k s
      obtain ⟨e', lie_bracket_eq_zero_of_ne, hsub, hlo_136⟩ :=
        hS (G^[k] s) n L N P e (polynomial_size_bounds_mono_2 P hst hP) he (hs.trans hst) hA
      have he'' : P.B.Inv_100 (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (hlo_136 f hf hme_100) h0 hme_100
      refine ⟨b, ?_, analytic_polynomial_condition_of_special_linear, hbs, hba⟩
      have hle : is_unit_of_specialized_block_matrix e' ≤ is_unit_of_specialized_block_matrix e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := normalized_gap_basis_bound hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        alg_111 (hG.iterate_le_size_add_mul (by omega) le_rfl) (he.2 l), hA l⟩

end valuation_of_polynomial_extension

theorem valuation_of_polynomial_extension : valuation_restriction_condition_83 := by
  intro G G' blo_104 hS s n L N P e hP he hL f hf h0 hme_100
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbs, hba⟩ :=
    valuation_of_polynomial_extension.rec blo_104.1 hS s n L P hP hL N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 hme_100
  refine ⟨b, hb, analytic_polynomial_condition_of_special_linear, valuation_of_polynomial_extension.alg_111 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := blo_104.1.le_iterate_of_growth 99 s
  exact (blo_104.1.iterate_le_size_add_mul h1 le_rfl).trans (blo_104.2 s)

end w_arith.PolynomialLinearAlgebra_1.Cone
