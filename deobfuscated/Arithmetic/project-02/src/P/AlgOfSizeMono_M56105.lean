import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

namespace size_hypothesis_holds

theorem alg_111 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem invariant_siegel_family_mono_2 {d : ℕ} (X : CharZeroCoordinateData d) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.Inv_100 g e) : X.Inv_100 g' e :=
  ⟨h.1.trans hg, fun i => alg_111 hg (h.2 i)⟩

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

theorem rec {G : ℕ → ℕ} (hG : Num_100 G) (hS : SiegelGeneratorStep G) (s d L m j : ℕ) (X : CharZeroCoordinateData d)
    (hy : X.Inv_100 s X.y) (hL : 0 < L) (hs : L + m + j ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → X.K), k + N ≤ s → X.Inv_100 (G^[k] s) e →
      ∀ f ∈ is_unit_of_specialized_block_matrix e, f ≠ 0 →
      (∀ a, X.IsForm_1 m (X.y a ^ j * f)) →
        ∃ b ∈ is_unit_of_specialized_block_matrix e, b ≠ 0 ∧ Alg_102 (G^[s] s) X.τ b ∧ X.uniform_extension_property L m j b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := normalized_gap_basis_bound hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 complex_function_pairing
    by_cases hA : ∃ l, ¬ X.uniform_extension_property L m j (e l)
    · have hst : s ≤ G^[k] s := hG.le_iterate_of_growth k s
      obtain ⟨e', lie_bracket_eq_zero_of_ne, hsub, hlo_136⟩ :=
        hS (G^[k] s) d L m j N X e (invariant_siegel_family_mono_2 X hst hy) he hL (hs.trans hst) hA
      have he'' : X.Inv_100 (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (hlo_136 f hf complex_function_pairing) h0 complex_function_pairing
      refine ⟨b, ?_, analytic_polynomial_condition_of_special_linear, hbs, hba⟩
      have hle : is_unit_of_specialized_block_matrix e' ≤ is_unit_of_specialized_block_matrix e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := normalized_gap_basis_bound hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        alg_111 (hG.iterate_le_size_add_mul (by omega) le_rfl) (he.2 l), hA l⟩

end size_hypothesis_holds

theorem size_hypothesis_holds : size_hypothesis := by
  intro G G' blo_104 hS s d L m j N X e hy he hL hs f hf h0 complex_function_pairing
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbs, hba⟩ :=
    size_hypothesis_holds.rec blo_104.1 hS s d L m j X hy hL hs N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 complex_function_pairing
  refine ⟨b, hb, analytic_polynomial_condition_of_special_linear, size_hypothesis_holds.alg_111 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := blo_104.1.le_iterate_of_growth 99 s
  exact (blo_104.1.iterate_le_size_add_mul h1 le_rfl).trans (blo_104.2 s)

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
