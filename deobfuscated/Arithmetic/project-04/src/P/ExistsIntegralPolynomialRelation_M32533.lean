import P.FiltrationBreakpoints_M92743
import P.BombieriLangConjecture_M17540
import P.EffectiveFormBoundMono_M43362

noncomputable section

namespace w_arith.ProjectiveHeights_1

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1 IntermediateField

namespace branch_index_type

theorem exists_integral_polynomial_relation {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (a : K) :
    ∃ P : MvPolynomial (Option (Fin n)) ℤ, P ≠ 0 ∧ aeval (fun o : Option (Fin n) => o.elim a t) P = 0 := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim a t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, h⟩
    have := ht.isAlgebraic
    exact h (Algebra.IsAlgebraic.isAlgebraic a)
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  have int_109 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim a t :=
    fun h => hQ (h.extendScalars ℚ)
  simp only [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero, not_forall] at int_109
  obtain ⟨P, hP, eva_108⟩ := int_109
  exact ⟨P, eva_108, hP⟩

theorem bounded_total_degree_add_coeff_sum {σ : Type} (P : MvPolynomial σ ℤ) :
    Bounded_1 (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) P :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

end branch_index_type

open branch_index_type in
theorem exists_bounded_general_type_model (dual : SearchHeights_1.adapted_derivation_basis) (h : bombieri_lang_density_condition) (h' : bombieri_lang_exceptional_locus_condition) :
    ∃ (M g : ℕ) (X : EquivariantResidueModel M), 0 < X.n ∧ M ≤ g ∧ X.Pol_100 g ∧ IsGeneralType_1 ℚ X.K X.n := by
  obtain ⟨K, _, inst, Y, hY⟩ := h
  have hG := h' ℚ K 1 Y hY
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have top := Y.integral_comparison_eq
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range Y.x)) K :=
    isAlgebraic_adjoin_iff_top.1 ⟨fun a => isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : adjoin ℚ (Set.range Y.x))⟩
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range Y.x)
  have := ((Set.finite_range Y.x).subset sub).fintype
  choose T hT using fun i : Fin (Fintype.card t) => sub ((Fintype.equivFin t).symm i).2
  have basis : IsTranscendenceBasis ℚ (Y.x ∘ T) :=
    (funext hT : Y.x ∘ T = _).symm ▸ ht.comp_equiv (Fintype.equivFin t).symm
  obtain ⟨D, hD⟩ := (dual _ _ _ basis).1
  have hn : Fintype.card t = 1 := by
    obtain ⟨s, hs⟩ := hG.1
    have h1 := basis.cardinalMk_eq_trdeg
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_inj] at h1
    exact h1
  choose P hP0 hP using fun b => exists_integral_polynomial_relation basis (Y.x b)
  let sz : Fin (Y.M + 1) → ℕ := fun b => (P b).totalDegree + ∑ a ∈ (P b).support, ((P b).coeff a).natAbs
  refine ⟨Y.M, Y.M + ∑ b, sz b, ⟨K, Fintype.card t, Y.x, T, D, Y.x_zero, top, basis, hD⟩, ?_, Nat.le_add_right _ _,
    fun b => ⟨P b, hP0 b, effective_form_bound_mono ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Nat.le_add_left _ _)) (bounded_total_degree_add_coeff_sum (P b)), hP b⟩, ?_⟩
  · show 0 < Fintype.card t
    omega
  · show IsGeneralType_1 ℚ K (Fintype.card t)
    rw [hn]
    exact hG

end w_arith.ProjectiveHeights_1
