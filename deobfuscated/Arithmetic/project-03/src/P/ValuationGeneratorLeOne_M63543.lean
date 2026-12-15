module
public import P.ResidueCompEq_M50386
public import P.IntermediateFieldNormCondition_M74184
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual IsLocalRing integral_dual_tangent_family_criterion arithmetic_scheme_data
open scoped NNReal

namespace relative_valuation_condition

theorem valuation_generator_le_one_1 {X : Type} [Field X] [Algebra base_field X] {s : AbsoluteValueExtensionPoint} {v : Valuation X ℝ≥0} {g : ℕ}
    {U : Fin g → X} (hG : IntegralValuationPresentation s.v v U) (i : Fin g) : v (U i) ≤ 1 := by
  have := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X', if_pos rfl, map_one] at this
  exact this.le

theorem integral_presentation_valuation_bound {X : Type} [Field X] [Algebra base_field X] (s : AbsoluteValueExtensionPoint) (v : Valuation X ℝ≥0)
    (hc : ∀ c, v (algebraMap base_field X c) = s.v c) {g : ℕ} (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1)
    (hG : IntegralValuationPresentation s.v v U) :
    letI := residue_field_algebra_1 s v hc
    AlgebraicIndependent (extension_carrier s) (residue_coordinates_1 v U hU) := by
  letI := residue_field_algebra_1 s v hc
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra eva_108
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 eva_108
  rw [MvPolynomial.coeff_map, Ne, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one, not_lt] at hd
  have wed_100 := valuation_aeval_eq_one_of_valuation_coeff_eq_one s v U hG P (le_antisymm (P.coeff d).2 hd)
  rw [← residue_comp_eq s v hc U hU P wed_100.le, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one] at hQ
  exact absurd wed_100 (ne_of_lt hQ)

theorem valuation_eval_le_of_coordinates_le_one {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}
    (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := residue_field_comap_algebra w f
      AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (residue_coordinates_1 w t ht)) :
    letI := f.toAlgebra; IntegralValuationPresentation (w.comap f) w t := by
  letI := residue_field_comap_algebra w f
  letI := f.toAlgebra
  intro P
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := weighted_valuation_extension.exists_common_valuation_denominator_1 (w.comap f) P hP
  have hcoe : ((MvPolynomial.eval₂ (comap_valuation_subring_hom w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) Q :
      w.valuationSubring) : Ω) = MvPolynomial.aeval t (Q.map (w.comap f).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (comap_valuation_subring_hom w f) _ Q
  have hres : residue _ (MvPolynomial.eval₂ (comap_valuation_subring_hom w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) Q) =
      MvPolynomial.aeval (residue_coordinates_1 w t ht) (Q.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have com_102 : w (MvPolynomial.aeval t (Q.map (w.comap f).valuationSubring.subtype)) = 1 := by
    rw [← hcoe]
    refine integral_dual_tangent_family_criterion.valuation_eq_one_of_residue_ne_zero_3 w _ fun h0 => ?_
    rw [hres] at h0
    have h1 := (algebraicIndependent_iff.1 h) _ h0
    have h2 := congrArg (fun p : MvPolynomial (Fin g) (ResidueField (w.comap f).valuationSubring) => p.coeff d) h1
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one, hd] at h2
    exact lt_irrefl _ h2
  have hcoeff : ∀ d', w.comap f (P.coeff d') = w.comap f c * w.comap f (Q.coeff d' : E) := fun d' => by
    rw [hPQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul] <;> rfl
  conv_lhs => rw [hPQ, map_mul, MvPolynomial.aeval_C, map_mul, com_102, mul_one]
  show w.comap f c = P.support.sup fun d => w.comap f (P.coeff d)
  refine le_antisymm (Finset.le_sup_of_le (b := d) ?_ ?_) (Finset.sup_le fun d' _ => ?_)
  · rw [MvPolynomial.mem_support_iff]
    intro h0
    have := hcoeff d
    rw [hd, mul_one, h0, map_zero] at this
    exact hc0 ((Valuation.zero_iff _).1 this.symm)
  · rw [hcoeff, hd, mul_one]
  · rw [hcoeff]
    exact mul_le_of_le_one_right zero_le (Q.coeff d').2

end relative_valuation_condition

open relative_valuation_condition in
public theorem relative_valuation_finiteness : relative_valuation_condition.intermediate_field_norm_bound := by
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' hT' hG
  letI := residue_field_algebra_1 s w hw.1
  letI := residue_field_comap_algebra w (b : E →+* Ω)
  have hAB : ∀ i, w (Fin.append (a ∘ T) (b ∘ T') i) ≤ 1 := valuation_generator_le_one_1 hG
  have hA : ∀ i, w ((a ∘ T) i) ≤ 1 := fun i => by simpa using hAB (Fin.castAdd g' i)
  have hB : ∀ i, w ((b ∘ T') i) ≤ 1 := fun i => hT'.frame.mem i
  have h_loc_1919 : IntegralValuationPresentation s.v w (b ∘ T') := fun P => by
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval T' b) P
    rw [AlgHom.comp_apply] at this
    rw [show MvPolynomial.aeval (b ∘ T') P = b (MvPolynomial.aeval T' P) from this.symm]
    exact hT'.pow_dvd_of_mem_sup_span P
  have hsum : AlgebraicIndependent (extension_carrier s)
      (Sum.elim (residue_coordinates_1 w (a ∘ T) hA) (residue_coordinates_1 w (b ∘ T') hB)) := by
    have := (integral_presentation_valuation_bound s w hw.1 _ hAB hG).comp (Sum.elim (Fin.castAdd g') (Fin.natAdd g))
      finSumFinEquiv.injective
    convert this using 1
    ext (i | j)
    · dsimp only [residue_coordinates_1, Sum.elim_inl, Function.comp_apply]
      congr 1; exact Subtype.ext (by simp)
    · dsimp only [residue_coordinates_1, Sum.elim_inr, Function.comp_apply]
      congr 1; exact Subtype.ext (by simp)
  set L₀ := IntermediateField.adjoin (extension_carrier s) (Set.range (residue_coordinates_1 w (b ∘ T') hB))
  have h_lt_952 : AlgebraicIndependent L₀ (residue_coordinates_1 w (a ∘ T) hA) :=
    IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 hsum).2
  have sep : ∀ r : (w.comap (b : E →+* Ω)).valuationSubring,
      IsIntegral L₀ (algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (ResidueField w.valuationSubring) (residue _ r)) := by
    intro r
    obtain ⟨q, hq, h0, h1⟩ := hT'.valuation_growth_of_transcendental r r.2
    have := integral_polynomial_valuation_bound s w hw.1 (b ∘ T') hB h_loc_1919 (x := (b : E →+* Ω) r) r.2 (q.map (b : E →+* Ω))
      (fun i => by
        rw [Polynomial.coeff_map]
        exact (Subfield.closure_le.2 (by
            rintro _ ⟨j, rfl⟩
            exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) :
          Subfield.closure (Set.range T') ≤
            (IntermediateField.adjoin base_field (Set.range (b ∘ T'))).toSubfield.comap (b : E →+* Ω)) (hq i).1)
      (fun i => by rw [Polynomial.coeff_map]; exact (hq i).2)
      (by rw [Polynomial.eval_map, Polynomial.eval₂_hom]; exact h0)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]; exact h1)
    rw [show algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring)
      (residue _ r) = residue _ (comap_valuation_subring_hom w (b : E →+* Ω) r) from ResidueField.map_residue _ _]
    exact this.isIntegral
  haveI : Algebra.IsAlgebraic L₀ (IntermediateField.adjoin L₀ (Set.range (algebraMap
      (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring)))) :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨r, rfl⟩ := residue_surjective y
      exact sep r)
  have hS := h_lt_952.extendScalars (IntermediateField.adjoin L₀ (Set.range (algebraMap
      (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
  have hκ : AlgebraicIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (residue_coordinates_1 w (a ∘ T) hA) := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    let φ := (algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
      (ResidueField w.valuationSubring)).codRestrict (IntermediateField.adjoin L₀ (Set.range (algebraMap
        (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
      fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩
    have hφ : (algebraMap (IntermediateField.adjoin L₀ (Set.range (algebraMap
        (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
        (ResidueField w.valuationSubring)).comp φ = algebraMap _ _ := RingHom.ext fun _ => rfl
    have h0 : MvPolynomial.aeval (residue_coordinates_1 w (a ∘ T) hA) (Q.map φ) = 0 := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hφ, ← MvPolynomial.aeval_def]; exact hQ
    exact MvPolynomial.map_injective φ φ.injective (by rw [(algebraicIndependent_iff.1 hS) _ h0, map_zero])
  exact valuation_eval_le_of_coordinates_le_one w (b : E →+* Ω) (a ∘ T) hA hκ

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
