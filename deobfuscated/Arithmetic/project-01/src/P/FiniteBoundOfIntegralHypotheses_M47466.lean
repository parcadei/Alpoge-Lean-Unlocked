module
public import P.RegularLevelLogBounds_M66351
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open IsLocalRing Polynomial w_arith.AbelianHeights_1.Dual LocalValuationUnits
open scoped NNReal

public theorem finite_bound_of_integral_hypotheses : WittHomogeneityHypotheses → number_field_ideal_principle → valuation_range_and_basis_condition → dedekind_number_field_condition_12 := by
  intro k h_loc_7162 h_loc_13832 _ K _ J _ s w relation_witness_compatible E M hco_100 hE h_le_7173 hM F _ _ g x₀ ζ hx₀ hζ h_loc_22117
  classical
  obtain ⟨com_102, T, hB, hG⟩ := h_loc_13832 K J s w relation_witness_compatible E M hco_100 hE h_le_7173 hM F g x₀ ζ hx₀ hζ h_loc_22117
  set v : Valuation F ℝ≥0 := w.comap ζ with h_arg_12360
  set u : Valuation K ℝ≥0 := v.comap (algebraMap K F) with h_arg_9824
  have hc : ∀ c, v (algebraMap K F c) = u c := fun _ => rfl
  have hwc : ∀ c, w (algebraMap base_field ℂ c) = s.v c := ((h_loc_7162 s J).2 w relation_witness_compatible hco_100).2.1
  have hu : ∀ c, u c = s.v (algebraMap K base_field c) := fun c => by
    rw [← hwc]
    exact congrArg w (RingHom.congr_fun hζ c)
  have hlt : v (s.p : F) < 1 := by
    rw [← map_natCast (algebraMap K F), hc, hu, map_natCast]
    exact s.lt
  have hfix : ∀ c, u c ≤ 1 → ∃ n : ℕ, 0 < n ∧ u (c ^ s.p ^ n - c) < 1 := fun c hc1 => by
    rw [hu] at hc1
    obtain ⟨n, hn, h⟩ := (k.dual_valuation_criterion s).2.1 _ hc1
    exact ⟨n, hn, by rwa [hu, map_sub, map_pow]⟩
  have hT : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact Finset.sup_le fun d _ => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  have := perfect_field_of_frobenius_periodic u v hc s.prime hlt hfix
  have := residue_field_char_p v s.prime hlt
  have hind := residue_independent_of_gauss_norm u v hc T hT hG
  have := residue_field_adjoin_eq u v hc T hT hB hG
  have denominator_mul_height_le_prod : IsTranscendenceBasis (regular_level_log_bounds u v hc) (residue_coordinates_1 v T hT) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have : Algebra.EssFiniteType (regular_level_log_bounds u v hc) (ResidueField v.valuationSubring) := by
    have : Algebra.EssFiniteType (regular_level_log_bounds u v hc)
        (IntermediateField.adjoin (regular_level_log_bounds u v hc) (Set.range (residue_coordinates_1 v T hT))) :=
      IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (residue_coordinates_1 v T hT), by simp⟩
    exact Algebra.EssFiniteType.comp (regular_level_log_bounds u v hc)
      (IntermediateField.adjoin (regular_level_log_bounds u v hc) (Set.range (residue_coordinates_1 v T hT))) _
  obtain ⟨S, hS, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (regular_level_log_bounds u v hc)
    (ResidueField v.valuationSubring)
  have hcard : Fintype.card S = g := by
    have := hS.lift_cardinalMk_eq denominator_mul_height_le_prod
    simpa using this
  let e : Fin g ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun i : Fin g => residue_surjective ((e i : S) : ResidueField v.valuationSubring)
  let T' : Fin g → F := fun i => (z i : F)
  have hT' : ∀ i, v (T' i) ≤ 1 := fun i => (z i).2
  have hres : residue_coordinates_1 v T' hT' = fun i => ((e i : S) : ResidueField v.valuationSubring) := funext hz
  have h_inj_21 : AlgebraicIndependent (regular_level_log_bounds u v hc) (residue_coordinates_1 v T' hT') := by
    rw [hres]
    exact hS.1.comp e e.injective
  have hG' := presentation_of_residue_independence u v hc T' hT' h_inj_21
  have hAI : AlgebraicIndependent K T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra eva_108
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 eva_108
    have h1 := hG' P
    rw [hP, map_zero] at h1
    have h2 := Finset.le_sup (f := fun d => u (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1] at h2
    exact hd ((Valuation.zero_iff u).1 (nonpos_iff_eq_zero.1 h2))
  have hB' : Dua_100 K T' := ((k.dual_intermediate_valuation_restriction K F g T).2.2 hB).2.1 T' hAI
  have hsub : Subfield.closure (Set.range T') ≤ (IntermediateField.adjoin K (Set.range T')).toSubfield :=
    Subfield.closure_le.2 (IntermediateField.subset_adjoin K _)
  refine ⟨T', hB', hG', fun x => ⟨?_, fun hx => ?_⟩⟩
  · obtain ⟨c, hcx⟩ := com_102 x
    exact ⟨algebraMap K F c, IntermediateField.algebraMap_mem _ c, hcx⟩
  obtain ⟨y, h_arg_14383⟩ : ∃ y, residue v.valuationSubring (⟨x, hx⟩ : v.valuationSubring) = y := ⟨_, rfl⟩
  let A : Subfield (ResidueField v.valuationSubring) := Subfield.closure (Set.range (residue_coordinates_1 v T' hT'))
  have : CharP A s.p := residue_subfield_char v s.prime hlt A
  let B : IntermediateField A (ResidueField v.valuationSubring) :=
    IntermediateField.adjoin A (Set.range (algebraMap (regular_level_log_bounds u v hc) (ResidueField v.valuationSubring)))
  have hAB : Algebra.IsSeparable A B := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn, hw⟩ := exists_frobenius_iterate_fixed u v hc hfix w w.2
    refine Polynomial.Separable.of_dvd (galois_poly_separable s.p (s.p ^ n) (dvd_pow_self _ hn.ne'))
      (minpoly.dvd A _ ?_)
    rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hw
  have hle : ∀ a ∈ IntermediateField.adjoin (regular_level_log_bounds u v hc) (S : Set (ResidueField v.valuationSubring)),
      a ∈ B := by
    intro a ha
    have ha' : a ∈ (IntermediateField.adjoin (regular_level_log_bounds u v hc)
      (S : Set (ResidueField v.valuationSubring))).toSubfield := ha
    rw [IntermediateField.adjoin_toSubfield] at ha'
    refine (Subfield.closure_le (t := B.toSubfield)).2 ?_ ha'
    rintro w (⟨u, rfl⟩ | hw)
    · exact IntermediateField.subset_adjoin A _ ⟨u, rfl⟩
    · have hw' : w = residue_coordinates_1 v T' hT' (e.symm ⟨w, hw⟩) := by
        rw [hres]
        simp
      rw [hw']
      exact B.algebraMap_mem ⟨_, Subfield.subset_closure ⟨_, rfl⟩⟩
  have hBK : Algebra.IsSeparable B (ResidueField v.valuationSubring) := ⟨fun w =>
    separable_of_scalar_extension ((algebraMap (IntermediateField.adjoin (regular_level_log_bounds u v hc)
      (S : Set (ResidueField v.valuationSubring))) (ResidueField v.valuationSubring)).codRestrict B
        fun a => hle a a.2) (fun _ => rfl) (Algebra.IsSeparable.isSeparable _ w)⟩
  have : Algebra.IsSeparable A (ResidueField v.valuationSubring) := Algebra.IsSeparable.trans A B _
  have hy : IsSeparable A y := Algebra.IsSeparable.isSeparable A y
  have hm0 : aeval y (minpoly A y) = 0 := minpoly.aeval A y
  have hm1 : aeval y (derivative (minpoly A y)) ≠ 0 := hy.aeval_derivative_ne_zero hm0
  choose ℓ h_le_4315 h_loc_7648 using fun i : ℕ => exists_residue_lift_in_closure v T' hT'
    ((minpoly A y).coeff i : ResidueField v.valuationSubring) ((minpoly A y).coeff i).2
  let map_mem_valuation_subring_of_mem : (v.valuationSubring)[X] := ∑ i ∈ (minpoly A y).support, monomial i (ℓ i)
  have h_loc_17360 : ∀ n, map_mem_valuation_subring_of_mem.coeff n = if n ∈ (minpoly A y).support then ℓ n else 0 := by
    intro n
    simp [map_mem_valuation_subring_of_mem, Polynomial.coeff_monomial]
  have h_loc_3965 : map_mem_valuation_subring_of_mem.map (residue v.valuationSubring) = (minpoly A y).map (algebraMap A _) := by
    ext n
    rw [coeff_map, coeff_map, h_loc_17360]
    split_ifs with h
    · exact h_loc_7648 n
    · rw [map_zero, Polynomial.notMem_support_iff.1 h, map_zero]
  have exi_115 : ∀ p : (v.valuationSubring)[X], residue v.valuationSubring (p.eval ⟨x, hx⟩) =
      (p.map (residue v.valuationSubring)).eval y := fun p => by
    rw [eval_map, ← h_arg_14383, eval₂_at_apply]
  have hcoe : ∀ p : (v.valuationSubring)[X], (p.map v.valuationSubring.subtype).eval x =
      ((p.eval ⟨x, hx⟩ : v.valuationSubring) : F) := fun p => by
    rw [eval_map]
    exact eval₂_at_apply v.valuationSubring.subtype (⟨x, hx⟩ : v.valuationSubring)
  refine ⟨map_mem_valuation_subring_of_mem.map v.valuationSubring.subtype, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_map, h_loc_17360]
    split_ifs
    · exact hsub (h_le_4315 i)
    · rw [map_zero]
      exact zero_mem _
  · rw [coeff_map]
    exact (map_mem_valuation_subring_of_mem.coeff i).2
  · rw [hcoe, ← LocalValuationUnits.residue_eq_zero_iff_val_lt_one, exi_115, h_loc_3965, eval_map_algebraMap]
    exact hm0
  · rw [derivative_map, hcoe]
    refine valuation_eq_one_of_residue_ne_zero_3 v _ ?_
    rw [exi_115, ← derivative_map, h_loc_3965, derivative_map, eval_map_algebraMap]
    exact hm1


end w_arith.AbelianHeights_1.RelativeForm_1
