module
public import P.WittCoordinateRelations_M53833
public import P.StalkClosedPointToApply_M09236

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.arithmetic_scheme_data
open Dual IsLocalRing Polynomial integral_dual_tangent_family_criterion
open scoped NNReal

abbrev extension_carrier (s : AbsoluteValueExtensionPoint) : Type := ResidueField s.v.valuationSubring

theorem extension_field_algebraically_closed (s : AbsoluteValueExtensionPoint) : IsAlgClosed (extension_carrier s) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, hPp, hPdeg, h_loc_542⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ residue_surjective p)) hp
  have hinj : Function.Injective (algebraMap s.v.valuationSubring base_field) := Subtype.val_injective
  have exists_weighted_homogeneous_monic_relation : (P.map (algebraMap s.v.valuationSubring base_field)).degree ≠ 0 := by
    refine (Polynomial.natDegree_pos_iff_degree_pos.1 ?_).ne'
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hPdeg]
    exact Irreducible.natDegree_pos hirr
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ exists_weighted_homogeneous_monic_relation
  have hint : IsIntegral s.v.valuationSubring r := ⟨P, h_loc_542, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue _ r', ?_⟩
  have h0 : P.eval r' = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hr
  rw [← hPp, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

theorem separable_of_simple_root {K Y : Type} [Field K] [Field Y] [Algebra K Y] (L : IntermediateField K Y)
    (p : Y[X]) (hp : ∀ i, p.coeff i ∈ L) {t : Y} (h0 : p.eval t = 0) (h1 : p.derivative.eval t ≠ 0) :
    IsSeparable L t := by
  obtain ⟨local_property_of_uniform_presentations, is_unit_of_matrix_base_change⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L Y) p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩)
  have h_ne_zero_1145 : local_property_of_uniform_presentations ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at is_unit_of_matrix_base_change
    rw [← is_unit_of_matrix_base_change] at h1
    simp at h1
  have h_loc_21108 : aeval t local_property_of_uniform_presentations = 0 := by rw [aeval_def, ← eval_map, is_unit_of_matrix_base_change, h0]
  have hint : IsIntegral L t := (isAlgebraic_iff_isIntegral).1 ⟨local_property_of_uniform_presentations, h_ne_zero_1145, h_loc_21108⟩
  obtain ⟨r, hr⟩ := minpoly.dvd L t h_loc_21108
  have hm0 : ((minpoly L t).map (algebraMap L Y)).eval t = 0 := by
    rw [eval_map, ← aeval_def, minpoly.aeval]
  have hd : ((minpoly L t).map (algebraMap L Y)).derivative.eval t ≠ 0 := by
    intro h
    apply h1
    rw [← is_unit_of_matrix_base_change, hr, Polynomial.map_mul, Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, h, hm0,
      zero_mul, zero_mul, add_zero]
  have eva_108 : (minpoly L t).derivative ≠ 0 := by
    intro h
    apply hd
    rw [Polynomial.derivative_map, h, Polynomial.map_zero, eval_zero]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 eva_108

section Valued
variable {X : Type} [Field X] [Algebra base_field X] (s : AbsoluteValueExtensionPoint) (v : Valuation X ℝ≥0)
  (hc : ∀ c, v (algebraMap base_field X c) = s.v c) {g : ℕ}

abbrev residue_field_algebra_1 : Algebra (extension_carrier s) (ResidueField v.valuationSubring) :=
  (ResidueField.map (polynomial_constant_hom s v hc)).toAlgebra

theorem residue_comp_eq (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    (h : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) ≤ 1) :
    letI := residue_field_algebra_1 s v hc
    residue v.valuationSubring ⟨_, h⟩ = MvPolynomial.aeval (residue_coordinates_1 v U hU) (P.map (residue _)) := by
  letI := residue_field_algebra_1 s v hc
  have he : (⟨_, h⟩ : v.valuationSubring) =
      MvPolynomial.eval₂ (polynomial_constant_hom s v hc) (fun i => (⟨U i, hU i⟩ : v.valuationSubring)) P :=
    Subtype.ext (coe_eval_valuation_subring s v hc U hU P).symm
  rw [he, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1

theorem valuation_aeval_eq_one_of_valuation_coeff_eq_one (U : Fin g → X) (hG : IntegralValuationPresentation s.v v U) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    {d} (hd : s.v (P.coeff d : base_field) = 1) : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) = 1 := by
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d' _ => ?_) (Finset.le_sup_of_le (b := d) ?_ ?_)
  · rw [MvPolynomial.coeff_map]; exact (P.coeff d').2
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show (P.coeff d : base_field) = s.v.valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact zero_ne_one hd
  · rw [MvPolynomial.coeff_map]; exact hd.ge

theorem exists_valuation_subring_polynomial_lift (U : Fin g → X) (hG : IntegralValuationPresentation s.v v U) (P : MvPolynomial (Fin g) base_field)
    (h : v (MvPolynomial.aeval U P) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, P = P'.map s.v.valuationSubring.subtype := by
  have hmem : P ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [hG] at h
    exact (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd).trans h
  obtain ⟨P', hP'⟩ := hmem
  exact ⟨P', hP'.symm⟩

theorem residue_of_mem_adjoin (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : IntegralValuationPresentation s.v v U) {y : X}
    (hy : y ∈ IntermediateField.adjoin base_field (Set.range U)) (hy1 : v y ≤ 1) :
    letI := residue_field_algebra_1 s v hc
    residue v.valuationSubring ⟨y, hy1⟩ ∈
      IntermediateField.adjoin (extension_carrier s) (Set.range (residue_coordinates_1 v U hU)) := by
  letI := residue_field_algebra_1 s v hc
  set L := IntermediateField.adjoin (extension_carrier s) (Set.range (residue_coordinates_1 v U hU))
  have exists_mvpolynomial_of_bivariate : ∀ (P : MvPolynomial (Fin g) s.v.valuationSubring) h,
      residue v.valuationSubring ⟨MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype), h⟩ ∈ L := by
    intro P h
    rw [residue_comp_eq s v hc U hU P h]
    refine IntermediateField.algebra_adjoin_le_adjoin _ _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  by_cases hQ : Q = 0
  · have : (⟨_, hy1⟩ : v.valuationSubring) = 0 := Subtype.ext (by simp [hQ])
    rw [this, map_zero]
    exact zero_mem L
  obtain ⟨c, Q', hc0, h_loc_969, d, hd⟩ := weighted_valuation_extension.exists_common_valuation_denominator_1 s.v Q hQ
  have h_loc_3705 := valuation_aeval_eq_one_of_valuation_coeff_eq_one s v U hG Q' hd
  have h_loc_16318 : MvPolynomial.aeval U Q = algebraMap base_field X c * MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype) := by
    rw [h_loc_969, map_mul, MvPolynomial.aeval_C]
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have h_loc_18077 : v (MvPolynomial.aeval U Q) = s.v c := by rw [h_loc_16318, map_mul, h_loc_3705, mul_one, hc]
  have h_ne_zero_983 : MvPolynomial.aeval U Q ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_loc_18077; exact hvc.ne' h_loc_18077.symm
  have hP1 : v (MvPolynomial.aeval U (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
    have hy' : v (MvPolynomial.aeval U P) ≤ s.v c := by
      have h2 : v (MvPolynomial.aeval U P / MvPolynomial.aeval U Q) ≤ 1 := hy1
      rw [map_div₀, h_loc_18077, div_le_one hvc] at h2
      exact h2
    rw [map_mul, MvPolynomial.aeval_C, map_mul, hc, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 hy'
  obtain ⟨P', h_loc_18133⟩ := exists_valuation_subring_polynomial_lift s v U hG _ hP1
  have h_loc_21733 : MvPolynomial.aeval U P = algebraMap base_field X c * MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype) := by
    rw [← h_loc_18133, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have h_loc_1941 : algebraMap base_field X c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have h_mem_1051 : v (MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype)) ≤ 1 := by
    rw [← h_loc_18133]; exact hP1
  have h_le_5294 : v (MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype)) ≤ 1 := h_loc_3705.le
  have hmul : (⟨_, hy1⟩ : v.valuationSubring) * ⟨_, h_le_5294⟩ = ⟨_, h_mem_1051⟩ := by
    apply Subtype.ext
    change MvPolynomial.aeval U P / MvPolynomial.aeval U Q * _ = _
    rw [h_loc_21733, h_loc_16318, mul_div_mul_left _ _ h_loc_1941, div_mul_cancel₀]
    intro h0
    rw [h0, map_zero] at h_loc_3705
    exact zero_ne_one h_loc_3705
  have hres := congrArg (residue v.valuationSubring) hmul
  rw [map_mul] at hres
  have eva_108 : residue v.valuationSubring ⟨_, h_le_5294⟩ ≠ 0 := by
    rw [Ne, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one]
    exact fun h => (lt_irrefl _ (h_loc_3705 ▸ h))
  rw [← eq_div_iff eva_108] at hres
  rw [hres]
  exact div_mem (exists_mvpolynomial_of_bivariate P' h_mem_1051) (exists_mvpolynomial_of_bivariate Q' h_le_5294)

theorem integral_polynomial_valuation_bound (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : IntegralValuationPresentation s.v v U) {x : X}
    (hx : v x ≤ 1) (q : X[X]) (hq : ∀ i, q.coeff i ∈ IntermediateField.adjoin base_field (Set.range U))
    (tangent_size_one_of_height_axioms : ∀ i, v (q.coeff i) ≤ 1) (h0 : v (q.eval x) < 1) (h1 : v (q.derivative.eval x) = 1) :
    letI := residue_field_algebra_1 s v hc
    IsSeparable (IntermediateField.adjoin (extension_carrier s) (Set.range (residue_coordinates_1 v U hU)))
      (residue v.valuationSubring ⟨x, hx⟩) := by
  letI := residue_field_algebra_1 s v hc
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap v.valuationSubring X) q).2
      fun n => ⟨⟨q.coeff n, tangent_size_one_of_height_axioms n⟩, rfl⟩)
  have exi_115 : ∀ (p : v.valuationSubring[X]) (z : v.valuationSubring),
      ((p.eval z : v.valuationSubring) : X) = (p.map (algebraMap v.valuationSubring X)).eval (z : X) := by
    intro p z
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (algebraMap v.valuationSubring X) z).symm
  refine separable_of_simple_root _ (q'.map (residue _)) (fun i => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    have h_loc_16179 : ((q'.coeff i : v.valuationSubring) : X) = q.coeff i := by
      rw [← hq', Polynomial.coeff_map]; rfl
    have : q'.coeff i = ⟨q.coeff i, tangent_size_one_of_height_axioms i⟩ := Subtype.ext h_loc_16179
    rw [this]
    exact residue_of_mem_adjoin s v hc U hU hG (hq i) (tangent_size_one_of_height_axioms i)
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one, exi_115, hq']
    exact h0
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, Ne, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one, exi_115,
      ← Polynomial.derivative_map, hq', h1]
    exact lt_irrefl _

end Valued

section Embedding
variable {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}

def comap_valuation_subring_hom : (w.comap f).valuationSubring →+* w.valuationSubring :=
  (f.comp (w.comap f).valuationSubring.subtype).codRestrict w.valuationSubring fun a => a.2

theorem coe_valuation_subring_map (a : (w.comap f).valuationSubring) : ((comap_valuation_subring_hom w f a : w.valuationSubring) : Ω) = f a := rfl

instance : IsLocalHom (comap_valuation_subring_hom w f) :=
  ⟨fun a ha => (integral_dual_tangent_family_criterion.is_unit_iff_finite_place_eq_one (w.comap f) a).2 ((integral_dual_tangent_family_criterion.is_unit_iff_finite_place_eq_one w _).1 ha)⟩

abbrev residue_field_comap_algebra : Algebra (ResidueField (w.comap f).valuationSubring) (ResidueField w.valuationSubring) :=
  (ResidueField.map (comap_valuation_subring_hom w f)).toAlgebra

theorem integral_tuple_valuation_condition (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := f.toAlgebra; IntegralValuationPresentation (w.comap f) w t) :
    letI := residue_field_comap_algebra w f
    AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (residue_coordinates_1 w t ht) := by
  letI := residue_field_comap_algebra w f
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra eva_108
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 eva_108
  rw [MvPolynomial.coeff_map, Ne, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one, not_lt] at hd
  have hcoe : ((MvPolynomial.eval₂ (comap_valuation_subring_hom w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P :
      w.valuationSubring) : Ω) =
        (letI := f.toAlgebra; MvPolynomial.aeval t (P.map (w.comap f).valuationSubring.subtype)) := by
    letI := f.toAlgebra
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (comap_valuation_subring_hom w f) _ P
  have hres : residue _ (MvPolynomial.eval₂ (comap_valuation_subring_hom w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P) =
      MvPolynomial.aeval (residue_coordinates_1 w t ht) (P.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  rw [← hres, integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one, hcoe] at hQ
  letI := f.toAlgebra
  rw [h] at hQ
  refine absurd hQ (not_lt.2 (le_trans hd (Finset.le_sup_of_le (b := d) ?_ ?_)))
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show ((P.coeff d : (w.comap f).valuationSubring) : E) =
      (w.comap f).valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact absurd hd (by simp)
  · rw [MvPolynomial.coeff_map]
    rfl

end Embedding

section Free
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra base_field F] [Algebra base_field E] [Algebra base_field Ω]
  (s : AbsoluteValueExtensionPoint) (w : Valuation Ω ℝ≥0) (a : F →ₐ[base_field] Ω) (b : E →ₐ[base_field] Ω)

theorem valuation_map_base_field (hW : valuation_compatible s w) (c : base_field) : map_of_equiv_add_smul w a (algebraMap base_field F c) = s.v c := by
  show w (a (algebraMap base_field F c)) = _
  rw [a.commutes, hW.1]

theorem valuation_basis_le_one {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → base_field, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) (i : Fin n) :
    map_of_equiv_add_smul w a (x i) ≤ 1 := by
  have h := hx (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : base_field) : Fin n → base_field) j • x j = x i := by simp [Pi.single_apply]
  rw [hs] at h
  show w (a (x i)) ≤ 1
  rw [h]
  exact Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [hj]

theorem residue_independence_of_isometry (hW : valuation_compatible s w) {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → base_field, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i))
    (h1 : ∀ i, map_of_equiv_add_smul w a (x i) ≤ 1) :
    letI := residue_field_algebra_1 s (map_of_equiv_add_smul w a) (valuation_map_base_field s w a hW)
    LinearIndependent (extension_carrier s) (residue_coordinates_1 (map_of_equiv_add_smul w a) x h1) := by
  letI := residue_field_algebra_1 s (map_of_equiv_add_smul w a) (valuation_map_base_field s w a hW)
  rw [Fintype.linearIndependent_iff]
  intro γ hγ i
  choose c hc using fun j => residue_surjective (γ j)
  have hsum : residue (map_of_equiv_add_smul w a).valuationSubring
      (∑ j, polynomial_constant_hom s (map_of_equiv_add_smul w a) (valuation_map_base_field s w a hW) (c j) * ⟨x j, h1 j⟩) = 0 := by
    rw [map_sum, ← hγ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Algebra.smul_def, ← hc j, RingHom.algebraMap_toAlgebra, ResidueField.map_residue]
  rw [integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one] at hsum
  have hcoe : ((∑ j, polynomial_constant_hom s (map_of_equiv_add_smul w a) (valuation_map_base_field s w a hW) (c j) * ⟨x j, h1 j⟩ :
      (map_of_equiv_add_smul w a).valuationSubring) : F) = ∑ j, (c j : base_field) • x j := by
    rw [AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  rw [hcoe] at hsum
  have hlt : Finset.univ.sup (fun j => s.v (c j : base_field)) < 1 := (hx fun j => (c j : base_field)) ▸ hsum
  rw [← hc i]
  exact (integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one s.v (c i)).2
    (lt_of_le_of_lt (Finset.le_sup (f := fun j => s.v (c j : base_field)) (Finset.mem_univ i)) hlt)

theorem isometry_of_residue_independence (hW : valuation_compatible s w) {n : ℕ} (x : Fin n → F) (h1 : ∀ i, w (a (x i)) ≤ 1)
    (H : letI := residue_field_comap_algebra w (b : E →+* Ω)
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (residue_coordinates_1 w (fun i => a (x i)) h1))
    (e : Fin n → E) : w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i)) := by
  letI := residue_field_comap_algebra w (b : E →+* Ω)
  set M := Finset.univ.sup fun i => w (b (e i)) with hM
  by_cases first_period_eq : M = 0
  · have he : ∀ i, b (e i) = 0 := fun i => by
      have h := Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i)
      simp only [← hM, first_period_eq, nonpos_iff_eq_zero, Valuation.zero_iff] at h
      exact h
    simp [he, first_period_eq]
  have eva_108 : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact first_period_eq (by simp [hM, h])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ eva_108 fun i => w (b (e i))
  obtain ⟨c, hc⟩ := hW.2 (b (e j))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, ← hj] at hc
    exact first_period_eq hc
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have h_loc_10337 : M = s.v c := hj.trans hc
  set e' : Fin n → E := fun i => algebraMap base_field E c⁻¹ * e i with lie_bracket_eq_zero_of_ne
  have h_loc_18397 : ∀ i, b (e' i) = algebraMap base_field Ω c⁻¹ * b (e i) := fun i => by rw [lie_bracket_eq_zero_of_ne, map_mul, b.commutes]
  have h_loc_21736 : ∀ i, w.comap (b : E →+* Ω) (e' i) ≤ 1 := fun i => by
    show w (b (e' i)) ≤ 1
    rw [h_loc_18397, map_mul, hW.1, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 (h_loc_10337 ▸ Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i))
  have hj1 : w (b (e' j)) = 1 := by rw [h_loc_18397, map_mul, hW.1, map_inv₀, hc, inv_mul_cancel₀ hvc.ne']
  have hle : w (∑ i, a (x i) * b (e' i)) ≤ 1 :=
    w.map_sum_le fun i _ => by rw [map_mul]; exact mul_le_one' (h1 i) (h_loc_21736 i)
  have has_independent_restrictions : ¬ w (∑ i, a (x i) * b (e' i)) < 1 := by
    intro hlt
    have h0 : residue w.valuationSubring ⟨_, hle⟩ = 0 := (integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one w _).2 hlt
    have hsum : (⟨_, hle⟩ : w.valuationSubring) =
        ∑ i, comap_valuation_subring_hom w (b : E →+* Ω) ⟨e' i, h_loc_21736 i⟩ * ⟨a (x i), h1 i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      show (∑ i, a (x i) * b (e' i)) = _
      exact Finset.sum_congr rfl fun i _ => mul_comm (a (x i)) (b (e' i))
    rw [hsum, map_sum] at h0
    have h2 := Fintype.linearIndependent_iff.1 H (fun i => residue _ ⟨e' i, h_loc_21736 i⟩)
      (Eq.trans (Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ResidueField.map_residue, map_mul]) h0) j
    rw [integral_dual_tangent_family_criterion.residue_eq_zero_iff_val_lt_one] at h2
    exact lt_irrefl _ (hj1 ▸ h2)
  have hcc : algebraMap base_field Ω c * algebraMap base_field Ω c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hsum : ∑ i, a (x i) * b (e i) = algebraMap base_field Ω c * ∑ i, a (x i) * b (e' i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_loc_18397]
    linear_combination -(a (x i) * b (e i)) * hcc
  rw [hsum, map_mul, hW.1, le_antisymm hle (not_lt.1 has_independent_restrictions), mul_one, h_loc_10337]

theorem valuation_condition_of_integral_tests (hW : valuation_compatible s w)
    (H : ∀ (n : ℕ) (x : Fin n → F) (h1 : ∀ i, map_of_equiv_add_smul w a (x i) ≤ 1),
      (letI := residue_field_algebra_1 s (map_of_equiv_add_smul w a) (valuation_map_base_field s w a hW);
        LinearIndependent (extension_carrier s) (residue_coordinates_1 (map_of_equiv_add_smul w a) x h1)) →
      letI := residue_field_comap_algebra w (b : E →+* Ω);
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (residue_coordinates_1 w (fun i => a (x i)) h1)) :
    IndependentTriple s w a b := by
  intro n x hx e
  have h1 := valuation_basis_le_one s w a x hx
  exact isometry_of_residue_independence s w a b hW x h1
    (H n x h1 (residue_independence_of_isometry s w a hW x hx h1)) e

end Free

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.arithmetic_scheme_data
