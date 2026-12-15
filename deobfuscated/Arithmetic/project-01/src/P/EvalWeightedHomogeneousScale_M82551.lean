module
public import P.WittCoordinateRelations_M53833

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.valuation_lift_with_prescribed_residue
open Dual Polynomial
open scoped NNReal

private lemma is_unit_iff_valuation_eq_one {K : Type*} [Field K] (w : Valuation K ℝ≥0)
    (a : w.valuationSubring) : IsUnit a ↔ w a = 1 := by
  have ha : w a ≤ 1 := a.2
  constructor
  · rintro ha'
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    have hK : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : w.valuationSubring => (x : K)) hb
      simpa using this
    have hb1 : w b ≤ 1 := b.2
    by_contra eva_108
    have hlt := mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ha eva_108) hb1
    rw [← map_mul, hK, map_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have eva_108 : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    let b : w.valuationSubring := ⟨(a : K)⁻¹, by
      show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ eva_108])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma residue_eq_zero_iff_valuation_lt_one {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    is_unit_iff_valuation_eq_one]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma residue_ne_zero_iff_valuation_one {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, residue_eq_zero_iff_valuation_lt_one]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma exists_multiset_linear_factorization {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : q.Monic) : ∃ s : Multiset A, q = (s.map fun a => X - C a).prod := by
  classical
  set p := q.map (algebraMap A K) with hp
  have pm : p.Monic := hq.map _
  have hroots : ∀ α ∈ p.roots, ∃ a : A, algebraMap A K a = α := by
    intro α hα
    have hint : IsIntegral A α :=
      ⟨q, hq, by rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots pm.ne_zero).1 hα⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hint
  let lift : K → A := fun α => if h : ∃ a : A, algebraMap A K a = α then h.choose else 0
  obtain ⟨coordinate_row_pairing, hs⟩ : ∃ coordinate_row_pairing : Multiset A, coordinate_row_pairing.map (algebraMap A K) = p.roots := by
    refine ⟨p.roots.map lift, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, lift, dif_pos (hroots α hα), id]
    exact (hroots α hα).choose_spec
  refine ⟨coordinate_row_pairing, Polynomial.map_injective (algebraMap A K) (fun a b h => Subtype.ext h) ?_⟩
  calc q.map (algebraMap A K) = (p.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := by
        rw [← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp

private lemma exists_root_lifting_residue {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := exists_multiset_linear_factorization A _ hm
  have key : ∀ x, (C ((u⁻¹ : Aˣ) : A) * q).eval x = (s.map fun a => x - a).prod := by
    intro x
    rw [hs, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have h0 : IsLocalRing.residue A ((s.map fun a => e - a).prod) = 0 := by
    rw [← key, eval_mul, eval_C, map_mul, he, mul_zero]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h0
  obtain ⟨a, ha, hae⟩ := h0
  refine ⟨a, ?_, ?_⟩
  · have h := key a
    rw [eval_mul, eval_C, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)] at h
    exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  · simp only [Function.comp_apply, map_sub] at hae
    exact (sub_eq_zero.1 hae).symm

variable {F Ω : Type} [Field F] [Field Ω] [Algebra base_field F] [Algebra base_field Ω] {g : ℕ} {s : AbsoluteValueExtensionPoint}
  {v : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0} {ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring}
  {T : Fin g → F} {t : Fin g → Ω}

private structure CompatibleResidueCoordinates (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (w : Valuation Ω ℝ≥0)
    (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring) (T : Fin g → F) (t : Fin g → Ω) :
    Prop where
  valuation_restricts : ∀ c, v (algebraMap base_field F c) = s.v c
  ambient_valuation_restricts : ∀ c, w (algebraMap base_field Ω c) = s.v c
  source_valuation_le_one : ∀ i, v (T i) ≤ 1
  target_valuation_le_one : ∀ i, w (t i) ≤ 1
  res_const : ∀ c h h', ι ⟨algebraMap base_field F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap base_field Ω c, h'⟩
  coord_map_eq_residue : ∀ i h h', ι ⟨T i, h⟩ = IsLocalRing.residue _ ⟨t i, h'⟩
  zero_iff : ∀ x, ι x = 0 ↔ v x < 1
  pow_dvd_of_mem_sup_span : IntegralValuationPresentation s.v v T

private lemma exists_common_number_field (P : MvPolynomial (Fin g) base_field) (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, MvPolynomial.map s.v.valuationSubring.subtype P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, (Valuation.mem_valuationSubring_iff _ _).2 (hP d)⟩,
    ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

private lemma CompatibleResidueCoordinates.finite_monomial_family_bound (D : CompatibleResidueCoordinates s v w ι T t) (P : MvPolynomial (Fin g) base_field)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨P', rfl⟩ := exists_common_number_field P hP
  let φv : s.v.valuationSubring →+* v.valuationSubring := (algebraMap base_field F).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.valuation_restricts]; exact hc
  let h_loc_17696 : s.v.valuationSubring →+* w.valuationSubring := (algebraMap base_field Ω).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.ambient_valuation_restricts]; exact hc
  let lift_residue_array : Fin g → v.valuationSubring := fun i => ⟨T i, D.source_valuation_le_one i⟩
  let exists_ring_maps_with_nilpotent_images : Fin g → w.valuationSubring := fun i => ⟨t i, D.target_valuation_le_one i⟩
  have eT : ((MvPolynomial.eval₂ φv lift_residue_array P' : v.valuationSubring) : F) =
      MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype φv lift_residue_array P'
  have exists_unique_adic_variable_lift : ((MvPolynomial.eval₂ h_loc_17696 exists_ring_maps_with_nilpotent_images P' : w.valuationSubring) : Ω) =
      MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype h_loc_17696 exists_ring_maps_with_nilpotent_images P'
  have wed_100 : MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ v.valuationSubring :=
    eT ▸ (MvPolynomial.eval₂ φv lift_residue_array P').2
  have hw : MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ w.valuationSubring :=
    exists_unique_adic_variable_lift ▸ (MvPolynomial.eval₂ h_loc_17696 exists_ring_maps_with_nilpotent_images P').2
  refine ⟨wed_100, hw, ?_⟩
  have kronecker_mul_vec_apply_1 : (⟨_, wed_100⟩ : v.valuationSubring) = MvPolynomial.eval₂ φv lift_residue_array P' := Subtype.ext eT.symm
  have kw : (⟨_, hw⟩ : w.valuationSubring) = MvPolynomial.eval₂ h_loc_17696 exists_ring_maps_with_nilpotent_images P' := Subtype.ext exists_unique_adic_variable_lift.symm
  rw [kronecker_mul_vec_apply_1, kw, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => D.res_const c.1 _ _
  · funext i
    exact D.coord_map_eq_residue i _ _

private lemma CompatibleResidueCoordinates.exists_adjoin_coeffs_of_valuation_cover (D : CompatibleResidueCoordinates s v w ι T t) (P : MvPolynomial (Fin g) base_field)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) (h1 : v (MvPolynomial.aeval T P) = 1) :
    w (MvPolynomial.aeval t P) = 1 ∧
      ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨h, h', e⟩ := D.finite_monomial_family_bound P hP
  refine ⟨?_, h, h', e⟩
  have eva_108 : ι ⟨_, h⟩ ≠ 0 := fun h0 => (ne_of_lt ((D.zero_iff _).1 h0)) h1
  rw [e] at eva_108
  exact (residue_ne_zero_iff_valuation_one w _).1 eva_108

private lemma eval_weighted_homogeneous_scale (hG : IntegralValuationPresentation s.v v T) (P : MvPolynomial (Fin g) base_field) (hP : P ≠ 0) :
    ∃ c : base_field, c ≠ 0 ∧ (∀ d, s.v ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have aev_102 : s.v (P.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ d, s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d) ≤ 1 := by
    intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 aev_102), mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, mul_zero]
      exact zero_le_one
  refine ⟨P.coeff d₀, hc, co_mul_vec_eq_map_of_real_mul_vec, ?_⟩
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d _ => co_mul_vec_eq_map_of_real_mul_vec d) ?_
  have h1 : (MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀ = 1 := by
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
  have hm : d₀ ∈ (MvPolynomial.C (P.coeff d₀)⁻¹ * P).support := by
    rw [MvPolynomial.mem_support_iff, h1]
    exact one_ne_zero
  calc (1 : ℝ≥0) = s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀) := by rw [h1, map_one]
    _ ≤ _ := Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d)) hm

private lemma exp_bound_of_scale_separation (hG : IntegralValuationPresentation s.v v T) (P : MvPolynomial (Fin g) base_field) (hP : v (MvPolynomial.aeval T P) ≤ 1)
    (d) : s.v (P.coeff d) ≤ 1 := by
  classical
  by_cases hd : d ∈ P.support
  · rw [hG] at hP
    exact le_trans (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd) hP
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le_one

private lemma CompatibleResidueCoordinates.exists_valuation_extension_adjoin (D : CompatibleResidueCoordinates s v w ι T t) (p q : MvPolynomial (Fin g) base_field) (hq : q ≠ 0) {x : F} {z : Ω}
    (hx : x * MvPolynomial.aeval T q = MvPolynomial.aeval T p) (hxv : v x ≤ 1)
    (hz : z * MvPolynomial.aeval t q = MvPolynomial.aeval t p) :
    w z ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨z, h'⟩ := by
  obtain ⟨c, -, tangent_size_one_of_height_axioms, hv1⟩ := eval_weighted_homogeneous_scale D.pow_dvd_of_mem_sup_span q hq
  have hx1 : x * MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hx]
    ring
  have coordinate_height_bound_one : z * MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hz]
    ring
  have hp1 : ∀ d, s.v ((MvPolynomial.C c⁻¹ * p).coeff d) ≤ 1 :=
    exp_bound_of_scale_separation D.pow_dvd_of_mem_sup_span _ (by rw [← hx1, map_mul, hv1, mul_one]; exact hxv)
  obtain ⟨hw1, hqv, hqw, eq⟩ := D.exists_adjoin_coeffs_of_valuation_cover _ tangent_size_one_of_height_axioms hv1
  obtain ⟨h_loc_17970, hlo_148, f670928⟩ := D.finite_monomial_family_bound _ hp1
  have hzw : w z ≤ 1 := by
    have h := congrArg w coordinate_height_bound_one
    rw [map_mul, hw1, mul_one] at h
    rw [h]
    exact (Valuation.mem_valuationSubring_iff _ _).1 hlo_148
  refine ⟨hzw, fun h h' => ?_⟩
  have ev : (⟨x, h⟩ : v.valuationSubring) * ⟨_, hqv⟩ = ⟨_, h_loc_17970⟩ := Subtype.ext hx1
  have weighted_idempotent_presentation : (⟨z, h'⟩ : w.valuationSubring) * ⟨_, hqw⟩ = ⟨_, hlo_148⟩ := Subtype.ext coordinate_height_bound_one
  have eva_108 : IsLocalRing.residue _ (⟨_, hqw⟩ : w.valuationSubring) ≠ 0 := (residue_ne_zero_iff_valuation_one w _).2 hw1
  apply mul_right_cancel₀ eva_108
  calc ι ⟨x, h⟩ * IsLocalRing.residue _ ⟨_, hqw⟩ = ι (⟨x, h⟩ * ⟨_, hqv⟩) := by rw [map_mul ι, eq]
    _ = IsLocalRing.residue _ (⟨z, h'⟩ * ⟨_, hqw⟩) := by rw [ev, f670928, weighted_idempotent_presentation]
    _ = _ := map_mul _ _ _

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.valuation_lift_with_prescribed_residue

namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual Polynomial valuation_lift_with_prescribed_residue
open scoped NNReal

public theorem intermediate_valued_ring_condition : ring_polynomial_condition := by
  intro _ h_loc_3017 projective_scalar_extension F _ _ s v g Ω _ _ _ w ι ⟨T, hch⟩ hw h_loc_22390 h_loc_21181
  have hT : ∀ i, v (T i) ≤ 1 := hch.frame.mem
  have hind : AlgebraicIndependent base_field T := hch.frame.basis.1
  have hvw : valuation_compatible s v := (projective_scalar_extension F s v).1 hch.place
  choose t' ht' using fun i => IsLocalRing.residue_surjective (ι ⟨T i, hT i⟩)
  let t : Fin g → Ω := fun i => (t' i : Ω)
  have D : CompatibleResidueCoordinates s v w ι T t :=
    { valuation_restricts := hch.place.const
      ambient_valuation_restricts := hw.1
      source_valuation_le_one := hT
      target_valuation_le_one := fun i => (t' i).2
      res_const := h_loc_21181
      coord_map_eq_residue := fun i _ _ => (ht' i).symm
      zero_iff := h_loc_22390
      pow_dvd_of_mem_sup_span := hch.pow_dvd_of_mem_sup_span }
  have h_loc_23521 : AlgebraicIndependent base_field t := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP0
    by_contra hP
    obtain ⟨c, -, co_mul_vec_eq_map_of_real_mul_vec, hv1⟩ := eval_weighted_homogeneous_scale D.pow_dvd_of_mem_sup_span P hP
    have h := (D.exists_adjoin_coeffs_of_valuation_cover _ co_mul_vec_eq_map_of_real_mul_vec hv1).1
    rw [map_mul, MvPolynomial.aeval_C, hP0, mul_zero, map_zero] at h
    exact zero_ne_one h
  have h_inj_39 := algebraicIndependent_iff_injective_aeval.1 hind
  have h_inj_117 := algebraicIndependent_iff_injective_aeval.1 h_loc_23521
  set K := IntermediateField.adjoin base_field (Set.range T)
  let a₀ : K →ₐ[base_field] Ω :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin g) base_field)) h_inj_117).comp hind.reprField
  have hK : ∀ k : K, v (k : F) ≤ 1 →
      w (a₀ k) ≤ 1 ∧ ∀ h h', ι ⟨(k : F), h⟩ = IsLocalRing.residue _ ⟨a₀ k, h'⟩ := by
    intro k hk
    obtain ⟨p, q, hq, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) base_field) (hind.reprField k)
    have tan_101 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have h_loc_4649 : (k : F) = MvPolynomial.aeval T p / MvPolynomial.aeval T q := by
      have hk' : k = hind.aevalEquivField (hind.reprField k) := (hind.aevalEquivField.apply_symm_apply k).symm
      rw [hk', AlgebraicIndependent.aevalEquivField_apply_coe, ← hf, map_div₀]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    have h_loc_16285 : a₀ k = MvPolynomial.aeval t p / MvPolynomial.aeval t q := by
      show IsFractionRing.liftAlgHom h_inj_117 (hind.reprField k) = _
      rw [← hf, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    refine D.exists_valuation_extension_adjoin p q tan_101 ?_ hk ?_
    · rw [h_loc_4649]
      exact div_mul_cancel₀ _ fun h => tan_101 (h_inj_39 (h.trans (map_zero _).symm))
    · rw [h_loc_16285]
      exact div_mul_cancel₀ _ fun h => tan_101 (h_inj_117 (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hch.etale
  obtain ⟨h_loc_2761, h_loc_23865, h_arg_7513, -⟩ := id hy
  have hqm : (minpoly K y).Monic := minpoly.monic h_loc_2761
  have h_loc_10252 : (minpoly K y).map (algebraMap K F) ∈ Polynomial.lifts (algebraMap v.valuationSubring F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (h_arg_7513 n)⟩, rfl⟩
  obtain ⟨add_le_pow_add_succ, hlo_100, -, h_arg_9285⟩ := Polynomial.lifts_and_natDegree_eq_and_monic h_loc_10252 (hqm.map _)
  have h_loc_15048 : v y ≤ 1 := by
    have hint : IsIntegral v.valuationSubring y := ⟨add_le_pow_add_succ, h_arg_9285, by
      rw [← Polynomial.eval_map, hlo_100, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
    obtain ⟨shi_101, hyA⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hyA]
    exact shi_101.2
  let integer_constraint_entry : v.valuationSubring := ⟨y, h_loc_15048⟩
  have h_loc_164 : add_le_pow_add_succ.eval integer_constraint_entry = 0 := by
    apply Subtype.ext
    change algebraMap v.valuationSubring F (add_le_pow_add_succ.eval integer_constraint_entry) = 0
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hlo_100, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval K y
  have hle_127 : (minpoly K y).map (a₀ : K →+* Ω) ∈ Polynomial.lifts (algebraMap w.valuationSubring Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (h_arg_7513 n)).1⟩, rfl⟩
  obtain ⟨bounded_field_elements_2, h_loc_7348, -, h_arg_792⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hle_127 (hqm.map _)
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (ι integer_constraint_entry)
  have h_loc_16179 : bounded_field_elements_2.map (IsLocalRing.residue w.valuationSubring) = add_le_pow_add_succ.map ι := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have h1 := congrArg (fun p => p.coeff n) h_loc_7348
    have h2 := congrArg (fun p => p.coeff n) hlo_100
    simp only [Polynomial.coeff_map] at h1 h2
    have e1 : bounded_field_elements_2.coeff n = ⟨a₀ ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (h_arg_7513 n)).1⟩ := Subtype.ext h1
    have e2 : add_le_pow_add_succ.coeff n = ⟨algebraMap K F ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (h_arg_7513 n)⟩ := Subtype.ext h2
    rw [e1, e2]
    exact ((hK _ (h_arg_7513 n)).2 _ _).symm
  have scaled_root_bound : IsLocalRing.residue _ (bounded_field_elements_2.eval e) = 0 := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_loc_16179, he, Polynomial.eval_map, Polynomial.eval₂_hom, h_loc_164,
      map_zero]
  obtain ⟨z, h_loc_8439, hzr⟩ :=
    exists_root_lifting_residue w.valuationSubring bounded_field_elements_2 (by rw [h_arg_792.leadingCoeff]; exact isUnit_one) e scaled_root_bound
  have h_loc_10396 : (minpoly K y).eval₂ (a₀ : K →+* Ω) (z : Ω) = 0 := by
    rw [← Polynomial.eval_map, ← h_loc_7348, Polynomial.eval_map]
    change bounded_field_elements_2.eval₂ (algebraMap w.valuationSubring Ω) (algebraMap w.valuationSubring Ω z) = 0
    rw [Polynomial.eval₂_hom, h_loc_8439, map_zero]
  letI : Algebra K Ω := (a₀ : K →+* Ω).toAlgebra
  let pb := IntermediateField.adjoin.powerBasis h_loc_2761
  have hgen : Polynomial.aeval (z : Ω) (minpoly K pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Polynomial.aeval_def]
    exact h_loc_10396
  let upper_half_plane_twist : F ≃ₐ[K] IntermediateField.adjoin K {y} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq h_loc_23865.symm)
  let bind_map_algebra_map : F →ₐ[K] Ω := (pb.lift _ hgen).comp upper_half_plane_twist.toAlgHom
  have h_le_7069 : ∀ k : K, bind_map_algebra_map (algebraMap K F k) = a₀ k := fun k => bind_map_algebra_map.commutes k
  have hby : bind_map_algebra_map y = z := by
    have h : upper_half_plane_twist y = pb.gen := by
      apply Subtype.ext
      simp [upper_half_plane_twist, pb]
    show pb.lift _ hgen (upper_half_plane_twist y) = z
    rw [h, PowerBasis.lift_gen]
  let a : F →ₐ[base_field] Ω :=
    { bind_map_algebra_map.toRingHom with
      commutes' := fun c => by
        show bind_map_algebra_map (algebraMap base_field F c) = algebraMap base_field Ω c
        rw [IsScalarTower.algebraMap_apply base_field K F c, h_le_7069]
        exact a₀.commutes c }
  have haK : ∀ k : K, a (algebraMap K F k) = a₀ k := h_le_7069
  have hay : a y = z := hby
  have h_loc_16034 : ∀ x ∈ Subring.closure (insert y {x ∈ Set.range (algebraMap K F) | v x ≤ 1}),
      ∃ (definable_exists_coordinates : v.valuationSubring) (finite_family_1 : w.valuationSubring), (definable_exists_coordinates : F) = x ∧ (finite_family_1 : Ω) = a x ∧
        ι definable_exists_coordinates = IsLocalRing.residue _ finite_family_1 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hxy | ⟨⟨k, rfl⟩, hk⟩
      · rw [hxy]
        exact ⟨integer_constraint_entry, z, rfl, hay.symm, by rw [hzr, he]⟩
      · exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 hk⟩,
          ⟨a₀ k, (Valuation.mem_valuationSubring_iff _ _).2 (hK k hk).1⟩, rfl, (haK k).symm, (hK k hk).2 _ _⟩
    | zero => exact ⟨0, 0, by simp, by simp, by rw [map_zero, map_zero]⟩
    | one => exact ⟨1, 1, by simp, by simp, by rw [map_one, map_one]⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ + v₂, w₁ + w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_add, map_add, e₁, e₂]⟩
    | neg x₁ _ h₁ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      exact ⟨-v₁, -w₁, by simp [hv₁], by simp [hw₁], by rw [map_neg, map_neg, e₁]⟩
    | mul x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ * v₂, w₁ * w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_mul, map_mul, e₁, e₂]⟩
  have hF : ∀ x, v x ≤ 1 → w (a x) ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩ := by
    intro x hx
    obtain ⟨p, hp, d, hd, exists_normalized_moment_derivative, hxd⟩ := h_loc_3017 K F v y hy x hx
    obtain ⟨complex_coordinate_components, exists_uniform_valuation_bound_of_is_algebraic, h_loc_17970, hlo_148, f670928⟩ := h_loc_16034 p hp
    obtain ⟨exists_monic_division_degree_bound, iterated_directional_deriv, h_loc_17015, h_loc_24226, exists_valuation_witnesses⟩ := h_loc_16034 d hd
    have eva_108 : ι exists_monic_division_degree_bound ≠ 0 := fun h0 => (ne_of_lt ((h_loc_22390 _).1 h0)) (by rw [h_loc_17015]; exact exists_normalized_moment_derivative)
    rw [exists_valuation_witnesses] at eva_108
    have h_loc_18223 : w (iterated_directional_deriv : Ω) = 1 := (residue_ne_zero_iff_valuation_one w _).1 eva_108
    have hax : a x * (iterated_directional_deriv : Ω) = exists_uniform_valuation_bound_of_is_algebraic := by rw [h_loc_24226, hlo_148, ← map_mul, hxd]
    have hwx : w (a x) ≤ 1 := by
      have h := congrArg w hax
      rw [map_mul, h_loc_18223, mul_one] at h
      rw [h]
      exact exists_uniform_valuation_bound_of_is_algebraic.2
    refine ⟨hwx, fun h h' => ?_⟩
    have ev : (⟨x, h⟩ : v.valuationSubring) * exists_monic_division_degree_bound = complex_coordinate_components := Subtype.ext (by simp [h_loc_17015, h_loc_17970, hxd])
    have weighted_idempotent_presentation : (⟨a x, h'⟩ : w.valuationSubring) * iterated_directional_deriv = exists_uniform_valuation_bound_of_is_algebraic := Subtype.ext (by simp [hax])
    apply mul_right_cancel₀ eva_108
    calc ι ⟨x, h⟩ * IsLocalRing.residue _ iterated_directional_deriv = ι (⟨x, h⟩ * exists_monic_division_degree_bound) := by rw [map_mul ι, exists_valuation_witnesses]
      _ = IsLocalRing.residue _ (⟨a x, h'⟩ * iterated_directional_deriv) := by rw [ev, f670928, weighted_idempotent_presentation]
      _ = _ := map_mul _ _ _
  refine ⟨a, ?_, fun x h h' => (hF x h).2 h h'⟩
  refine Valuation.ext fun x => ?_
  change w (a x) = v x
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero, map_zero]
  obtain ⟨c, hc⟩ := hvw.2 x
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have hc0 : c ≠ 0 := fun h => hvx (by rw [hc, h, map_zero])
  have hcF : algebraMap base_field F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have aev_102 : s.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hu1 : v (x / algebraMap base_field F c) = 1 := by rw [map_div₀, hc, D.valuation_restricts, div_self aev_102]
  obtain ⟨hwu, hres⟩ := hF _ (le_of_eq hu1)
  have eva_108 : ι ⟨x / algebraMap base_field F c, (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq hu1)⟩ ≠ 0 := fun h0 => (ne_of_lt ((h_loc_22390 _).1 h0)) hu1
  rw [hres _ hwu] at eva_108
  have h_loc_22896 : w (a (x / algebraMap base_field F c)) = 1 := (residue_ne_zero_iff_valuation_one w _).1 eva_108
  calc w (a x) = w (a (x / algebraMap base_field F c * algebraMap base_field F c)) := by rw [div_mul_cancel₀ x hcF]
    _ = v x := by rw [map_mul, map_mul, h_loc_22896, a.commutes, D.ambient_valuation_restricts, one_mul,    ← hc]

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
