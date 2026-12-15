module
public import P.NumberFieldCoordinateConditions_M89084
public import P.WeightedSupportBound_M69081
public import P.HomogeneousPointMapExt_M28533
public import P.ExistsRelationOfGeneralPosition_M61757

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace polynomial_pairing_uniqueness_condition

theorem map_103 {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (k : A →ₐ[R] B) (a b : A) (p : R[X][X]) :
    k (aevalAeval a b p) = aevalAeval (k a) (k b) p := by
  have : k.comp (aevalAeval a b) = aevalAeval (k a) (k b) := by
    apply (aevalAevalEquiv R B).symm.injective
    simp
  exact DFunLike.congr_fun this p

theorem transcendental_of_not_mem_valuation {Ω : Type} [Field Ω] [Algebra E Ω] (O : ValuationSubring Ω)
    (hE : ∀ c : E, algebraMap E Ω c ∈ O) {x : Ω} (hx : x ∉ O) : Transcendental E x := by
  intro halg
  have hO : IsIntegral O x := by
    simpa using halg.isIntegral.map_of_comp_eq (T := O) ((algebraMap E Ω).codRestrict O hE)
      (RingHom.id Ω) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hO
  exact hx (hy ▸ y.2)

theorem eq_on_adjoin_simple {Ω : Type} [Field Ω] (f : BinaryPolynomial_1) (j k : E →+* Ω) (h : j (ι f) = k (ι f))
    (c : E) (hc : c ∈ ℚ⟮ι f⟯) : j c = k c := by
  have hle : (ℚ⟮ι f⟯).toSubfield ≤ j.eqLocusField k := by
    refine IntermediateField.adjoin_le_subfield (F := ℚ) (S := {ι f}) ?_ ?_
    · rintro _ ⟨q, rfl⟩
      change j _ = k _
      simp
    · simpa using h
  exact hle hc

theorem exists_relation_not_dvd_coordinate {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (R : K[X][X]) (hR : R ≠ 0)
    (t w : Ω) (ht : t ≠ 0) (h : aevalAeval t w R = 0) :
    ∃ R' : K[X][X], ¬ C X ∣ R' ∧ aevalAeval t w R' = 0 := by
  have hp : Prime (C X : K[X][X]) := Polynomial.prime_C_iff.mpr Polynomial.prime_X
  obtain ⟨n, R', hR', rfl⟩ := WfDvdMonoid.max_power_factor' hR hp.not_isUnit
  refine ⟨R', hR', ?_⟩
  rw [map_mul, map_pow, aevalAeval_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)

end polynomial_pairing_uniqueness_condition

open polynomial_pairing_uniqueness_condition in
theorem intermediate_polynomial_property_2 : polynomial_pairing_uniqueness_condition := by
  intro f φ hm hd hφ Ω _ _ _ _ O x ρ hE hx hρ
  have hxE : Transcendental E x := transcendental_of_not_mem_valuation O hE hx
  have hinj := injective_aeval_of_transcendental f hd x ρ hxE hρ
  let j : E →+* Ω := IsFractionRing.lift (g := (aevalAeval (R := ℚ) x ρ).toRingHom) hinj
  have hj : ∀ g, j (ι g) = aevalAeval x ρ g := fun g => IsFractionRing.lift_algebraMap _ _
  have h_loc_132 : ∀ c ∈ ℚ⟮ι f⟯, j c = algebraMap E Ω c :=
    eq_on_adjoin_simple f j (algebraMap E Ω) (by rw [hj, hρ])
  have h_loc_15354 : j (ι (C X)) = x := by rw [hj, aevalAeval_X]
  have h_loc_14065 : dominant_after_coordinate_inversion f (O.comap j) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [ValuationSubring.mem_comap, h_loc_132 c hc]; exact hE c
    · rw [ValuationSubring.mem_comap, h_loc_15354]; exact hx
  have hw : aevalAeval x ρ φ / x ∈ O := by
    have := hφ _ h_loc_14065
    rwa [ValuationSubring.mem_comap, map_div₀, hj, h_loc_15354] at this
  obtain ⟨R, hlo_118, hR⟩ := exists_relation_of_general_position f φ hm hd
  let minimal_polynomial_matrix_identity : E →ₐ[ℚ⟮ι f⟯] Ω := { j with commutes' := fun c => h_loc_132 c c.2 }
  have h_loc_6901 : aevalAeval x⁻¹ (aevalAeval x ρ φ / x) R = 0 := by
    have := congrArg minimal_polynomial_matrix_identity hR
    have h1 : minimal_polynomial_matrix_identity (ι (C X))⁻¹ = x⁻¹ := by
      change j _ = _
      rw [map_inv₀, h_loc_15354]
    have h2 : minimal_polynomial_matrix_identity (ι φ / ι (C X)) = aevalAeval x ρ φ / x := by
      change j _ = _
      rw [map_div₀, hj, h_loc_15354]
    rwa [map_zero, map_103, h1, h2] at this
  have hx1 : 1 < O.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  obtain ⟨R', hR', h_ne_zero_650⟩ := exists_relation_not_dvd_coordinate R hlo_118 x⁻¹ _ (inv_ne_zero hx0) h_loc_6901
  have ht : O.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
  exact weighted_support_bound (K := ℚ⟮ι f⟯) O (fun c => hE c) x⁻¹ _ ht hw R' hR' h_ne_zero_650

end w_arith.Deduction_1.RationalValues_1
