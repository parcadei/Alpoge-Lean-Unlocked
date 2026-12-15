module
public import P.ExistsSubstitutionDifference_M46236

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.Order
open MvPolynomial w_arith.V.EffectiveForm_1

section SchemeSetting_1
variable (E : FinitelyIndexedField)

def toGeneralPosition_1 : (MvPolynomial E.τ ℚ) →ₐ[ℚ] gen E.y :=
  aeval fun i => ⟨E.y i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

theorem coe_polynomial_eval (a : (MvPolynomial E.τ ℚ)) : (toGeneralPosition_1 E a : E.K) = aeval E.y a := by
  change (gen E.y).val (toGeneralPosition_1 E a) = _
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp [toGeneralPosition_1]

theorem coordinate_map_injective_5 : Function.Injective (toGeneralPosition_1 E) := fun a b h =>
  algebraicIndependent_iff_injective_aeval.mp E.indep (by rw [← coe_polynomial_eval, ← coe_polynomial_eval, h])

def fraction_field_eval : FractionRing (MvPolynomial E.τ ℚ) →+* gen E.y :=
  IsFractionRing.lift (g := (toGeneralPosition_1 E).toRingHom) (coordinate_map_injective_5 E)

theorem fraction_ring_map_on_polynomials (a : (MvPolynomial E.τ ℚ)) :
    fraction_field_eval E (algebraMap _ (FractionRing (MvPolynomial E.τ ℚ)) a) = toGeneralPosition_1 E a :=
  IsFractionRing.lift_algebraMap _ _

theorem fraction_map_surjective : Function.Surjective (fraction_field_eval E) := by
  intro f
  let S : Subfield E.K := ((gen E.y).val.toRingHom.comp (fraction_field_eval E)).fieldRange
  let M : IntermediateField ℚ E.K := S.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem S q
  have hle : gen E.y ≤ M := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    refine ⟨algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (X i), ?_⟩
    simp [fraction_ring_map_on_polynomials, coe_polynomial_eval])
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp (hle f.2)
  exact ⟨a, Subtype.ext ha⟩

def fraction_field_equiv_generated_field : FractionRing (MvPolynomial E.τ ℚ) ≃+* gen E.y :=
  RingEquiv.ofBijective (fraction_field_eval E) ⟨(fraction_field_eval E).injective, fraction_map_surjective E⟩

theorem fraction_maps_eq (q : FractionRing (MvPolynomial E.τ ℚ)) : fraction_field_equiv_generated_field E q = fraction_field_eval E q := rfl

theorem integral_generator_transfer (hTR : denominator_submodule_mem_criterion) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (rat_adjoin_range E.y) (Set.range z))
    (h_mem_2075 : ∀ l, z l ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (rat_adjoin_range E.y) x → aeval E.y D * x ∈ O) {x : E.K} (hx : x ∈ O) :
    (∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
      ∀ w ∈ O, ∀ i, ∃ c ∈ rat_adjoin_range E.y, adjoin_transform E θ (x * w) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  classical
  have h_mem_1949 : ∀ v ∈ O, v ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := fun v wed_100 => by
    obtain ⟨a, ha, rfl⟩ := (mem_iff_exists_rat_adjoin_sum hO).mp wed_100
    exact sum_mem fun k _ => mul_mem
      (IntermediateField.algebraMap_mem _ (⟨a k, mem_generated_of_mem_rat_adjoin (ha k)⟩ : gen E.y)) (h_mem_2075 k)
  let iA : Algebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (toGeneralPosition_1 E).toRingHom).toAlgebra
  let h_loc_19442 : Algebra (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (fraction_field_equiv_generated_field E).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (toGeneralPosition_1 E a) = algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (fraction_field_eval E (algebraMap _ _ a))
    rw [fraction_ring_map_on_polynomials]
  have : FiniteDimensional (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := by
    have b := (IntermediateField.adjoin.powerBasis hθ).basis.mapCoeffs (fraction_field_equiv_generated_field E).symm (fun c v => by
      change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (fraction_field_equiv_generated_field E ((fraction_field_equiv_generated_field E).symm c)) * v = c • v
      rw [RingEquiv.apply_symm_apply, Algebra.smul_def])
    exact Module.Finite.of_basis b
  have h_loc_18413 : aeval E.y (map (algebraMap ℤ ℚ) D) = aeval E.y D := aeval_map_algebraMap (R := ℤ) (A := ℚ) _ _
  have h_ne_zero_9 : map (algebraMap ℤ ℚ) D ≠ 0 := fun h =>
    hD0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have aeval_smul_of_homogeneous_2 : ∀ (a : (MvPolynomial E.τ ℚ)) (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), ((a • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) = aeval E.y a * v := fun a v => by
    rw [Algebra.smul_def, MulMemClass.coe_mul]
    change ((toGeneralPosition_1 E a : gen E.y) : E.K) * v = _
    rw [coe_polynomial_eval]
  let h_loc_18207 : Subalgebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) :=
    { carrier := {v | (v : E.K) ∈ O}
      mul_mem' := fun {a b} ha hb => by simpa using O.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by simpa using O.add_mem ha hb
      algebraMap_mem' := fun a => by
        change ((toGeneralPosition_1 E a : gen E.y) : E.K) ∈ O
        rw [coe_polynomial_eval]
        exact rat_adjoin_mem_valuation_ring hO (aeval_mem_rat_adjoin a) }
  have hFG : h_loc_18207.toSubmodule.FG := by
    refine ⟨Finset.univ.image fun l => (⟨z l, h_mem_2075 l⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v wed_100
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at wed_100
      obtain ⟨l, rfl⟩ := wed_100
      change z l ∈ O
      rw [← SetLike.mem_coe, hO]
      exact Submodule.subset_span ⟨l, rfl⟩
    · intro v wed_100
      change (v : E.K) ∈ O at wed_100
      obtain ⟨a, ha, hva⟩ := (mem_iff_exists_rat_adjoin_sum hO).mp wed_100
      choose c hc using fun k => exists_substitution_difference (ha k)
      have hv' : v = ∑ k, c k • (⟨z k, h_mem_2075 k⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) := by
        apply Subtype.ext
        rw [hva]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [aeval_smul_of_homogeneous_2, hc]
      rw [hv']
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h_mem_1636 : ∀ v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (MvPolynomial E.τ ℚ) v → map (algebraMap ℤ ℚ) D • v ∈ h_loc_18207 := fun v wed_100 => by
    change ((map (algebraMap ℤ ℚ) D • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) ∈ O
    rw [aeval_smul_of_homogeneous_2, h_loc_18413]
    refine hint v v.2 ?_
    obtain ⟨p, projection_intertwines_matrix, hpe⟩ := wed_100
    let φ : (MvPolynomial E.τ ℚ) →ₐ[ℚ] rat_adjoin_range E.y := (aeval E.y).codRestrict (rat_adjoin_range E.y) aeval_mem_rat_adjoin
    refine ⟨p.map φ.toRingHom, projection_intertwines_matrix.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (rat_adjoin_range E.y) E.K).comp φ.toRingHom = (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K).comp (algebraMap (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) :=
      RingHom.ext fun a => by
        change aeval E.y a = ((toGeneralPosition_1 E a : gen E.y) : E.K)
        rw [coe_polynomial_eval]
    have h := congrArg (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K) hpe
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp] at h
    exact h
  have key := hTR E.τ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) h_loc_18207 (map (algebraMap ℤ ℚ) D) hFG h_ne_zero_9 h_mem_1636 ⟨x, h_mem_1949 x hx⟩ (show _ ∈ h_loc_18207 from hx)
  have hL : (⟨x, h_mem_1949 x hx⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) ∈ denominator_submodule h_loc_18207 (map (algebraMap ℤ ℚ) D) ↔
      ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u := by
    constructor
    · rintro ⟨-, n, u, hu, hxu⟩
      refine ⟨n, u, hu, ?_⟩
      have h := congrArg (fun v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) => (v : E.K)) hxu
      simp only [SubmonoidClass.coe_pow] at h
      rw [h, aeval_smul_of_homogeneous_2, h_loc_18413]
    · rintro ⟨n, u, hu, hxu⟩
      refine ⟨hx, n, ⟨u, h_mem_1949 u hu⟩, hu, Subtype.ext ?_⟩
      rw [SubmonoidClass.coe_pow, aeval_smul_of_homogeneous_2, h_loc_18413]
      exact hxu
  have is_unit_of_matrix_base_change : ∀ q r : FractionRing (MvPolynomial E.τ ℚ), q = r ↔ ((fraction_field_equiv_generated_field E q : gen E.y) : E.K) = ((fraction_field_equiv_generated_field E r : gen E.y) : E.K) :=
    fun q r => ⟨fun h => by rw [h], fun h => (fraction_field_equiv_generated_field E).injective (Subtype.ext h)⟩
  have halg : ∀ a : (MvPolynomial E.τ ℚ), ((fraction_field_equiv_generated_field E (algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) a) : gen E.y) : E.K) = aeval E.y a :=
    fun a => by rw [fraction_maps_eq, fraction_ring_map_on_polynomials, coe_polynomial_eval]
  have h_exists_120 : ∀ (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) (i : E.τ), (∃ c : (MvPolynomial E.τ ℚ), Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v *
      algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (pderiv i (map (algebraMap ℤ ℚ) D)) =
        algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (map (algebraMap ℤ ℚ) D * c)) ↔
      ∃ c ∈ rat_adjoin_range E.y, adjoin_transform E θ v * aeval E.y (pderiv i D) = aeval E.y D * c := by
    intro v i
    have trace_bound_of_entry_bounds : ((fraction_field_equiv_generated_field E (Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v) : gen E.y) : E.K) = adjoin_transform E θ v := by
      rw [Algebra.trace_eq_of_ringEquiv (fraction_field_equiv_generated_field E) rfl, trace_adjoin_eq]
    have hpd : aeval E.y (pderiv i (map (algebraMap ℤ ℚ) D)) = aeval E.y (pderiv i D) := by
      rw [pderiv_map, aeval_map_algebraMap]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨aeval E.y c, aeval_mem_rat_adjoin c, ?_⟩
      have h := (is_unit_of_matrix_base_change _ _).mp hc
      simp only [map_mul, IntermediateField.coe_mul, trace_bound_of_entry_bounds, halg] at h
      rw [hpd, h_loc_18413] at h
      exact h
    · rintro ⟨c, hc, hce⟩
      obtain ⟨c', rfl⟩ := exists_substitution_difference hc
      refine ⟨c', (is_unit_of_matrix_base_change _ _).mpr ?_⟩
      simp only [map_mul, IntermediateField.coe_mul, trace_bound_of_entry_bounds, halg]
      rw [hpd, h_loc_18413]
      exact hce
  rw [← hL, key]
  constructor
  · intro h w hw i
    exact (h_exists_120 _ i).mp (h ⟨w, h_mem_1949 w hw⟩ hw i)
  · intro h v wed_100 i
    exact (h_exists_120 _ i).mpr (h v wed_100 i)

end SchemeSetting_1

end w_arith.number_field_absolute_value_condition_33.Order
