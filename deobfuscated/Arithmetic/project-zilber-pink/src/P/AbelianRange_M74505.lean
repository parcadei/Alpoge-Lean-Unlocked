import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.BoundedCoefficientFamily_M44476
import P.NumberFieldLocalConditionHolds_M68368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G.WeierstrassArithmetic_2

open residue_matrix_condition_6 residue_matrix_condition_6.G NumberField IsDedekindDomain IntermediateField

theorem dedekind_field_property_2 : G.number_field_condition_41 := by
  intro F _ _ y q
  have hy : extend_five_tuple y ≠ 0 := fun h => by have := congrFun h 0; simp [extend_five_tuple] at this
  have hq : extend_five_tuple q ≠ 0 := fun h => by have := congrFun h 0; simp [extend_five_tuple] at this
  let f : Fin 11 → Fin 6 × Fin 6 :=
    ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(0,3),(0,4),(0,5)]
  have wed_100 : Core.paired_coordinate_vector y q = (fun a : Fin 6 × Fin 6 => extend_five_tuple y a.1 * extend_five_tuple q a.2) ∘ f := by
    funext i; fin_cases i <;> simp [Core.paired_coordinate_vector, extend_five_tuple, f]
  rw [wed_100, ← Height.logHeight_fun_mul_eq hy hq]
  exact Height.logHeight_comp_le f _

theorem affine_height_eq_zero_of_not_integral {F : Type} [Field F] [CharZero F] {x : F} (hx : ¬ IsIntegral ℚ x) : affineHeight_1 x = 0 := by
  simp [affineHeight_1, absLogHeight₁, absMulHeight₁, hx]

theorem dedekind_log_estimate : G.discriminant_divisibility_condition := by
  intro F _ _ x
  by_cases hx : IsIntegral ℚ x
  · haveI : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    haveI : NumberField ℚ⟮x⟯ := {}
    have hg : algebraMap ℚ⟮x⟯ F (AdjoinSimple.gen ℚ x) = x := AdjoinSimple.algebraMap_gen ℚ x
    have a1 := number_field_local_condition_holds_1 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)
    have a2 := number_field_local_condition_holds_1 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (1 - AdjoinSimple.gen ℚ x)
    have a3 := number_field_local_condition_holds_1 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)⁻¹
    rw [map_sub, map_one, hg] at a2
    rw [map_inv₀, hg] at a3
    rw [hg] at a1
    have evr_100 := dedekind_height_condition_holds_2 ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)
    have blm_100 := dedekind_height_condition_holds_2 ℚ⟮x⟯ (1 - AdjoinSimple.gen ℚ x)
    have def_100 := dedekind_height_condition_holds_2 ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)⁻¹
    have c := Height.logHeight₁_sub_le (1 : ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
    rw [Height.logHeight₁_one, totalWeight_eq_finrank, evr_100, blm_100] at c
    rw [Height.logHeight₁_inv, evr_100] at def_100
    have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮x⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
    constructor
    · rw [a1, a2]
      have : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * affineHeight_1 (1 - AdjoinSimple.gen ℚ x) ≤
          (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * (affineHeight_1 (AdjoinSimple.gen ℚ x) + Real.log 2) := by linarith
      exact le_of_mul_le_mul_left this hd
    · rw [a1, a3]
      exact (mul_left_cancel₀ hd.ne' def_100).symm
  · have h1 : ¬ IsIntegral ℚ (1 - x) := fun h => hx (by
      have := (isIntegral_one (R := ℚ) (B := F)).sub h
      simpa using this)
    have h2 : ¬ IsIntegral ℚ x⁻¹ := fun h => hx (by simpa using h.inv)
    rw [affine_height_eq_zero_of_not_integral hx, affine_height_eq_zero_of_not_integral h1, affine_height_eq_zero_of_not_integral h2]
    exact ⟨by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith, rfl⟩

theorem height_one_prime_estimate : G.ramification_bound_condition := by
  intro F _ _
  exact ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.1 h,
    fun w x => by rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]⟩

section Ab
variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem finite_abs_eq_one_iff (x : F) : Core.finite_place_absolute_value w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.finite_place_absolute_value, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_eq_one_iff (w.valuation F x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne'

theorem abelian_range (x : F) : Core.finite_place_absolute_value w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.finite_place_absolute_value, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem finite_place_le_inv_norm (x : F) (h : Core.finite_place_absolute_value w x < 1) : Core.finite_place_absolute_value w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    unfold Core.finite_place_absolute_value
    rw [map_zero]; positivity
  have wed_100 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have he : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [Core.finite_place_absolute_value, NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ wed_100] at h ⊢
  push_cast at h ⊢
  have hn := (zpow_lt_one_iff_right₀ he).1 h
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ he.le (by omega)

theorem finite_abs_int_and_mem_iff (m : ℤ) : Core.finite_place_absolute_value w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.finite_place_absolute_value w (m : F) < 1) := by
  refine ⟨NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w m, ?_⟩
  have := w.adicAbv_coe_lt_one_iff (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) (m : 𝓞 F)
  rw [map_intCast] at this
  exact this.symm

theorem int_mem_prime_iff_dvd_1 (p : ℕ) (hp : p.Prime) (hlo_148 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) :
    (m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hnd
    have hc : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hnd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : 𝓞 F) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hlo_148) (w.asIdeal.mul_mem_left _ hm)
    rw [hab] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))
  · rintro ⟨k, rfl⟩
    push_cast
    exact w.asIdeal.mul_mem_right _ hlo_148

theorem prime_le_abs_norm_of_mem (p : ℕ) (hp : p.Prime) (hlo_148 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  have h1 : ((Ideal.absNorm w.asIdeal : ℤ) : 𝓞 F) ∈ w.asIdeal := by
    have := Ideal.absNorm_mem w.asIdeal
    simpa using this
  have h2 := (int_mem_prime_iff_dvd_1 w p hp hlo_148 _).1 h1
  have h3 : p ∣ Ideal.absNorm w.asIdeal := by exact_mod_cast h2
  have h4 : 0 < Ideal.absNorm w.asIdeal := lt_trans one_pos (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  exact_mod_cast Nat.le_of_dvd h4 h3

theorem exists_valuation_subring_of_finite_place : ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.finite_place_absolute_value w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.finite_place_absolute_value w x = 1) := by
  refine ⟨(w.valuation F).valuationSubring, fun x => ?_⟩
  have he := Valuation.isEquiv_valuation_valuationSubring (w.valuation F)
  exact ⟨by rw [abelian_range]; exact (he.le_one_iff_le_one).symm, by rw [finite_abs_eq_one_iff]; exact (he.eq_one_iff_eq_one).symm⟩

end Ab

theorem height_one_valuation_criterion : G.exists_compatible_finite_place_valuation := by
  intro F _ _ w
  exact ⟨finite_abs_eq_one_iff w, abelian_range w, finite_place_le_inv_norm w, finite_abs_int_and_mem_iff w, fun p hp hlo_148 => ⟨prime_le_abs_norm_of_mem w p hp hlo_148, int_mem_prime_iff_dvd_1 w p hp hlo_148⟩, exists_valuation_subring_of_finite_place w⟩



end residue_matrix_condition_6.G.WeierstrassArithmetic_2

namespace residue_matrix_condition_6.G

theorem number_field_extension_estimate_3 : number_field_condition_41 := WeierstrassArithmetic_2.dedekind_field_property_2

theorem logarithmic_estimate_4 : discriminant_divisibility_condition := WeierstrassArithmetic_2.dedekind_log_estimate

theorem height_one_prime_bound : ramification_bound_condition := WeierstrassArithmetic_2.height_one_prime_estimate

theorem dedekind_local_condition_holds_2 : exists_compatible_finite_place_valuation := WeierstrassArithmetic_2.height_one_valuation_criterion

end residue_matrix_condition_6.G
