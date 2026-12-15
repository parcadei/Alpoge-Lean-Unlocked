import P.ModelLiftingPrinciples_M90662

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Curves_1

open NumberField Height Module Polynomial
open DenseRationalPlaceSystem
open w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

theorem finite_place_weight_affine_invariant {E : Type} [Field E] [NumberField E] {d : ℕ}
    (α : Fin d → E) (b a : E) (ha : a ≠ 0) (v : FinitePlace E) :
    finite_place_tuple_weight (fun i => (α i - b) / a) v = finite_place_tuple_weight α v := by
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hc : 0 ≤ (v a)⁻¹ := inv_nonneg.mpr hva.le
  have hc0 : (v a)⁻¹ ≠ 0 := inv_ne_zero hva.ne'
  have key : ∀ i j, v ((α i - b) / a - (α j - b) / a) = v (α i - α j) * (v a)⁻¹ := by
    intro i j
    rw [show (α i - b) / a - (α j - b) / a = (α i - α j) / a by ring, map_div₀, div_eq_mul_inv]
  unfold finite_place_tuple_weight
  simp only [key]
  simp only [← Real.iSup_mul_of_nonneg hc, ← Real.iInf_mul_of_nonneg hc]
  exact mul_div_mul_right _ _ hc0

theorem number_field_polynomial_condition_120 : arithmetic_root_condition_1 := by
  intro h_loc_19178 h_loc_14536 h_loc_24413 hCB h_mem_1466 h_mem_1949 h_le_13 F E _ _ _ _ _ d m f α hd h_le_3771 hinj hf
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos h_le_3771 (by omega)
  have h_inj_11 : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have hfm : f.Monic := Polynomial.monic_of_injective h_inj_11 (by
    rw [hf]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i))
  have eq_zero_of_rat_mul_integral : f ≠ 0 := hfm.ne_zero
  have hroots : is_root_family f α := by
    unfold is_root_family; rw [hfm.leadingCoeff, map_one, C_1, one_mul]; exact hf
  have hP : ∀ β : Fin d → E, Function.Injective β →
      (∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2) ≠ 0 :=
    fun β hβ => Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hβ.ne (Finset.mem_Ioi.mp hj).ne))
  obtain ⟨exists_weighted_homogeneous_monic_relation, hdisc⟩ := h_loc_19178 F E f d α eq_zero_of_rat_mul_integral hroots
  have h_loc_359 : f.discr ≠ 0 := by
    intro h
    rw [h, map_zero, hfm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
    exact hP α hinj hdisc.symm
  obtain ⟨h_finite_41, hlo_168⟩ := h_mem_1466 F m f hfm (exists_weighted_homogeneous_monic_relation ▸ h_le_3771) h_loc_359
  obtain ⟨h_finite_10, -⟩ := h_loc_24413 F E d f α eq_zero_of_rat_mul_integral hroots hinj
  have h_loc_219 := hCB E d α hd hinj
  have trace_bound_of_entry_bounds := (h_loc_14536.2.2.1 F E).2.2
  have hlo_102 : ∀ w ∈ {w | ¬ iterated_derivative_bound f w} \ {w | ¬ finite_place_polynomial_condition m f w}, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧
      ∀ v ∈ exists_field_extension_of_integral E {w}, -Real.log (v (algebraMap F E t)) ≤ Real.log (finite_place_tuple_weight α v) / m := by
    rintro w ⟨h_lt_62, hwB⟩
    simp only [Set.mem_ofPred_eq, not_not] at h_lt_62 hwB
    obtain ⟨a, b, t, g, ha, ht, hg, h_loc_16179, h_le_3010⟩ := hlo_168 w hwB
    set ι := algebraMap F E with hι
    have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
    have ht' : ι t ≠ 0 := (map_ne_zero ι).mpr ht
    set β : Fin d → E := fun i => (α i - ι b) / ι a with hβ
    have h_loc_11062 : g.map ι = C (ι t ^ m) * ∏ i, (X - C (β i)) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hf, Polynomial.prod_comp,
        exists_weighted_homogeneous_monic_relation]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        sub_comp, X_comp, C_comp]
      have hfac : ∀ i, C (ι a) * X + C (ι b) - C (α i) = C (ι a) * (X - C (β i)) := by
        intro i
        have e : ι a * β i = α i - ι b := by simp only [hβ]; field_simp
        rw [mul_sub, ← C_mul, e, C_sub]; ring
      simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← C_pow, ← mul_assoc, ← C_mul]
      congr 2
      rw [map_div₀, map_pow, map_pow]; field_simp
    have h_loc_8248 : (g.map ι).leadingCoeff = ι t ^ m := by
      rw [h_loc_11062, leadingCoeff_mul, leadingCoeff_C,
        (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)).leadingCoeff, mul_one]
    have hlc : g.leadingCoeff = t ^ m :=
      h_inj_11 (by rw [← leadingCoeff_map_of_injective h_inj_11, h_loc_8248, map_pow])
    have hg0 : g ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at hlc; exact pow_ne_zero m ht hlc.symm
    have h_le_7876 : w t ≤ 1 := by
      have h1 := h_loc_16179 g.natDegree
      rw [coeff_natDegree, hlc, map_pow] at h1
      exact (pow_le_one_iff_of_nonneg (FinitePlace.pos_iff.mpr ht).le hm0.ne').mp h1
    have h_loc_3864 : is_root_family g β := by
      unfold is_root_family; rw [hlc, map_pow]; exact h_loc_11062
    obtain ⟨-, con_105⟩ := h_loc_19178 F E g d β hg0 h_loc_3864
    rw [hlc, map_pow] at con_105
    have hwt : w t < 1 := by
      refine lt_of_le_of_ne h_le_7876 fun h1 =>
        h_lt_62 ⟨a, b, (a ^ f.natDegree)⁻¹, C ((t ^ m)⁻¹) * g, ha, ?_, ?_, ?_, ?_⟩
      · rw [hg, ← mul_assoc, ← C_mul]; congr 2; field_simp
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
      · intro i; rw [coeff_C_mul, map_mul, map_inv₀, map_pow, h1, one_pow, inv_one, one_mul]
        exact h_loc_16179 i
      · have hg1 : (C ((t ^ m)⁻¹) * g).leadingCoeff = 1 := by
          rw [leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
        have hr1 : is_root_family (C ((t ^ m)⁻¹) * g) β := by
          unfold is_root_family
          rw [hg1, map_one, C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, h_loc_11062, ← mul_assoc,
            ← C_mul, map_inv₀, map_pow, inv_mul_cancel₀ (pow_ne_zero m ht'), C_1, one_mul]
        have eva_108 : C ((t ^ m)⁻¹) * g ≠ 0 := by
          intro h; rw [h, leadingCoeff_zero] at hg1; exact zero_ne_one hg1
        obtain ⟨-, exists_normalized_moment_derivative⟩ := h_loc_19178 F E _ d β eva_108 hr1
        rw [hg1, map_one, one_pow, one_mul] at exists_normalized_moment_derivative
        have hrel : g.discr = (t ^ m) ^ (2 * d - 2) * (C ((t ^ m)⁻¹) * g).discr :=
          h_inj_11 (by rw [map_mul, exists_normalized_moment_derivative, con_105, map_pow, map_pow])
        rw [hrel, map_mul, map_pow, map_pow, h1, one_pow, one_pow, one_mul] at h_le_3010
        exact h_le_3010
    refine ⟨t, ht, hwt, fun v wed_100 => ?_⟩
    have h_le_1258 : ∀ i, v ((g.map ι).coeff i) ≤ 1 := fun i => by
      rw [coeff_map]; exact ((trace_bound_of_entry_bounds w v wed_100 _).1).mpr (h_loc_16179 i)
    have h_loc_3535 : is_root_family (g.map ι) β := by
      unfold is_root_family
      rw [Algebra.algebraMap_self, Polynomial.map_id, h_loc_8248, RingHom.id_apply]; exact h_loc_11062
    obtain ⟨-, h_loc_4519⟩ := h_loc_19178 E E (g.map ι) d β (Polynomial.map_ne_zero hg0) h_loc_3535
    simp only [Algebra.algebraMap_self, RingHom.id_apply, h_loc_8248] at h_loc_4519
    have h_loc_17015 : v (g.map ι).discr = 1 := by
      rw [h_loc_4519, ← con_105]; exact ((trace_bound_of_entry_bounds w v wed_100 _).2).mpr h_le_3010
    have hiso := h_mem_1949 E d (g.map ι) β v hd (Polynomial.map_ne_zero hg0) h_loc_3535 h_le_1258 h_loc_17015
    rw [h_loc_8248] at hiso
    have hαβ : finite_place_tuple_weight α v = finite_place_tuple_weight β v :=
      (finite_place_weight_affine_invariant α (ι b) (ι a) ha' v).symm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    rw [hαβ, hiso, map_pow, Real.log_inv, Real.log_pow]
    exact le_of_eq (by field_simp)
  have h_le_6905 := h_le_13 F E ({w | ¬ iterated_derivative_bound f w} \ {w | ¬ finite_place_polynomial_condition m f w})
    (fun v => Real.log (finite_place_tuple_weight α v) / m) (h_finite_10.subset Set.sdiff_subset)
    (fun v => div_nonneg (Real.log_nonneg (h_loc_219.1 v)) (Nat.cast_nonneg m))
    (h_loc_219.2.1.subset fun v wed_100 => by
      rw [Function.mem_support] at wed_100
      simp only [Set.mem_ofPred_eq]
      intro h; apply wed_100; rw [h, Real.log_one, zero_div]) hlo_102
  have hsum : (∑ᶠ v, Real.log (finite_place_tuple_weight α v) / (m : ℝ)) = submodule_le_of_prime_scale α / m := by
    simp only [submodule_le_of_prime_scale, div_eq_mul_inv, finsum_mul]
  rw [hsum] at h_le_6905
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.mpr Module.finrank_pos
  have hS : finite_place_set_weight ({w | ¬ iterated_derivative_bound f w} \ {w | ¬ finite_place_polynomial_condition m f w}) ≤
      submodule_le_of_prime_scale α / m / finrank F E := by
    rw [le_div_iff₀ hpos]; linarith
  have hsplit : finite_place_set_weight {w | ¬ iterated_derivative_bound f w} =
      finite_place_set_weight ({w | ¬ iterated_derivative_bound f w} ∩ {w | ¬ finite_place_polynomial_condition m f w}) +
      finite_place_set_weight ({w | ¬ iterated_derivative_bound f w} \ {w | ¬ finite_place_polynomial_condition m f w}) := by
    unfold finite_place_set_weight; exact (finsum_mem_inter_add_sdiff _ h_finite_10).symm
  have hAB := (h_loc_14536.1 F ({w | ¬ iterated_derivative_bound f w} ∩ {w | ¬ finite_place_polynomial_condition m f w}) _).2 h_finite_41
    Set.inter_subset_right
  linarith

end w_arith.PolynomialLinearAlgebra_1.Curves_1
