import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.IntegralMulShiftBound_M05344

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.ArithmeticPolynomialSystems

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

lemma finite_abs_le_one_of_valuation_le_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : w.valuation F x ≤ 1) : Core.finite_place_absolute_value w x ≤ 1 := by
  have h1 : Core.finite_place_absolute_value w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (w.valuation F x) : ℝ) := rfl
  have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x)) ≤ 1 := by
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h
    simpa using this
  rw [h1]; exact_mod_cast h2

lemma finite_place_absolute_value_mul {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finite_place_absolute_value w (a * b) = Core.finite_place_absolute_value w a * Core.finite_place_absolute_value w b := AbsoluteValue.map_mul _ _ _

lemma finite_place_absolute_value_pow {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.finite_place_absolute_value w (a ^ n) = Core.finite_place_absolute_value w a ^ n := AbsoluteValue.map_pow _ _ _

lemma finite_place_aeval_le_one_2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (ξ : Fin 10 → F) (hξ : ∀ i, Core.finite_place_absolute_value w (ξ i) ≤ 1) (P : LocalScaleSystem) : Core.finite_place_absolute_value w (aeval ξ P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact HeightOneSpectrum.adicAbv_intCast_le_one F w a
  | add p q hp hq =>
    rw [map_add]
    exact (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, finite_place_absolute_value_mul]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp (hξ i) (by positivity) zero_le_one
      _ = 1 := one_mul 1

lemma finite_place_sum_le_1 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Finset ι) (g : ι → F) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Core.finite_place_absolute_value w (g i) ≤ B) :
    Core.finite_place_absolute_value w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hg a (by simp)) ?_)
    exact ih (fun i hi => hg i (by simp [hi]))

lemma sum_log_inv_places_le {F : Type} [Field F] [NumberField F] (S' : Finset (FinitePlace F)) (n0 : ℤ)
    (form_nonneg_of_mem : n0 ≠ 0) :
    ∑ v ∈ S', Real.log (v (n0 : F))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := by
  classical
  have h_loc_4055 : (n0 : F) ≠ 0 := by exact_mod_cast form_nonneg_of_mem
  have hpos : ∀ v : FinitePlace F, 0 < v (n0 : F) := fun v => by
    have := v.pos_iff.mpr h_loc_4055; exact this
  have hle : ∀ v : FinitePlace F, 1 ≤ (v (n0 : F))⁻¹ := fun v =>
    (one_le_inv₀ (hpos v)).mpr (residue_matrix_condition_6.G.NumberFieldHeights.finite_place_int_cast_le_one_1 v n0)
  set f : FinitePlace F → ℝ := fun v => if v ∈ S' then (v (n0 : F))⁻¹ else 1 with hf
  have pairing_sub_left : Function.HasFiniteMulSupport (fun v : FinitePlace F => (v (n0 : F))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport h_loc_4055).inv
  have h1 : ∏ᶠ v, f v ≤ ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ :=
    residue_matrix_condition_6.G.NumberFieldHeights.finprod_le_finprod_of_finite_support (fun v => by
      simp only [hf]; split_ifs
      · exact hle v
      · exact le_refl 1) (fun v => by
      simp only [hf]; split_ifs
      · exact le_refl _
      · exact hle v) pairing_sub_left
  have h2 : ∏ᶠ v, f v = ∏ v ∈ S', (v (n0 : F))⁻¹ := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S')]
    · exact Finset.prod_congr rfl (fun v wed_100 => by simp [hf, wed_100])
    · intro v wed_100
      by_contra h
      rw [Finset.mem_coe] at h
      exact wed_100 (by simp [hf, h])
  have h3 : ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ = |(n0 : ℝ)| ^ Module.finrank ℚ F := by
    rw [finprod_inv_distrib, residue_matrix_condition_6.G.NumberFieldHeights.finprod_finite_places_eq_inv_pow n0 form_nonneg_of_mem, inv_inv]
  rw [← Real.log_prod (fun v _ => (inv_pos.mpr (hpos v)).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => inv_pos.mpr (hpos v)))
  rw [← h2, ← h3]; exact h1

end

end residue_matrix_condition_6.X.ArithmeticPolynomialSystems

namespace residue_matrix_condition_6.X

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

theorem height_one_prime_criterion : scale_separation_condition := by
  intro F _ _ S ξ t N n0 form_nonneg_of_mem lie_103 hS
  classical
  have h_loc_4055 : (n0 : F) ≠ 0 := by exact_mod_cast form_nonneg_of_mem
  have key : ∀ w ∈ S, Core.finite_place_absolute_value w (n0 : F) ≤ Core.finite_place_absolute_value w t := by
    intro w hw
    obtain ⟨hξ, mem_base_of_mem_dvr_localizations, h_loc_18819⟩ := hS w hw
    have h_loc_11991 : ∀ i, Core.finite_place_absolute_value w (ξ i) ≤ 1 := fun i => ArithmeticPolynomialSystems.finite_abs_le_one_of_valuation_le_one w _ (hξ i)
    have exists_weighted_homogeneous_monic_relation : (N.map (ev ξ)).natDegree < N.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range' exists_weighted_homogeneous_monic_relation, Finset.sum_range_succ'] at h_loc_18819
    set R := ∑ i ∈ Finset.range N.natDegree, (N.map (ev ξ)).coeff (i + 1) * t ^ (i + 1) with hR
    have hc0 : (N.map (ev ξ)).coeff 0 * t ^ 0 = (n0 : F) := by
      rw [Polynomial.coeff_map, lie_103, pow_zero, mul_one]
      simp [ev]
    rw [hc0] at h_loc_18819
    have h_loc_14013 : Core.finite_place_absolute_value w R ≤ Core.finite_place_absolute_value w t := by
      apply ArithmeticPolynomialSystems.finite_place_sum_le_1 w _ _ _ (by positivity)
      intro i _
      rw [ArithmeticPolynomialSystems.finite_place_absolute_value_mul, ArithmeticPolynomialSystems.finite_place_absolute_value_pow, Polynomial.coeff_map]
      have ha : Core.finite_place_absolute_value w (ev ξ (N.coeff (i + 1))) ≤ 1 := ArithmeticPolynomialSystems.finite_place_aeval_le_one_2 w ξ h_loc_11991 _
      have htp : Core.finite_place_absolute_value w t ^ (i + 1) ≤ Core.finite_place_absolute_value w t := by
        calc Core.finite_place_absolute_value w t ^ (i + 1) ≤ Core.finite_place_absolute_value w t ^ 1 :=
              pow_le_pow_of_le_one (by positivity) mem_base_of_mem_dvr_localizations.le (by omega)
          _ = _ := pow_one _
      calc _ ≤ 1 * Core.finite_place_absolute_value w t := mul_le_mul ha htp (by positivity) zero_le_one
        _ = _ := one_mul _
    have he : (n0 : F) = (R + n0) + (-R) := by ring
    rw [he]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le h_loc_18819 ?_)
    rw [AbsoluteValue.map_neg]; exact h_loc_14013
  have step : ∀ w ∈ S, Real.log (Core.finite_place_absolute_value w t)⁻¹ ≤ Real.log (Core.finite_place_absolute_value w (n0 : F))⁻¹ := by
    intro w hw
    have hp : 0 < Core.finite_place_absolute_value w (n0 : F) := AbsoluteValue.pos _ h_loc_4055
    have := key w hw
    exact Real.log_le_log (inv_pos.mpr (hp.trans_le this)) (inv_anti₀ hp this)
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, div_le_iff₀ hd]
  calc ∑ w ∈ S, Real.log (Core.finite_place_absolute_value w t)⁻¹ ≤ ∑ w ∈ S, Real.log (Core.finite_place_absolute_value w (n0 : F))⁻¹ :=
        Finset.sum_le_sum step
    _ = ∑ v ∈ S.map ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.mp h⟩,
          Real.log (v (n0 : F))⁻¹ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        show _ = Real.log ((FinitePlace.mk w) (n0 : F))⁻¹
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    _ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := ArithmeticPolynomialSystems.sum_log_inv_places_le _ n0 form_nonneg_of_mem
    _ = _ := mul_comm _ _

end residue_matrix_condition_6.X
