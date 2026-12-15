import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.ApproximateTranslationWeightBound_M48846
import P.FiniteMonomialFamilyBound_M31320

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

namespace siegel_height_transfer

open ComplexArithmetic.K NumberField Height Module IntermediateField

variable {L : Type} [Field L] [NumberField L]

theorem phase_pow_eq_neg_one : ex (1 / 64) ^ 64 = -1 := by
  rw [ex, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem phase_integral : IsIntegral ℚ (ex (1 / 64)) :=
  ⟨Polynomial.X ^ 64 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, phase_pow_eq_neg_one,
      neg_add_cancel]⟩

theorem finrank_adjoin_root_of_unity_le : finrank ℚ ℚ⟮ex (1 / 64)⟯ ≤ 64 := by
  rw [IntermediateField.adjoin.finrank phase_integral]
  have h := minpoly.min ℚ (ex (1 / 64)) (Polynomial.monic_X_pow_add_C (1 : ℚ) (n := 64) (by norm_num))
    (by rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, phase_pow_eq_neg_one, neg_add_cancel])
  rw [Polynomial.degree_X_pow_add_C (by norm_num)] at h
  exact Polynomial.natDegree_le_of_degree_le h

theorem exists_extension_with_root_of_unity (i : L →+* ℂ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
    (f : L →+* K) (ζ : K), (∀ a, j (f a) = i a) ∧ j ζ = ex (1 / 64) ∧ finrank ℚ K ≤ 64 * finrank ℚ L := by
  let R := i.toRatAlgHom.fieldRange
  have projection_relations_vanish : L ≃ₗ[ℚ] R := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv
  have := projection_relations_vanish.finiteDimensional
  have := IntermediateField.adjoin.finiteDimensional phase_integral
  let E := R ⊔ ℚ⟮ex (1 / 64)⟯
  have even_coordinate_form : finrank ℚ E ≤ 64 * finrank ℚ L := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [← projection_relations_vanish.finrank_eq, mul_comm]
    exact Nat.mul_le_mul_right _ finrank_adjoin_root_of_unity_le
  refine ⟨E, inferInstance, .of_module_finite ℚ _, E.val.toRingHom,
    i.codRestrict E fun a => (le_sup_left : R ≤ E) ⟨a, rfl⟩,
    ⟨ex (1 / 64), (le_sup_right : ℚ⟮ex (1 / 64)⟯ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ _)⟩,
    fun _ => rfl, rfl, even_coordinate_form⟩

theorem log_height_alg_equiv {K F ι : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Fintype ι]
    (e : K ≃ₐ[ℚ] F) (y : ι → K) : logHeight (fun c => e (y c)) = logHeight y := by
  have k := ind_102.HeightAxioms.normalized_log_height_map_1 e.toRingEquiv.toRingHom y
  rw [← e.toLinearEquiv.finrank_eq] at k
  have : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  exact (div_left_inj' this).1 k

theorem log_height_map_le {K ι : Type} [Field K] [NumberField K] [Fintype ι] (f : L →+* K) (y : ι → L)
    (hK : finrank ℚ K ≤ 64 * finrank ℚ L) : logHeight (fun c => f (y c)) ≤ 64 * logHeight y := by
  have k := ind_102.HeightAxioms.normalized_log_height_map_1 f y
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h₀ : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
  rw [div_eq_div_iff d₁.ne' d₀.ne'] at k
  have hK' : (finrank ℚ K : ℝ) ≤ 64 * finrank ℚ L := by exact_mod_cast hK
  refine le_of_mul_le_mul_right ?_ d₀
  rw [k]
  have := mul_le_mul_of_nonneg_right hK' h₀
  linarith

end siegel_height_transfer

open siegel_height_transfer Module Height

theorem siegel_height_transfer_holds : siegel_height_transfer := by
  intro g Ω L _ _ i y hy
  obtain ⟨K, _, _, j, f, ζ, hf, hζ, hK⟩ := exists_extension_with_root_of_unity i
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := hy
  let z : AlgebraicPeriodData g 8 K := ⟨Ω.1, j, fun c => f (y c), Ω.2, ⟨ζ, by rw [hζ]; norm_num⟩,
    ⟨κ, infinite_place_bounds_1, by rw [e]; ext c; simp [hf]⟩⟩
  obtain ⟨y', κ', e', hy'⟩ := z.exists_theta_constant_height_bound (by norm_num) dvd_rfl
  let φ : K →ₐ[ℚ] AbelianSetting_1.Algebraic_1 := IsAlgClosed.lift
  let F : AbelianSetting_1.Ground_1 := φ.fieldRange
  let upper_half_plane_twist : K ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField φ
  have := upper_half_plane_twist.toLinearEquiv.finiteDimensional
  have : NumberField F := { }
  refine ⟨F, this, j.comp upper_half_plane_twist.symm.toRingEquiv.toRingHom, fun c => upper_half_plane_twist (y' c), κ', ?_, ?_, ?_⟩
  · change NumberFieldEmbeddings_1.theta_constant Ω.1 = _
    rw [e']
    ext c
    simp [z]
  · rw [← upper_half_plane_twist.toLinearEquiv.finrank_eq]
    omega
  · rw [log_height_alg_equiv]
    refine hy'.trans ((log_height_map_le f y hK).trans ?_)
    have : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
    linarith

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
