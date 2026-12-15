import Mathlib
import P.LieRepresentationOfAdjointGeneration_M68118
import P.LatticeCountable_M97892
import P.WeierstrassDegreeLe_M60956

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.NumberFieldDerivative

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A

noncomputable section

theorem first_period_ne_zero_5 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

theorem second_period_ne_zero_4 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

section TranslatedThresholdFamily

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

theorem period_eq_basis_combination (i : Fin 4) : Λ.weierstrass_constants i = Λ.L2.ω₁ * Λ.tez_100 i + Λ.L2.ω₂ * Λ.twm_100 i := by
  fin_cases i <;> simp [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.tez_100, PeriodPairCorrespondence.twm_100, PeriodPairCorrespondence.coordinate_product_multilinear, Λ.first_period_eq, Λ.hM1] <;> ring

theorem weierstrass_constant_ne_zero (i : Fin 4) : Λ.weierstrass_constants i ≠ 0 := by
  fin_cases i <;> simp [PeriodPairCorrespondence.weierstrass_constants, first_period_ne_zero_5, second_period_ne_zero_4]

theorem period_parameter_ne_zero : Λ.N ≠ 0 := by
  intro hN
  have dif_105 : Λ.M.det = 0 := by
    have : Λ.M.det.natAbs = 0 := hN
    exact Int.natAbs_eq_zero.mp this
  rw [Matrix.det_fin_two] at dif_105
  have hind := LinearIndependent.pair_iff.mp Λ.L1.indep
  have e0 := Λ.first_period_eq
  have e1 := Λ.hM1
  have hA : ((Λ.M 1 0 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 0 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [dif_105]; simp
    push_cast at this
    linear_combination (-Λ.L2.ω₂) * this
  have hB : ((Λ.M 1 1 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 1 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [dif_105]; simp
    push_cast at this
    linear_combination (Λ.L2.ω₁) * this
  obtain ⟨hlo_156, h_loc_19828⟩ := hind _ _ hA
  obtain ⟨h_loc_5274, hei_103⟩ := hind _ _ hB
  have h_loc_16123 : Λ.M 0 0 = 0 := by exact_mod_cast neg_eq_zero.mp h_loc_19828
  have h_ne_zero_1021 : Λ.M 0 1 = 0 := by exact_mod_cast neg_eq_zero.mp hei_103
  apply first_period_ne_zero_5 Λ.L1
  rw [e0, h_loc_16123, h_ne_zero_1021]
  simp

theorem period_shift_formula (ℓ : ℕ) (hη : (weight_pairing_of_twisted_conjugacy Λ ℓ : ℂ) ≠ 0) (a : ℕ) (w : ℂ) (i : Fin 4) :
    Λ.weierstrass_constants i * dou_100 Λ ℓ i (w / Λ.L2.ω₁) (w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (weight_pairing_of_twisted_conjugacy Λ ℓ : ℂ)) =
      Λ.weierstrass_constants i / 2 + w * (Λ.tez_100 + (a : ℂ) • Λ.twm_100) i := by
  simp only [dou_100, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have wed_100 := weierstrass_constant_ne_zero Λ i
  have h1 := first_period_ne_zero_5 Λ.L2
  have e := period_eq_basis_combination Λ i
  obtain ⟨p, hp⟩ : ∃ p, Λ.weierstrass_constants i = p := ⟨_, rfl⟩
  rw [hp] at wed_100 e ⊢
  subst e
  field_simp
  ring

theorem inv_im_ne_zero_of_pos {z : ℂ} (h : 0 < z.im) : (z⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact div_ne_zero (by linarith) (Complex.normSq_pos.2 hz).ne'

theorem complex_parameter_im_ne_zero (i : Fin 4) : (complex_parameter_tuple Λ i).im ≠ 0 := by
  have h1 := Λ.finite_scale_reduction.1
  have h2 := Λ.exists_germ_transform.1
  fin_cases i
  · simpa [complex_parameter_tuple] using h1.ne'
  · have := inv_im_ne_zero_of_pos h1
    rw [inv_div] at this
    simpa [complex_parameter_tuple] using this
  · simpa [complex_parameter_tuple] using h2.ne'
  · have := inv_im_ne_zero_of_pos h2
    rw [inv_div] at this
    simpa [complex_parameter_tuple] using this

theorem exists_lattice_coordinates (i : Fin 4) (ζ : ℂ) (h : Λ.weierstrass_constants i * ζ ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) :
    ∃ m k : ℤ, ζ = m + k * complex_parameter_tuple Λ i := by
  have a1 := first_period_ne_zero_5 Λ.L1
  have a2 := second_period_ne_zero_4 Λ.L1
  have evr_100 := first_period_ne_zero_5 Λ.L2
  have blm_100 := second_period_ne_zero_4 Λ.L2
  fin_cases i
  · simp only [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [complex_parameter_tuple]
    field_simp
    linear_combination -hmn
  · simp only [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [complex_parameter_tuple]
    field_simp
    linear_combination -hmn
  · simp only [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [complex_parameter_tuple]
    field_simp
    linear_combination -hmn
  · simp only [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [complex_parameter_tuple]
    field_simp
    linear_combination -hmn

theorem complex_component_eq_zero (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) (h_loc_18716 : |ζ.im| ≤ residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ + 2)
    (h : Λ.weierstrass_constants i * ζ ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) : complex_component Λ ℓ i ζ = 0 := by
  obtain ⟨m, k, rfl⟩ := exists_lattice_coordinates Λ i ζ h
  have hτ := complex_parameter_im_ne_zero Λ i
  have has_fderiv_at_im_of_has_deriv_at : ((m : ℂ) + (k : ℂ) * complex_parameter_tuple Λ i).im = (k : ℝ) * (complex_parameter_tuple Λ i).im := by simp
  rw [has_fderiv_at_im_of_has_deriv_at, abs_mul] at h_loc_18716
  have hk : (k.natAbs : ℝ) ≤ (residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ + 2) / |(complex_parameter_tuple Λ i).im| := by
    rw [le_div_iff₀ (abs_pos.2 hτ)]
    simpa [Nat.cast_natAbs, Int.cast_abs] using h_loc_18716
  have valuation_condition_of_analytic_hypotheses : k.natAbs ≤ residue_matrix_condition_6.WeierstrassPolynomials_1.A.is_admissible_complex_vector Λ ℓ i := Nat.le_floor hk
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · have : (Real.pi : ℂ) * ((m : ℂ) + (k : ℂ) * complex_parameter_tuple Λ i - (k : ℂ) * complex_parameter_tuple Λ i) = m * Real.pi := by
      ring
    rw [this, Complex.sin_int_mul_pi]

end TranslatedThresholdFamily

section Num

theorem linear_le_exp_of_threshold {x : ℝ} (hx : 3200 ≤ x) : x ≤ Real.exp (x / 40) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 40) (by linarith)
  nlinarith

theorem auxiliary_product_pow_le_exp {x : ℝ} (hx : 3200 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x / 40) := by
  calc x ^ n ≤ Real.exp (x / 40) ^ n := pow_le_pow_left₀ (by linarith) (linear_le_exp_of_threshold hx) n
    _ = Real.exp (n * x / 40) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem cast_local_model_bound (ℓ : ℕ) : ((LocalModelCompatibility ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
  simp only [LocalModelCompatibility, BoundedTranscendenceData]; push_cast; ring

theorem cast_transcendence_bound (ℓ : ℕ) : ((BoundedTranscendenceData ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 14 := by
  simp only [BoundedTranscendenceData]; push_cast; ring

theorem scale_le_exp_of_log_le {L : ℝ} (hL : 46000 ≤ L) : 2 * 10 ^ 5 * L ^ 28 ≤ Real.exp L := by
  have h_le_6153 := auxiliary_product_pow_le_exp (x := L) (by linarith) 30
  have coefficient_norm_4 : 1 ≤ L := by linarith
  calc 2 * 10 ^ 5 * L ^ 28 ≤ L ^ 2 * L ^ 28 := by gcongr; nlinarith
    _ = L ^ 30 := by ring
    _ ≤ Real.exp (30 * L / 40) := by exact_mod_cast h_le_6153
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem polynomial_mul_exp_le_exp {L N : ℝ} (hL : 46000 ≤ L) (hN : N ≤ Real.exp (L / 26000)) (h_arg_4802 : 0 ≤ N) :
    4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100)) ≤ Real.exp L := by
  have h32 := auxiliary_product_pow_le_exp (x := L) (by linarith) 32
  have coefficient_norm_4 : 1 ≤ L := by linarith
  have hA : 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) ≤ L ^ 32 := by
    have hp : L ≤ L ^ 28 := le_self_pow₀ coefficient_norm_4 (by norm_num)
    have h1 : 1 ≤ L ^ 28 := one_le_pow₀ coefficient_norm_4
    have h3 : (1 + 2 * 10 ^ 5 * L ^ 28 + L) ≤ 3 * 10 ^ 5 * L ^ 28 := by nlinarith
    calc 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))
        ≤ 4 * L * (2 * L * (3 * 10 ^ 5 * L ^ 28)) := by gcongr
      _ = 24 * 10 ^ 5 * L ^ 30 := by ring
      _ ≤ L ^ 2 * L ^ 30 := by gcongr; nlinarith
      _ = L ^ 32 := by ring
  have h_ne_zero_861 : 0 ≤ 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) := by positivity
  calc 4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100))
      = N * (4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))) * Real.exp (L / 100) := by ring
    _ ≤ Real.exp (L / 26000) * L ^ 32 * Real.exp (L / 100) := by gcongr
    _ ≤ Real.exp (L / 26000) * Real.exp (32 * L / 40) * Real.exp (L / 100) := by
        gcongr; exact_mod_cast h32
    _ = Real.exp (L / 26000 + 32 * L / 40 + L / 100) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem local_model_size_bound (ℓ k : ℕ) (hℓ : 46000 ≤ ℓ) (hk : k < LocalModelCompatibility ℓ) :
    (k.factorial : ℝ) * Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ) + 160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ) /
        Real.exp (-(lie_representation_of_adjoint_generation ℓ + ℓ)) ^ k ≤ Real.exp (-(lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / 4)) := by
  have hL : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hT := cast_local_model_bound ℓ
  have hD := cast_transcendence_bound ℓ
  have h_loc_17865 : ((LocalModelCompatibility ℓ : ℕ) : ℝ) ≤ Real.exp ℓ := by rw [hT]; exact scale_le_exp_of_log_le hL
  have h_mem_1543 : (k : ℝ) ≤ LocalModelCompatibility ℓ := by exact_mod_cast hk.le
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := by positivity
  have h_le_5527 : (k.factorial : ℝ) ≤ Real.exp (k * ℓ) := by
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := h1
      _ ≤ Real.exp ℓ ^ k := pow_le_pow_left₀ matrix_comparison_of_local_data (h_mem_1543.trans h_loc_17865) k
      _ = Real.exp (k * ℓ) := by rw [← Real.exp_nat_mul]
  have hR : Real.exp (-(lie_representation_of_adjoint_generation ℓ + ℓ)) ^ k = Real.exp (-(k * (lie_representation_of_adjoint_generation ℓ + ℓ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpos : 0 < Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ) + 160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ) :=
    Real.exp_pos _
  calc (k.factorial : ℝ) * Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ) + 160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ) *
        Real.exp (k * (lie_representation_of_adjoint_generation ℓ + ℓ))
      ≤ Real.exp (k * ℓ) * Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ) + 160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ) *
        Real.exp (k * (lie_representation_of_adjoint_generation ℓ + ℓ)) := by gcongr
    _ = Real.exp (k * (lie_representation_of_adjoint_generation ℓ + 2 * ℓ) - 14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ +
          160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / 4)) := by
        apply Real.exp_le_exp.2
        have hρ : 0 ≤ lie_representation_of_adjoint_generation ℓ + 2 * ℓ := by unfold lie_representation_of_adjoint_generation; positivity
        have h1 : (k : ℝ) * (lie_representation_of_adjoint_generation ℓ + 2 * ℓ) ≤ LocalModelCompatibility ℓ * (lie_representation_of_adjoint_generation ℓ + 2 * ℓ) :=
          mul_le_mul_of_nonneg_right h_mem_1543 hρ
        simp only [lie_representation_of_adjoint_generation, residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates] at h1 ⊢
        rw [hT, hD]
        set L : ℝ := (ℓ : ℝ)
        have coefficient_norm_4 : 1 ≤ L := by linarith
        have h23 : L ^ 23 ≤ L ^ 30 := pow_le_pow_right₀ coefficient_norm_4 (by norm_num)
        have h_loc_21370 : 40 * L ^ 29 ≤ L ^ 30 := by
          have : L ^ 30 = L * L ^ 29 := by ring
          rw [this]; gcongr; linarith
        nlinarith

end Num

section Main

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

theorem period_index_le_exp {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ} {l1 : K1}
    {r : Fin 3 → K1} (H : CubicSplittingHeightData Λ ℓ K1 ι l1 r) : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (period_parameter_ne_zero Λ)
  have exh_100 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ affineHeight_1 l1 := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassHeights.affine_height_nonneg_2 l1
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℚ) (M := K1)).ne'
  have hd := H.hd
  have h0 : lie_residual_commutes l1 Λ.N = 3 * affineHeight_1 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  rw [h0] at hd
  have h_loc_10335 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by nlinarith
  have abv_100 : 6 * (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; exact h_loc_10335
  linarith

end Main

section Proof

theorem inv_period_norm_le {l : ℂ} (Λ : PeriodPairCorrespondence l) (E : ℝ) (h1 : ‖Λ.L1.ω₁‖⁻¹ ≤ E)
    (h2 : ‖Λ.L2.ω₁‖⁻¹ ≤ E) (i : Fin 4) : ‖Λ.weierstrass_constants i‖⁻¹ ≤ E := by
  have r1 := Λ.finite_scale_reduction.2.2
  have r2 := Λ.exists_germ_transform.2.2
  have a1 := first_period_ne_zero_5 Λ.L1
  have evr_100 := first_period_ne_zero_5 Λ.L2
  have bracket_quadratic_form_le : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 a1)] at r1; linarith
  have definable_formula_exists_arrays : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 evr_100)] at r2; linarith
  fin_cases i
  · simpa [PeriodPairCorrespondence.weierstrass_constants] using h1
  · simp only [PeriodPairCorrespondence.weierstrass_constants]
    simpa using (inv_anti₀ (norm_pos_iff.2 a1) bracket_quadratic_form_le).trans h1
  · simpa [PeriodPairCorrespondence.weierstrass_constants] using h2
  · simp only [PeriodPairCorrespondence.weierstrass_constants]
    simpa using (inv_anti₀ (norm_pos_iff.2 evr_100) definable_formula_exists_arrays).trans h2

theorem norm_period_combination_le {l : ℂ} (Λ : PeriodPairCorrespondence l) (a : ℕ) (B : ℝ) (hB : ∀ i j, |(Λ.M i j : ℝ)| ≤ B)
    (hB1 : 1 ≤ B) (i : Fin 4) : ‖(Λ.tez_100 + (a : ℂ) • Λ.twm_100) i‖ ≤ B * (1 + a) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have key : ∀ m n : ℤ, |(m : ℝ)| ≤ B → |(n : ℝ)| ≤ B → ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ B * (1 + a) := by
    intro m n hm hn
    calc ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ ‖(m : ℂ)‖ + ‖(a : ℂ)‖ * ‖(n : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B + a * B := by
          rw [Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]; gcongr
      _ = B * (1 + a) := by ring
  fin_cases i
  · simpa [PeriodPairCorrespondence.tez_100, PeriodPairCorrespondence.twm_100, PeriodPairCorrespondence.coordinate_product_multilinear] using key _ _ (hB 0 0) (hB 0 1)
  · simpa [PeriodPairCorrespondence.tez_100, PeriodPairCorrespondence.twm_100, PeriodPairCorrespondence.coordinate_product_multilinear] using key _ _ (hB 1 0) (hB 1 1)
  · simp [PeriodPairCorrespondence.tez_100, PeriodPairCorrespondence.twm_100, PeriodPairCorrespondence.coordinate_product_multilinear]; nlinarith
  · simp [PeriodPairCorrespondence.tez_100, PeriodPairCorrespondence.twm_100, PeriodPairCorrespondence.coordinate_product_multilinear]; nlinarith

theorem period_error_le_neg_pow (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(20 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ)) ≤ (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.2
  have exh_100 : Real.log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by positivity)
  have hY : 0 ≤ 5 * (ℓ : ℝ) * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ := by unfold residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates; positivity
  nlinarith

set_option maxHeartbeats 400000 in
theorem number_field_estimate_of_local_bounds (h_loc_809 : local_integrality_condition_4) (h2f : period_ratio_bounds_of_cubic_splitting) (h2g : valuation_bound_condition_2) (h_loc_16653 : number_field_differential_condition_8) (h_loc_12920 : four_variable_weierstrass_eval_identity) : number_field_derivation_condition := by
  intro l Λ ℓ K1 _ _ ι l1 r H F exists_weighted_homogeneous_monic_relation h_loc_18716 a ha k hk
  have large_degree := H.large_degree
  have h_le_7570 : 1 ≤ ℓ := le_trans (by norm_num) large_degree
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast large_degree
  have h_ne_zero_134 : (0 : ℝ) < ℓ := by linarith
  obtain ⟨he1, intertwine_transformed_operator⟩ := h_loc_809 l Λ ℓ K1 ι l1 r H
  obtain ⟨-, hf2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := h2g l Λ ℓ K1 ι l1 r H
  have h_le_6503 := period_index_le_exp Λ H
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (period_parameter_ne_zero Λ)
  have h_loc_10277 : (a : ℝ) ≤ LocalModelCompatibility ℓ := by exact_mod_cast ha
  have hT := cast_local_model_bound ℓ
  have adj_101 : (0 : ℝ) ≤ LocalModelCompatibility ℓ := by positivity
  have hB1 : (1 : ℝ) ≤ 2 * Λ.N * ℓ := by nlinarith
  have submodule_independence : (1 : ℝ) ≤ 2 * Λ.N * ℓ * (1 + LocalModelCompatibility ℓ + ℓ) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith)
  obtain ⟨R, h_loc_18331⟩ : ∃ R : ℝ, R = Real.exp (-(lie_representation_of_adjoint_generation ℓ + ℓ)) := ⟨_, rfl⟩
  have hlo_118 : 0 < R := by rw [h_loc_18331]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ / 100) := ⟨_, rfl⟩
  have h_loc_1940 : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at he1 intertwine_transformed_operator
  obtain ⟨padic_matrix_set_transform, h_le_5319⟩ : ∃ padic_matrix_set_transform : ℝ, padic_matrix_set_transform = 2 * Λ.N * ℓ * (1 + LocalModelCompatibility ℓ + ℓ) * E := ⟨_, rfl⟩
  have h_le_5833 : 4 * ℓ * padic_matrix_set_transform ≤ Real.exp ℓ := by
    rw [h_le_5319, hT, hE]; exact polynomial_mul_exp_le_exp hℓ h_le_6503 (by linarith)
  have h_loc_3842 : E ≤ padic_matrix_set_transform := by rw [h_le_5319]; exact le_mul_of_one_le_left h_loc_1940.le submodule_independence
  have h_lt_1281 : 0 < commute_or_bounded_common_multiple ℓ := Real.exp_pos _
  have hrr1 : commute_or_bounded_common_multiple ℓ ≤ 1 := Real.exp_le_one_iff.2 (by unfold lie_representation_of_adjoint_generation; nlinarith)
  have h_loc_7923 : 1 / (4 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hRK : R * padic_matrix_set_transform ≤ 1 / (4 * ℓ) * commute_or_bounded_common_multiple ℓ := by
    have hR' : R = commute_or_bounded_common_multiple ℓ * Real.exp (-ℓ) := by
      rw [h_loc_18331, commute_or_bounded_common_multiple, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-ℓ) * padic_matrix_set_transform ≤ 1 / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp ℓ)⁻¹ * padic_matrix_set_transform * (4 * ℓ) = (4 * ℓ * padic_matrix_set_transform) / Real.exp ℓ := by ring
      rw [this]
      exact div_le_one_of_le₀ h_le_5833 (Real.exp_pos _).le
    rw [hR']
    calc commute_or_bounded_common_multiple ℓ * Real.exp (-ℓ) * padic_matrix_set_transform = commute_or_bounded_common_multiple ℓ * (Real.exp (-ℓ) * padic_matrix_set_transform) := by ring
      _ ≤ commute_or_bounded_common_multiple ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / (4 * ℓ) * commute_or_bounded_common_multiple ℓ := by ring
  have h_le_8474 : R * padic_matrix_set_transform ≤ commute_or_bounded_common_multiple ℓ := hRK.trans (mul_le_of_le_one_left h_lt_1281.le h_loc_7923)
  have h_le_7095 : R * padic_matrix_set_transform ≤ 1 / (4 * ℓ) := hRK.trans (mul_le_of_le_one_right (by positivity) hrr1)
  obtain ⟨subgroup_set_condition, h_loc_16681⟩ : ∃ subgroup_set_condition : ℝ,
      subgroup_set_condition = Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ) + 160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ) :=
    ⟨_, rfl⟩
  have hlt_103 : 0 < weight_pairing_of_twisted_conjugacy Λ ℓ := by
    unfold weight_pairing_of_twisted_conjugacy
    have := norm_pos_iff.2 (first_period_ne_zero_5 Λ.L2)
    positivity
  have hη : (weight_pairing_of_twisted_conjugacy Λ ℓ : ℂ) ≠ 0 := by exact_mod_cast hlt_103.ne'
  have key : ∀ w : ℂ, ‖w‖ ≤ R →
      w ∈ polynomial_differential_expression Λ (fun i => Λ.weierstrass_constants i / 2) (Λ.tez_100 + (a : ℂ) • Λ.twm_100) ∧
      ‖MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => Λ.weierstrass_constants i / 2 + w * (Λ.tez_100 + (a : ℂ) • Λ.twm_100) i)
        (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ subgroup_set_condition := by
    intro w hw
    have h_mem_1416 := period_shift_formula Λ ℓ hη a w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / Λ.L2.ω₁ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (weight_pairing_of_twisted_conjugacy Λ ℓ : ℂ) := ⟨_, rfl⟩
    rw [← ht, ← hs] at h_mem_1416
    have hzt : ∀ i, ‖dou_100 Λ ℓ i t s - 1 / 2‖ ≤ 1 / (4 * ℓ) := by
      intro i
      have h_loc_18471 := weierstrass_constant_ne_zero Λ i
      have hsub : dou_100 Λ ℓ i t s - 1 / 2 = w * (Λ.tez_100 + (a : ℂ) • Λ.twm_100) i / Λ.weierstrass_constants i := by
        have := h_mem_1416 i
        rw [eq_div_iff h_loc_18471]
        linear_combination this
      rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
      have h1 := norm_period_combination_le Λ a (2 * Λ.N * ℓ) hg hB1 i
      have h2 := inv_period_norm_le Λ E he1 intertwine_transformed_operator i
      calc ‖w‖ * ‖(Λ.tez_100 + (a : ℂ) • Λ.twm_100) i‖ * ‖Λ.weierstrass_constants i‖⁻¹
          ≤ R * (2 * Λ.N * ℓ * (1 + a)) * E :=
            mul_le_mul (mul_le_mul hw h1 (norm_nonneg _) hlo_118.le) h2 (by positivity) (by positivity)
        _ = R * (2 * Λ.N * ℓ * (1 + a) * E) := by ring
        _ ≤ R * padic_matrix_set_transform := by
          have h3 : 1 + (a : ℝ) ≤ 1 + LocalModelCompatibility ℓ + ℓ := by linarith
          rw [h_le_5319]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) h_loc_1940.le) hlo_118.le
        _ ≤ 1 / (4 * ℓ) := h_le_7095
    have denominator_mul_height_le_prod : ‖t‖ ≤ commute_or_bounded_common_multiple ℓ := by
      rw [ht, norm_div, div_eq_mul_inv]
      calc ‖w‖ * ‖Λ.L2.ω₁‖⁻¹ ≤ R * E := mul_le_mul hw intertwine_transformed_operator (by positivity) hlo_118.le
        _ ≤ R * padic_matrix_set_transform := by gcongr
        _ ≤ commute_or_bounded_common_multiple ℓ := h_le_8474
    have qua_113 : ‖s‖ ≤ commute_or_bounded_common_multiple ℓ := by
      have h_loc_13140 : ‖(weight_pairing_of_twisted_conjugacy Λ ℓ : ℂ)‖ = ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlt_103.le]; rfl
      have hτ : ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ LocalModelCompatibility ℓ + ℓ := by
        calc ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ‖(a : ℂ)‖ + ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ := norm_sub_le _ _
          _ ≤ LocalModelCompatibility ℓ + ℓ := by rw [Complex.norm_natCast]; linarith
      have hb := norm_pos_iff.2 (first_period_ne_zero_5 Λ.L2)
      have h_loc_6076 : (0 : ℝ) < 2 * Λ.N * ℓ := by linarith
      calc ‖s‖ = ‖w‖ * ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ * (2 * Λ.N * ℓ) * ‖Λ.L2.ω₁‖⁻¹ := by
            rw [hs, norm_div, norm_mul, h_loc_13140]; field_simp
        _ ≤ R * (LocalModelCompatibility ℓ + ℓ) * (2 * Λ.N * ℓ) * E := by gcongr
        _ = R * (2 * Λ.N * ℓ * (LocalModelCompatibility ℓ + ℓ) * E) := by ring
        _ ≤ R * padic_matrix_set_transform := by
          have h3 : (LocalModelCompatibility ℓ : ℝ) + ℓ ≤ 1 + LocalModelCompatibility ℓ + ℓ := by linarith
          rw [h_le_5319]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) h_loc_1940.le) hlo_118.le
        _ ≤ commute_or_bounded_common_multiple ℓ := h_le_8474
    have hS : ∀ i, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ)) ≤
        ‖complex_component Λ ℓ i (dou_100 Λ ℓ i t s)‖ :=
      fun i => (period_error_le_neg_pow ℓ h_le_7570).trans (h_loc_16653 l Λ ℓ K1 ι l1 r H i _ (hzt i))
    have hoff : ∀ i, Λ.weierstrass_constants i * dou_100 Λ ℓ i t s ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
      intro i hm
      have hY : 1 / (4 * (ℓ : ℝ)) ≤ residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ + 2 := by
        have : 0 ≤ residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ := by unfold residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates; positivity
        linarith
      have has_fderiv_at_im_of_has_deriv_at : |(dou_100 Λ ℓ i t s).im| ≤ residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ + 2 := by
        have e1 : (dou_100 Λ ℓ i t s - 1 / 2).im = (dou_100 Λ ℓ i t s).im := by simp
        have := Complex.abs_im_le_norm (dou_100 Λ ℓ i t s - 1 / 2)
        rw [e1] at this
        linarith [hzt i]
      have h0 := complex_component_eq_zero Λ ℓ i _ has_fderiv_at_im_of_has_deriv_at hm
      have := hS i
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    refine ⟨?_, ?_⟩
    · simp only [polynomial_differential_expression, Set.mem_ofPred_eq]
      intro i
      rw [← h_mem_1416 i]
      exact hoff i
    · have heq := h_loc_12920 l Λ ℓ F t s exists_weighted_homogeneous_monic_relation hoff
      have hG : MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => Λ.weierstrass_constants i / 2 + w * (Λ.tez_100 + (a : ℂ) • Λ.twm_100) i)
            (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F)) =
          MvPolynomial.aeval (Λ.exists_bounded_degree_map fun i => Λ.weierstrass_constants i * dou_100 Λ ℓ i t s)
            (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F)) := by
        have hf : (fun i => Λ.weierstrass_constants i / 2 + w * (Λ.tez_100 + (a : ℂ) • Λ.twm_100) i) =
            fun i => Λ.weierstrass_constants i * dou_100 Λ ℓ i t s := funext fun i => (h_mem_1416 i).symm
        rw [hf]
        rfl
      rw [hG]
      have hp0 : 0 < Real.exp (-(160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ)) := Real.exp_pos _
      have hP : Real.exp (-(160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ)) ≤
          ‖∏ i, complex_component Λ ℓ i (dou_100 Λ ℓ i t s) ^ (2 * BoundedTranscendenceData ℓ)‖ := by
        rw [norm_prod]
        simp_rw [norm_pow]
        calc Real.exp (-(160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ))
            = ∏ _i : Fin 4, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ)) ^ (2 * BoundedTranscendenceData ℓ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                ← Real.exp_nat_mul]
              congr 1; push_cast; ring
          _ ≤ ∏ i, ‖complex_component Λ ℓ i (dou_100 Λ ℓ i t s)‖ ^ (2 * BoundedTranscendenceData ℓ) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity)
                (fun i _ => pow_le_pow_left₀ (by positivity) (hS i) _)
      have h_loc_10227 := h_loc_18716 t s denominator_mul_height_le_prod qua_113
      rw [heq, norm_mul] at h_loc_10227
      have h_lt_117 := lt_of_lt_of_le hp0 hP
      calc _ ≤ Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ)) /
              ‖∏ i, complex_component Λ ℓ i (dou_100 Λ ℓ i t s) ^ (2 * BoundedTranscendenceData ℓ)‖ := by
            rw [le_div_iff₀ h_lt_117]; linarith
        _ ≤ Real.exp (-(14 / 10 * lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ)) /
              Real.exp (-(160 * (ℓ : ℝ) ^ 2 * residue_matrix_condition_6.WeierstrassPolynomials_1.A.weierstrass_coordinates ℓ * BoundedTranscendenceData ℓ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hp0 hP
        _ = subgroup_set_condition := by rw [h_loc_16681, ← Real.exp_sub]; congr 1; ring
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ polynomial_differential_expression Λ (fun i => Λ.weierstrass_constants i / 2) (Λ.tez_100 + (a : ℂ) • Λ.twm_100) :=
    fun w hw => (key w (mem_closedBall_zero_iff.1 hw)).1
  have hdc : DiffContOnCl ℂ (fun w => MvPolynomial.eval
      (Λ.exists_bounded_degree_map fun i => Λ.weierstrass_constants i / 2 + w * (Λ.tez_100 + (a : ℂ) • Λ.twm_100) i)
      (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F))) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hlo_118.ne']
    exact (differentiable_polynomial_along_line_1 Λ (fun i => Λ.weierstrass_constants i / 2) (Λ.tez_100 + (a : ℂ) • Λ.twm_100) _).mono hsub
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖MvPolynomial.eval
      (Λ.exists_bounded_degree_map fun i => Λ.weierstrass_constants i / 2 + w * (Λ.tez_100 + (a : ℂ) • Λ.twm_100) i)
      (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ subgroup_set_condition :=
    fun w hw => (key w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le)).2
  have h_loc_17199 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hlo_118 hdc hC
  have length_condition : recursive_weight_bound Λ F a k = iteratedDeriv k (fun w => MvPolynomial.eval
      (Λ.exists_bounded_degree_map fun i => Λ.weierstrass_constants i / 2 + w * (Λ.tez_100 + (a : ℂ) • Λ.twm_100) i)
      (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F))) 0 := by
    rw [eval_line_substitution Λ (fun i => Λ.weierstrass_constants i / 2) (Λ.tez_100 + (a : ℂ) • Λ.twm_100) _ k 0
      (hsub (Metric.mem_closedBall_self hlo_118.le))]
    simp [recursive_weight_bound, PeriodPairCorrespondence.ad_sq_sub_two_i_smul_ad_eq_zero]
  rw [length_condition]
  refine h_loc_17199.trans ?_
  rw [h_loc_16681, h_loc_18331]
  exact local_model_size_bound ℓ k large_degree hk

end Proof

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.NumberFieldDerivative
