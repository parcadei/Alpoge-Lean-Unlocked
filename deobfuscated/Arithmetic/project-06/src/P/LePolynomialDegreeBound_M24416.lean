import P.DegreeAndHeightBound_M11366
import P.ExistsBoundedPrincipalMultiple_M21689
import P.ValuationCoordinateBounds_M95235
import P.WeightedSumOnCountFibre_M77658
import P.NumberFieldExtensionHolds_M72914
import P.HeightMulLe_M97662
import P.FinsuppWeightBound_M21696

noncomputable section
namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField Polynomial Ari_102 IsDedekindDomain
open D (aeval_section_eq_inv_smul)
open translated_modular_norm (lie_hom_of_commutator)
open AllDegreesForm_1 (logarithmic_field_height log_residue_norm arithmetic_polynomial_bound_condition_1 one_le_logarithmic_field_height log_residue_norm_le witt_weight_filtration_estimate log_discriminant_nonneg_3)

theorem le_polynomial_degree_bound_2 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : 30 * a * N ^ 2 * 1 ≤ polynomial_degree_bound_1 a N := by
  unfold polynomial_degree_bound_1
  rw [mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow two_ne_zero a))
    (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem height_le_height_add_nat_add_field_height {F : Type} [Field F] [NumberField F] (t : F) {j : ℕ} (hj : j ≤ Module.finrank ℚ F) :
    AbcStatement_1.ht t ≤ AbcStatement_1.ht (t + j) + logarithmic_field_height F := by
  have h₁ := ideal_factorization_condition_2.ht_add_le (t + j) (-(j : F))
  have h₂ : AbcStatement_1.ht (-(j : F)) = AbcStatement_1.ht (j : F) := by unfold AbcStatement_1.ht; rw [Height.logHeight₁_neg]
  have h₃ : Real.log j ≤ Real.log (Module.finrank ℚ F) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj)
  rw [add_neg_cancel_right, h₂] at h₁
  unfold logarithmic_field_height
  linarith [ideal_factorization_condition_2.ht_nat_cast_le_log (F := F) j, log_discriminant_nonneg_3 F]

theorem weighted_integral_coordinates_bound (hE : witt_polynomial_nonvanishing_condition) {a N l Q : ℕ} {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hC : ∀ J, T ≤ J → arithmetic_polynomial_bound_condition_1 F (Fin 5) (Fin 2) 2 1 (polynomial_degree_bound_1 a N) Q J)
    (ha : 1 ≤ a) (hN : 2 ≤ N) {rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]} {x y w u1 mem_subfield_of_algebraic_sequence m0 M : 𝓞 F}
    {B Λ h μ : ℝ} (hB : 100 ≤ B) (h_le_4055 : 1 ≤ Λ) (n₃ : 8 * B ^ 2 * Λ ≤ h) (n₄ : Q * (2 * Λ) ≤ h) (h_loc_10177 : T ≤ h)
    (h_loc_12207 : (galois_double_theta_translate a N : ℝ) + 1 ≤ B ^ 2) (h_le_3745 : B ≤ (polynomial_degree_bound_1 a N : ℝ)) (h_loc_13275 : 20 * μ ≤ B) (h_loc_9494 : (a : ℝ) ≤ μ)
    (variable_degree_and_coeff_le : lie_hom_of_commutator x ≤ h + Λ) (auxiliary_polynomial_substitution_1 : lie_hom_of_commutator y ≤ a * (h + 3 * Λ))
    (ope_100 : 2 * N * lie_hom_of_commutator w ≤ h + Λ) (finite_count_bound_holds : lie_hom_of_commutator u1 ≤ h + Λ) (matrix_condition_of_field_data : lie_hom_of_commutator mem_subfield_of_algebraic_sequence ≤ h + Λ)
    (h_arg_719 : h - 1 ≤ log_residue_norm x)
    (hρ : ∀ q, (lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧ (∀ m, lie_hom_of_commutator ((lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0 q).coeff m) ≤ 2 * Λ) ∧
      MvPolynomial.eval ![x, y, w, u1, mem_subfield_of_algebraic_sequence] (lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0 q) = 0)
    (hx0 : x ≠ 0) (first_period_eq : M ≠ 0) (sM : lie_hom_of_commutator M ≤ h + B * (h + Λ))
    (hp : ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), IsUnit (σ M) → N < p →
      Num_100 a N l p (rational_matrix_algebra_extension_condition.map (mapRingHom σ)) (σ m0) fun i => σ (![x, y, w, u1, mem_subfield_of_algebraic_sequence] i)) : False := by
  obtain ⟨k₁, -, -, -, -, h_loc_502, h_loc_11798, -⟩ := pairing_degree_bounds ha hN le_rfl
  have k₄ := le_polynomial_degree_bound_2 ha hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_le_7153 : 8 * Λ ≤ h := by
    have : Λ ≤ B ^ 2 * Λ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have h0 : 0 < h := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have h_loc_12434 : h ≤ μ * h := le_mul_of_one_le_left h0.le hμ1
  have blo_104 : 0 < 10 * μ * h := by positivity
  have h_le_3261 : h ≤ 10 * μ * h := by linarith
  have h_loc_15008 := rational_parameter_estimate h_le_4055 n₃ (Nat.cast_nonneg (galois_double_theta_translate a N)) h_loc_12207 le_rfl hμ1 (h_loc_13275.trans h_le_3745)
    ((one_mul _).trans_le h_arg_719)
  rw [one_mul] at h_loc_15008
  set τ := (h + 3 * Λ) / (10 * μ * h) with hτ
  have h_le_4907 : 0 ≤ τ := by positivity
  have h_le_7537 : τ * (10 * μ * h) = h + 3 * Λ := div_mul_cancel₀ _ blo_104.ne'
  have h_le_3766 : τ * μ ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right ?_ h0
    have : τ * μ * h = (h + 3 * Λ) / 10 := by rw [← h_le_7537]; ring
    linarith
  have hsize : ∀ (c v : ℝ), c ≤ μ → v ≤ c * (h + 3 * Λ) → v ≤ τ * c * (10 * μ * h) ∧ τ * c ≤ 1 / 4 :=
    fun c v hc hvc => ⟨by rw [mul_right_comm, h_le_7537, mul_comm]; exact hvc,
      (mul_le_mul_of_nonneg_left hc h_le_4907).trans h_le_3766⟩
  have hMk : lie_hom_of_commutator M ≤ (polynomial_degree_bound_1 a N : ℝ) * (10 * μ * h) := by
    have b₁ : B * (h + Λ) ≤ B * (2 * h) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b₂ : h ≤ B * h := le_mul_of_one_le_left h0.le (by linarith)
    have b₃ : B * (10 * h) ≤ (polynomial_degree_bound_1 a N : ℝ) * (10 * μ * h) :=
      mul_le_mul h_le_3745 (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨p, hpp, σ, h_loc_18412, hkp, h_mem_816⟩ := hC (10 * μ * h) (h_loc_10177.trans h_le_3261) ![x, y, w, u1, mem_subfield_of_algebraic_sequence] (lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0) (fun _ => 0)
    (fun _ => galois_double_theta_translate a N + 1) (fun i => τ * wt a N i) (fun _ => galois_double_theta_translate a N * τ) M
    (fun i => by
      fin_cases i
      · exact hsize 1 (lie_hom_of_commutator x) hμ1 (by linarith)
      · exact hsize a (lie_hom_of_commutator y) h_loc_9494 auxiliary_polynomial_substitution_1
      · refine hsize (1 / (2 * N)) (lie_hom_of_commutator w) (le_trans (by rw [div_le_one (by linarith)]; linarith) hμ1) ?_
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith
      · exact hsize 1 (lie_hom_of_commutator u1) hμ1 (by linarith)
      · exact hsize 1 (lie_hom_of_commutator mem_subfield_of_algebraic_sequence) hμ1 (by linarith))
    (fun q => ⟨⟨(hρ q).1.trans (h_loc_502.trans k₄), fun m => le_trans (mul_le_mul_of_nonneg_left
      ((hρ q).2.1 m) hQ) (n₄.trans h_le_3261)⟩, (hρ q).2.2⟩)
    (fun _ _ => ⟨k₁, hx0, by positivity,
      by rw [Nat.cast_add_one]; exact h_loc_15008⟩) first_period_eq ((log_residue_norm_le M).trans hMk)
  obtain ⟨P, h₁, h₂, h₃, eva_108⟩ := hE a N l p hkp _ _ _ (hp p σ h_loc_18412 (lt_of_le_of_lt (h_loc_11798.trans k₄) hkp))
  simp only [multivariate_polynomial_estimate_2 a N _ _ σ rational_matrix_algebra_extension_condition m0] at h₃
  exact eva_108 (h_mem_816 P (witt_weight_filtration_estimate h₁ (mul_comm τ (galois_double_theta_translate a N : ℝ) ▸ D.weight_filtration_scale h_le_4907 h₂) h₃))

theorem weighted_submodule_of_projective_image (hM : ProjectiveImageCriterion) (hE : witt_polynomial_nonvanishing_condition) : weighted_submodule_criterion := by
  intro a N l Q F _ _ G S s t T hJ₀ hC hD hirr hst wed_100
  obtain ⟨Y, hY⟩ : ∃ Y, Y = bivariate_height G + Real.log (l + 1) + logarithmic_field_height F + prime_support_weight S := ⟨_, rfl⟩
  rw [← hY]
  by_contra hlt
  rw [not_le] at hlt
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨-, hB0, weight_le, h_le_952, h_le_2249, hBN, h_loc_12207, -, h_loc_13275⟩ := valuation_coordinate_bounds ha hN le_rfl
  have h_le_3745 : exists_valuation_adapted_coordinates a N 1 ≤ (polynomial_degree_bound_1 a N : ℝ) := by unfold exists_valuation_adapted_coordinates; exact_mod_cast le_polynomial_degree_bound_2 ha hN
  simp only [Nat.cast_one, mul_one] at weight_le h_le_2249
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h_loc_9494 : (a : ℝ) ≤ ((max a 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left a 1
  have y₁ : 0 ≤ bivariate_height G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have y₂ : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have y₃ := one_le_logarithmic_field_height (F := F)
  have y₄ : 0 ≤ prime_support_weight S :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨rational_matrix_algebra_extension_condition, j, s', h_loc_20222, h_loc_20039, h_arg_11676, noe_100, exists_ad_nilpotent_eigenvector_of_row_pairings, hj, hφ⟩ := hM a N l F G s t hD hirr hst
  obtain ⟨x, w, u1, mem_subfield_of_algebraic_sequence, m0, hx, hx0, hw0, hm0, h_loc_9115, variable_degree_and_coeff_le, ope_100, finite_count_bound_holds, matrix_condition_of_field_data, cont_diff_at_smul_fderiv_apply, h_arg_719⟩ :=
    invariant_pair_family_exists (2 * N) F S (t + j) Y (by omega) hφ
      (fun v h_mem_1658 => (Valuation.map_add _ _ _).trans (max_le (wed_100 v h_mem_1658) (by
        simpa using v.valuation_le_one (K := F) (j : 𝓞 F)))) (by linarith)
  have hsub := height_le_height_add_nat_add_field_height t hj
  have scaled_root_bound := fun Λ h₁ h₂ => derivative_resultant_height_estimate degree_and_height_bound number_field_extension_holds ha hN h_loc_20222 (Λ := Λ) h₁ h₂ h_loc_20039.ne (t := t + j)
  have h_loc_11950 := fun Λ L h₁ => number_field_ideal_factorization_holds a N F rational_matrix_algebra_extension_condition s' (t + j) x w u1 mem_subfield_of_algebraic_sequence m0 Λ L ha hN h_loc_20222 h₁ exists_ad_nilpotent_eigenvector_of_row_pairings hx h_loc_9115
  have hlo_168 := fun z Λ L => iterated_derivative_bound_holds a N 0 F rational_matrix_algebra_extension_condition m0 z Λ L h_loc_20222 h_loc_20039 h_arg_11676
  generalize AbcStatement_1.ht (t + j) = h at variable_degree_and_coeff_le ope_100 finite_count_bound_holds matrix_condition_of_field_data h_arg_719 hsub scaled_root_bound
  generalize ((max a 1 : ℕ) : ℝ) = μ at h_loc_13275 h_loc_9494
  generalize exists_valuation_adapted_coordinates a N 1 = B at hlt hB0 weight_le h_le_952 h_le_2249 hBN h_loc_12207 h_le_3745 h_loc_13275 noe_100 hlo_168 h_loc_11950 scaled_root_bound
  have hB : 100 ≤ B := by linarith
  have h_le_6454 : 1 ≤ Y := by linarith
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hh : B ^ 17 * (Q + 1) * Y + T ≤ h := by
    have a₂ : Y ≤ B ^ 17 * (Q + 1) * Y :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
    have a₃ : 100 * (B ^ 17 * (Q + 1) * Y) ≤ B ^ 18 * (Q + 1) * Y := by
      rw [show B ^ 18 * (Q + 1) * Y = B * (B ^ 17 * (Q + 1) * Y) by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  obtain ⟨n₁, n₂, n₃, n₄, h_le_2987, h_le_2583⟩ := scaled_product_bounds hB h_le_6454 hQ (show B ^ 17 * (Q + 1) * Y ≤ h by linarith)
  have h_loc_10177 : T ≤ h := le_trans (le_add_of_nonneg_left (by positivity)) hh
  have homogeneous_pred : 10 * ((2 * N : ℕ) : ℝ) * Y ≤ B ^ 3 * Y :=
    (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ three_ne_zero hB0 weight_le) (by linarith)).trans n₁
  have hbd' : has_normalized_inverse_data rational_matrix_algebra_extension_condition (B ^ 3 * Y) := fun i j =>
    (noe_100 i j).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h_le_4272 : Y ≤ B ^ 3 * Y := (le_mul_of_one_le_left (by linarith) (by linarith)).trans n₁
  generalize B ^ 3 * Y = Λ at n₁ n₂ n₃ n₄ h_le_2987 h_le_2583 homogeneous_pred hbd' h_le_4272
  have h_le_4055 : 1 ≤ Λ := by linarith
  have hdisc : (isi_100 (up rational_matrix_algebra_extension_condition) (derivative (up rational_matrix_algebra_extension_condition))).eval (t + j) ≠ 0 := fun h' => by
    have b₁ := scaled_root_bound Λ hbd' (by linarith) h'
    have b₂ := mul_le_mul_of_nonneg_right h_le_952 (show 0 ≤ 1 + B ^ 4 * (1 + 2 * Λ) by positivity)
    linarith
  push_cast at ope_100
  have h_le_5661 : lie_hom_of_commutator x ≤ h + Λ := by linarith
  have h_le_2242 : 2 * N * lie_hom_of_commutator w ≤ h + Λ := by push_cast at homogeneous_pred; linarith
  obtain ⟨y, auxiliary_polynomial_substitution_1, hρ⟩ := h_loc_11950 Λ (h + Λ) hbd' h_le_5661 h_le_2242 (by linarith)
  have hquot : (x : F) / (w : F) ^ (2 * N) = t + j := by
    rw [hx, mul_div_cancel_right₀ _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 hw0))]
  obtain ⟨M, first_period_eq, sM, hp⟩ := hlo_168 ![x, y, w, u1, mem_subfield_of_algebraic_sequence] Λ (h + Λ) hbd' (by simp; linarith) (by linarith) h_le_5661 h_le_2242 hx0 hw0 hm0
    (by change eval ((x : F) / (w : F) ^ (2 * N)) _ ≠ 0; rw [hquot]; exact hdisc) fun q => (hρ q).2.2
  have hya : 2 * Λ ≤ a * (2 * Λ) := le_mul_of_one_le_left (by linarith) ha'
  exact weighted_integral_coordinates_bound hE hC ha hN hB h_le_4055 n₃ n₄ h_loc_10177 h_loc_12207 h_le_3745 h_loc_13275 h_loc_9494 h_le_5661 (by linarith) h_le_2242
    (by linarith) (by linarith) h_arg_719
    (fun q => ⟨(hρ q).1, fun m => ((hρ q).2.1 m).trans (by linarith), (hρ q).2.2⟩) hx0 first_period_eq (by linarith) hp

end w_arith.IntegralPoints_1.AllDegrees_1
