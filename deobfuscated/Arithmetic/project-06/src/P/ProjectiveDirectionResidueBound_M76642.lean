import P.LogFieldHeightLeFieldTerm_M65108
import P.IntegralPolynomialSpecializationEstima_M96639

namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm
open AllDegreesForm_1

theorem polynomial_estimate_of_degree_bounds {cd cp : ℕ → ℕ → ℕ} {B : ℕ} (hD : integral_coefficient_bound cd) (hS : bounded_exceptional_element_for_witt_reduction cp)
    (hA : witt_polynomial_nonvanishing_condition) {a N : ℕ} {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * fieldTerm_1 F ≤ J → arithmetic_polynomial_bound_condition_1 F (Fin 5) (Fin 2) 2 1 (polynomial_degree_bound_1 a N) B J) (ha : 1 ≤ a) (hN : 2 ≤ N)
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} {Λ L h : ℝ} {m₀ : 𝓞 F}
    {z : Fin 5 → 𝓞 F} (hID : IntegralSingularChart a N Λ G α β lam) (hΛ : Λ ≤ L) (coefficient_norm_4 : 1 ≤ L)
    (h_loc_11712 : ArithmeticCoordinateBounds a N L G h m₀ z)
    (hh : 4 * ((polynomial_degree_bound_1 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1)) * L ≤ h)
    (h_le_2507 : B * fieldTerm_1 F ≤ 2 * h) : False := by
  have form_nonneg_of_mem := bidegree_succ_le_size_bound a N
  have h_le_5630 : 16 * a ≤ polynomial_degree_bound_1 a N := by
    have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold polynomial_degree_bound_1
    nlinarith
  have hwk : a * N ^ 2 + 1 ≤ polynomial_degree_bound_1 a N := by
    have h1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold polynomial_degree_bound_1
    nlinarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (cd a N : ℝ) + cp a N := by positivity
  obtain ⟨blo_104, h_loc_25219, h_loc_12207, hca, hγ, h_loc_9014⟩ := scaled_parameter_bounds (w := a * N ^ 2 + 1) (h := h) (L := L)
    (B := (B : ℝ)) (D := (cd a N : ℝ) + cp a N) ha h_le_5630 form_nonneg_of_mem hwk hB0 hD0 coefficient_norm_4 hh
  obtain ⟨J, h_loc_12285⟩ : ∃ J : ℝ, J = 8 * a * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h + L) / J := ⟨_, rfl⟩
  rw [← h_loc_12285] at blo_104 h_loc_12207 h_loc_9014 hca hγ
  rw [← hc] at hca hγ
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) blo_104.le
  have h_loc_7048 : c * J = h + L := by rw [hc]; exact div_mul_cancel₀ _ blo_104.ne'
  have h_le_766 : B * fieldTerm_1 F ≤ J := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have log_height_linear_family : 0 ≤ h := by linarith
    rw [h_loc_12285]
    nlinarith
  obtain ⟨E₁, h_loc_9427, h_arg_4505, h_arg_8695⟩ := hD a N F G α β lam Λ hID
  obtain ⟨E₂, h_loc_11752, h_arg_8576, h_arg_7119⟩ := hS a N F G L h m₀ z (hID.toIntegralCoefficientBounds.mono hΛ) h_loc_11712
  have h_loc_4318 := hC J h_le_766
  have hz : ∀ l, lie_hom_of_commutator (z l) ≤ c * wt a l * J ∧ c * wt a l ≤ 1 / 4 := fun l => by
    refine ⟨?_, ?_⟩
    · calc lie_hom_of_commutator (z l) ≤ wt a l * (h + L) := h_loc_11712.size l
        _ = c * wt a l * J := by rw [← h_loc_7048]; ring
    · have := mul_le_mul_of_nonneg_left (finsupp_weight_bound ha l) hc0
      linarith
  have hρ : ∀ i, integral_polynomial_height_condition (polynomial_degree_bound_1 a N) B J (lie_representation_of_adjoint_generation G m₀ i) ∧ MvPolynomial.eval z (lie_representation_of_adjoint_generation G m₀ i) = 0 :=
    fun i => ⟨⟨(h_loc_11712.rel i).1, fun m => le_trans (mul_le_mul_of_nonneg_left ((h_loc_11712.rel i).2.1 m) hB0) h_loc_12207⟩,
      (h_loc_11712.rel i).2.2⟩
  have h_loc_5752 : ∀ j < 1, (fun _ => degree_sum_le_cubic_bound a N + 1) j ≤ polynomial_degree_bound_1 a N ∧ z ((fun _ => (0 : Fin 5)) j) ≠ 0 ∧
      0 ≤ (fun _ => c * degree_sum_le_cubic_bound a N) j ∧ (fun _ => c * degree_sum_le_cubic_bound a N) j + 1 / (polynomial_degree_bound_1 a N : ℝ) ≤
        ((fun _ => degree_sum_le_cubic_bound a N + 1) j : ℕ) * (log_residue_norm (z ((fun _ => (0 : Fin 5)) j)) / J) := fun j _ => by
    refine ⟨form_nonneg_of_mem, h_loc_11712.ne.2, by positivity, le_trans hγ ?_⟩
    gcongr
    exact h_loc_11712.norm
  have hMk : log_residue_norm (E₁ * E₂) ≤ polynomial_degree_bound_1 a N * J := by
    have h1 := log_residue_norm_le (E₁ * E₂)
    have h2 := w_arith.F.NumberFieldIntegers_1.height_prod_le_add E₁ E₂
    have h4 : 1 + Λ ≤ 1 + L := by linarith
    have h3 : (cd a N : ℝ) * (1 + Λ) ≤ cd a N * (1 + L) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    push_cast at h_loc_9014 h_arg_8576
    linarith
  obtain ⟨p, hp, σ, hu, hkp, h_loc_5765⟩ := h_loc_4318 z (lie_representation_of_adjoint_generation G m₀) (fun _ => 0) (fun _ => degree_sum_le_cubic_bound a N + 1)
    (fun l => c * wt a l) (fun _ => c * degree_sum_le_cubic_bound a N) (E₁ * E₂) hz hρ h_loc_5752 (mul_ne_zero h_loc_9427 h_loc_11752) hMk
  rw [map_mul, IsUnit.mul_iff] at hu
  have h_loc_18421 := h_arg_8695 p σ hu.1 hkp
  obtain ⟨hne_107, hei_103, hxz, hx0, hm0⟩ := h_arg_7119 p σ hu.2
  obtain ⟨Q, h_loc_3705, h_mem_1677, h_loc_25165, h_ne_zero_983⟩ := hA a N p hkp (G.map (MvPolynomial.map σ)) (σ m₀) (fun l => σ (z l))
    _ _ _ hne_107 h_loc_18421 hei_103 hxz hx0 hm0 fun q => eval_adjoint_map σ m₀ z q (h_loc_11712.rel q).2.2
  apply h_ne_zero_983
  apply h_loc_5765 Q
  simp only [map_binary_specialization] at h_loc_25165
  exact witt_weight_filtration_estimate h_loc_3705 (weight_filtration_scale hc0 h_mem_1677) h_loc_25165

theorem projective_direction_residue_bound {cm cartier_operator_of_perfect_field cd cp : ℕ → ℕ → ℕ} {B a N : ℕ} (hM : coefficient_growth_condition_2 cm) (hQ : WeierstrassLevelStructure cartier_operator_of_perfect_field)
    (hD : integral_coefficient_bound cd) (hS : bounded_exceptional_element_for_witt_reduction cp) (hA : witt_polynomial_nonvanishing_condition) {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * fieldTerm_1 F ≤ J → arithmetic_polynomial_bound_condition_1 F (Fin 5) (Fin 2) 2 1 (polynomial_degree_bound_1 a N) B J) {G : (OrthogonalTripotentDecomposition F)[X]} {α β : F}
    {lam : OrthogonalTripotentDecomposition F} (h_loc_5004 : Data_1 a N G α β lam) {s t : F} (hst : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    AbcStatement_1.ht t ≤ stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp (fun _ => B) a N * (local_polynomial_height G α β lam + fieldTerm_1 F) := by
  by_contra hlt
  rw [not_le, mul_add] at hlt
  have h_le_7234 := five_le_polynomial_size_bound a N
  have hBC : B + 1 ≤ stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp (fun _ => B) a N := by
    unfold AllDegreesForm_1.stable_lift_of_fibre_and_high
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hfe := (one_le_logarithmic_field_height (F := F))
  have h_diff_78 := local_polynomial_height_nonneg G α β lam
  obtain ⟨X, hX⟩ : ∃ X, X = local_polynomial_height G α β lam + logarithmic_field_height F := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ((cartier_operator_of_perfect_field a N : ℝ) + 1) * ((cm a N : ℝ) + 1) * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (polynomial_degree_bound_1 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have commute_adjoin_of_commute_pow : (0 : ℝ) ≤ cm a N := Nat.cast_nonneg _
  have h_loc_4405 : (0 : ℝ) ≤ cartier_operator_of_perfect_field a N := Nat.cast_nonneg _
  have coefficient_norm_4 : 1 ≤ L := by
    rw [hL]
    have : (1 : ℝ) ≤ ((cartier_operator_of_perfect_field a N : ℝ) + 1) * ((cm a N : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP1 : 1 ≤ P := by
    rw [hP]
    have h1 : (5 : ℝ) ≤ polynomial_degree_bound_1 a N := by exact_mod_cast h_le_7234
    have h2 : (1 : ℝ) ≤ (cd a N : ℝ) + cp a N + 1 := by
      have := (Nat.cast_nonneg (cd a N) : (0 : ℝ) ≤ _)
      have := (Nat.cast_nonneg (cp a N) : (0 : ℝ) ≤ _)
      linarith
    have h3 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ _)]
    have h4 := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ polynomial_degree_bound_1 a N) h2
    exact one_le_mul_of_one_le_of_one_le h4 h3
  have h_loc_7557 : (cm a N : ℝ) * X ≤ L := by
    rw [hL]
    nlinarith
  have h_loc_179 : (cartier_operator_of_perfect_field a N : ℝ) * ((cm a N : ℝ) * X + logarithmic_field_height F) ≤ L := by
    rw [hL]
    have : logarithmic_field_height F ≤ X := by linarith
    nlinarith
  have hCX : (stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp (fun _ => B) a N : ℝ) * X = 8 * P * L := by
    rw [hP, hL]
    unfold AllDegreesForm_1.stable_lift_of_fibre_and_high
    push_cast
    ring
  have h_loc_9487 : (stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp (fun _ => B) a N : ℝ) * logarithmic_field_height F ≤ stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp (fun _ => B) a N * fieldTerm_1 F :=
    mul_le_mul_of_nonneg_left (log_field_height_le_field_term F) (Nat.cast_nonneg _)
  have analytic_geometry : (0 : ℝ) ≤ stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp (fun _ => B) a N := Nat.cast_nonneg _
  have h_loc_7453 : (0 : ℝ) ≤ stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp (fun _ => B) a N * local_polynomial_height G α β lam := mul_nonneg analytic_geometry h_diff_78
  have h_loc_15676 : 8 * P * L < AbcStatement_1.ht t := by
    rw [← hCX, hX, mul_add]
    linarith
  have h_loc_16090 : stable_lift_of_fibre_and_high cm cartier_operator_of_perfect_field cd cp (fun _ => B) a N * fieldTerm_1 F < AbcStatement_1.ht t := by linarith
  have hPL : L ≤ P * L := le_mul_of_one_le_left (by linarith) hP1
  rcases hM a N F G α β lam ((cm a N : ℝ) * X) h_loc_5004 (by rw [hX]) s t hst with
    eval2_smul_of_is_homogeneous | ⟨G', α', β', h_loc_24045, s', t', hID, hres, hst', h_loc_19600, hinf⟩
  · linarith
  obtain ⟨m₀, z, h_loc_11712⟩ := hQ a N F G' s' t' ((cm a N : ℝ) * X) h_loc_5004.a1 h_loc_5004.N2 hID.toIntegralCoefficientBounds hres hst' hinf
  have h_loc_20467 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (le_trans (Nat.le_succ _) hBC))
    (zero_le_one.trans (hfe.trans (log_field_height_le_field_term F)))
  exact polynomial_estimate_of_degree_bounds hD hS hA hC h_loc_5004.a1 h_loc_5004.N2 hID h_loc_7557 coefficient_norm_4 (h_loc_11712.mono h_loc_179)
    (by rw [← hP]; linarith) (by linarith)

end w_arith.IntegralPoints_1.AllDegrees_1
