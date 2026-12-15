module
public import P.ArithmeticPolynomialCondition_M19380
public import P.ExistsCommonDenominatorEqFinitePlacePr_M26299
public import P.DegreeAndCoeffLePow_M20771
public import P.ExistsUniformSiegelBound_M63948
public import P.LogHeightBaseChange_M06849
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.lifted_complexity_bound
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Matrix

theorem map_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

theorem finrank_adjoin_roots_le {K E ι : Type*} [Field K] [Field E] [Algebra K E] (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

theorem exists_matrix_for_theta_derivatives {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E₀ : Fin g → Der_100 g M)
    (h : theta_matrix_value M τ E₀ ≠ 0) (t : ℂ) (ht : t ≠ 0) : ∃ Λ : Matrix (Fin g) (Fin g) ℂ, ∀ e,
      (fun j => theta_partial_derivative {j} M τ 0 e) =
        (fun j => t * theta_matrix_value M τ (Function.update E₀ j e)) ᵥ* Λ := by
  classical
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => theta_partial_derivative {j} M τ 0 (E₀ i) with hA
  have dif_105 : A.det ≠ 0 := h
  refine ⟨(t * A.det)⁻¹ • A, fun e => ?_⟩
  set u : Fin g → ℂ := fun j => theta_partial_derivative {j} M τ 0 e with hu
  have height_bihomogeneous_le : ∀ j, theta_matrix_value M τ (Function.update E₀ j e) = (A.updateRow j u).det := by
    intro j
    unfold theta_matrix_value
    congr 1
    ext a b
    by_cases hab : a = j
    · subst hab; simp [A, u]
    · simp [A, u, Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have hc : (fun j => t * theta_matrix_value M τ (Function.update E₀ j e)) = t • Aᵀ.cramer u := by
    funext j
    rw [height_bihomogeneous_le, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
      Matrix.det_transpose]
  rw [hc, Matrix.vecMul_smul, Matrix.smul_vecMul, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer,
    Matrix.det_transpose, smul_smul, smul_smul]
  have : (t * A.det)⁻¹ * (t * A.det) = 1 := inv_mul_cancel₀ (mul_ne_zero ht dif_105)
  rw [mul_assoc, this, one_smul]

theorem point_family_bound_antitone {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} {H : E → Fin g → F} {D : ℕ}
    {A A' : ℝ} (h : point_family_bound H D A') (hA : A ≤ A') : point_family_bound H D A :=
  fun Ψ hΨ hD => hA.trans (h Ψ hΨ hD)

theorem jacobian_bound_mono {𝒞 : Cone} {N N' : ℕ} (h : 𝒞.jacobian_level_condition N) (hN : N ≤ N') : 𝒞.jacobian_level_condition N' := by
  obtain ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard, h_mem_1227, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_mem_1469⟩ := h
  have hN' : ((N : ℤ)) ≤ N' := by exact_mod_cast hN
  exact ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard.trans hN, fun G hG => ⟨(h_mem_1227 G hG).1.trans hN, fun a => ((h_mem_1227 G hG).2 a).trans hN'⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hN, fun k => ⟨((hq y).2.2.2 k).1.trans hN,
      fun a => (((hq y).2.2.2 k).2 a).trans hN'⟩⟩, hθ.trans hN, hη.trans hN, hΦ.trans hN, hA.trans hN,
    fun y => (hwt y).trans hN, hk.trans hN, fun f => ⟨(hW f).1.trans hN, fun a => ((hW f).2 a).trans hN'⟩,
    fun α => ⟨(hΔ α).1.trans hN, fun a => ((hΔ α).2 a).trans hN'⟩,
    fun α i => ⟨(h_mem_1469 α i).1.trans hN, fun a => ((h_mem_1469 α i).2 a).trans hN'⟩⟩

theorem log_parameter_lower_bound {G G' : ℕ → ℕ} (hG : Lift G G') (s n d : ℕ) (hd : 1 ≤ d) :
    G (s + n) ≤ G' (s + n + d) ∧ (s + 1) ^ s * d ≤ G' (s + n + d) ∧
      pairing_polynomial_bound_2 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) * d ≤ G' (s + n + d) := by
  set b := s + n + d
  have h := hG.1
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => h.up hx hij
  have hb : ∀ i, b ≤ G^[i] b := fun i => h.le_iterate_of_growth i b
  have h1 : ∀ i, 1 ≤ G^[i] b := fun i => (by omega : 1 ≤ b).trans (hb i)
  have h2 : ∀ i, 2 ≤ G^[i + 1] b := fun i => (by omega : 2 ≤ b + (i + 1)).trans (h.add_le_iterate_succ_of_le_iterate_2 (i + 1) b)
  have hs : ∀ i, s ≤ G^[i] b := fun i => (by omega : s ≤ b).trans (hb i)
  have hs1 : ∀ i, s + 1 ≤ G^[i] b := fun i => (by omega : s + 1 ≤ b).trans (hb i)
  have hd' : ∀ i, d ≤ G^[i] b := fun i => (by omega : d ≤ b).trans (hb i)
  have det_eq_weight_two_minor : s + 2 ≤ G^[1] b := (by omega : s + 2 ≤ b + 1).trans (h.add_le_iterate_succ_of_le_iterate_2 1 b)
  refine ⟨?_, ?_, ?_⟩
  · exact hG.le (i := 1) (by simpa using h.1 (by omega : s + n ≤ b)) (by norm_num)
  · exact hG.le (i := 2) (h.mat_101 (h.pow_le_span_bounded_monomials (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num)
  · set X := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d
    have hsq : (s + 2) ^ 2 ≤ G^[2] b := h.pow_le_span_bounded_monomials det_eq_weight_two_minor (h2 0)
    have hX : X ≤ G^[5] b := h.lev_100 (h.two_pow_succ_le_of_scale_separation (h.lev_100 (hs 2) hsq))
      (U (h.mat_101 (h.pow_le_span_bounded_monomials (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num))
    have hX1 : X + 1 ≤ G^[6] b := h.lev_100 hX (h1 5)
    have h_le_8709 : (X + 1) ^ X ≤ G^[7] b := h.pow_le_span_bounded_monomials hX1 (U hX (by norm_num))
    have hX2 : X ^ 2 ≤ G^[6] b := h.pow_le_span_bounded_monomials hX (U (h2 3) (by norm_num))
    have hgen : pairing_size_bound X ≤ G^[9] b :=
      h.lev_100 (h1 8) (h.mat_101 (U hX2 (by norm_num)) h_le_8709 |>.trans (h.iterate_le_size_add_mul (by norm_num) le_rfl))
    have h_le_4943 : X ^ 3 ≤ G^[6] b := h.pow_le_span_bounded_monomials hX (U (h.lev_100 (h1 2) (h2 1)) (by norm_num))
    have hprim : cubic_pairing_size_bound X ≤ G^[11] b :=
      h.lev_100 (h1 10) (h.mat_101 (U h_le_4943 (by norm_num)) (U hgen (by norm_num)))
    have h_le_7259 : X ^ 2 + 1 ≤ G^[7] b := h.lev_100 hX2 (h1 6)
    have h_loc_12064 : X * (X ^ 2 + 1) ≤ G^[8] b := h.mat_101 (U hX (by norm_num)) h_le_7259
    have combine_arithmetic_bounds : 1 + cubic_pairing_size_bound X + X * (X ^ 2 + 1) ≤ G^[13] b :=
      h.lev_100 (h.lev_100 (h1 11) hprim) (U h_loc_12064 (by norm_num))
    have h_le_511 : 2 * X ^ 2 ≤ G^[7] b := h.mat_101 (U (h2 0) (by norm_num)) hX2
    have hcd : pairing_polynomial_bound_2 X ≤ G^[14] b := h.mat_101 (U h_le_511 (by norm_num)) combine_arithmetic_bounds
    exact hG.le (i := 15) (h.mat_101 hcd (hd' 14)) (by norm_num)

theorem matrix_size_le_square {g s : ℕ} (h : g ≤ s) : matrix_size_bound_3 g ≤ (s + 2) ^ 2 := by
  unfold matrix_size_bound_3
  have h1 : g * (g + 1) / 2 ≤ g * (g + 1) := Nat.div_le_self _ _
  have h2 : g * (g + 1) ≤ s * (s + 1) := Nat.mul_le_mul h (by omega)
  nlinarith

theorem aeval_aeval {σ τ A : Type*} [CommRing A] (x : τ → A) (F : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) : aeval x (aeval F P) = aeval (fun o => aeval x (F o)) P :=
  MvPolynomial.aeval_bind₁ x F P

theorem residue_character_pow {M : ℕ} (hM : 0 < M) : residue_character_component M ^ (8 * M ^ 2) = 1 := by
  unfold residue_character_component
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (8 * M ^ 2)) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.lifted_complexity_bound
