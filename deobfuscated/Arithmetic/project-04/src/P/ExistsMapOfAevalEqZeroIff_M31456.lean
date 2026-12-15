import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.Cone_M02834

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace valuation_extension_holds_1

section
variable {K Ω : Type} [Field K] [Field Ω]

theorem val_100 {O : ValuationSubring Ω} {x : Ω} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have a := (O.valuation_le_one_iff x).2 h1
  have b := (O.valuation_le_one_iff _).2 h2
  refine le_antisymm a ?_
  calc (1 : O.ValueGroup) = O.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ hx, map_one]
    _ = O.valuation x * O.valuation x⁻¹ := map_mul _ _ _
    _ ≤ O.valuation x * 1 := mul_le_mul_right b _
    _ = O.valuation x := mul_one _

theorem nonzero_and_inverse_mem_of_valuation_one {O : ValuationSubring Ω} {x : Ω} (h : O.valuation x = 1) :
    x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    simp at h
  · rw [map_inv₀, h, inv_one]

theorem eval_sum_base_change_derivations [CharZero Ω] {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ Ω Ω) (x : Ω) :
    (∑ k ∈ s, D k) x = ∑ k ∈ s, D k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

theorem valuation_evaluation_bounded_by_coefficients (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω} (hw : O.valuation w = 1)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M) :
    O.valuation (P.eval₂ f w) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow, hw, one_pow, mul_one]
  exact hM i

theorem valuation_bound_of_log_derivative [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M)
    (hM' : ∀ i, O.valuation (D (f (P.coeff i))) ≤ M) :
    O.valuation (D (P.eval₂ f w)) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hD]
  refine Valuation.map_add_le _ ?_ ?_
  · have hi : O.valuation (i : Ω) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O i)
    have h1 : O.valuation (i • w ^ (i - 1) • (c * w)) ≤ 1 := by
      rw [nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_pow, hw, one_pow, one_mul,
        mul_one]
      exact mul_le_one' hi hc
    rw [smul_eq_mul, map_mul]
    calc _ ≤ O.valuation (f (P.coeff i)) * 1 := mul_le_mul_right h1 _
      _ ≤ M := by rw [mul_one]; exact hM i
  · rw [smul_eq_mul, map_mul, map_pow, hw, one_pow, one_mul]
    exact hM' i

theorem presentation_support_restriction {O : ValuationSubring Ω} {z : Ω} (hz : z ≠ 0) {A B : O.ValueGroup}
    (h : O.valuation z * A ≤ O.valuation z * B) : A ≤ B := by
  have wed_100 : O.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have := mul_le_mul_right h (O.valuation z)⁻¹
  rwa [inv_mul_cancel_left₀ wed_100, inv_mul_cancel_left₀ wed_100] at this

theorem mul_derivation_div [CharZero Ω] (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0) :
    z * D (y / z) = D y - y / z * D z := by
  obtain ⟨q, rfl⟩ : ∃ q, y = q * z := ⟨y / z, by rw [div_mul_cancel₀ _ hz]⟩
  rw [mul_div_assoc, div_self hz, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem derivation_valuation_div_le [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0)
    (hy : O.valuation (D y) ≤ O.valuation y) (hz' : O.valuation (D z) ≤ O.valuation z) :
    O.valuation (D (y / z)) ≤ O.valuation (y / z) := by
  have h_loc_8166 : O.valuation y = O.valuation (y / z) * O.valuation z := by
    rw [← map_mul, div_mul_cancel₀ _ hz]
  refine presentation_support_restriction hz ?_
  rw [← map_mul, mul_derivation_div D hz, mul_comm (O.valuation z), ← h_loc_8166]
  refine Valuation.map_sub_le _ hy ?_
  rw [map_mul, h_loc_8166]
  exact mul_le_mul_right hz' _

theorem valuation_derivative_quotient_bound [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω}
    (hz : z ≠ 0)
    (h_loc_12225 : O.valuation z = 1) (hyz : O.valuation (y / z) ≤ 1)
    (hy : O.valuation (D y) ≤ 1) (hz' : O.valuation (D z) ≤ 1) :
    O.valuation (D (y / z)) ≤ 1 := by
  have : O.valuation (z * D (y / z)) ≤ 1 := by
    rw [mul_derivation_div D hz]
    refine Valuation.map_sub_le _ hy ?_
    rw [map_mul]
    exact mul_le_one' hyz hz'
  rwa [map_mul, h_loc_12225, one_mul] at this

theorem exists_polynomial_fraction_of_mem_closure (f : K →+* Ω) (w : Ω) {ξ : Ω}
    (h : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    ∃ P Q : Polynomial K, ξ = P.eval₂ f w / Q.eval₂ f w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 h
  have hle : Subring.closure (insert w (Set.range f)) ≤ (Polynomial.eval₂RingHom f w).range := by
    rw [Subring.closure_le]
    rintro x (rfl | ⟨c, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C c, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem valuation_det_le_mul_prod (O : ValuationSubring Ω) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω)
    (h : ∀ i j, O.valuation (M i j) ≤ 1) : O.valuation M.det ≤ 1 := by
  rw [O.valuation_le_one_iff]
  let M' : Matrix (Fin m) (Fin m) O := fun i j => ⟨M i j, (O.valuation_le_one_iff _).1 (h i j)⟩
  have hM : M = O.subtype.mapMatrix M' := by ext i j; rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

theorem derivation_bound_of_gauss_valuation [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (D (f y)) ≤ O.valuation (f y))
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := exists_polynomial_fraction_of_mem_closure f w hξ
  have exists_mvpolynomial_of_bivariate : ∀ P : Polynomial K, O.valuation (D (P.eval₂ f w)) ≤ O.valuation (P.eval₂ f w) :=
    fun P => valuation_bound_of_log_derivative O f hw D hc hD P (hg P) fun i => (hf _).trans (hg P i)
  by_cases hQ : Q.eval₂ f w = 0
  · simp [hQ]
  have := derivation_valuation_div_le O D hQ (exists_mvpolynomial_of_bivariate P) (exists_mvpolynomial_of_bivariate Q)
  set ξ := P.eval₂ f w / Q.eval₂ f w
  rw [map_div₀]
  by_cases h0 : O.valuation ξ = 0
  · rw [h0, div_zero]
    exact zero_le
  · calc O.valuation (D ξ) / O.valuation ξ ≤ O.valuation ξ / O.valuation ξ := by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left this _
      _ = 1 := div_self h0

theorem valuation_derivation_bound [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (f y) ≤ 1 → O.valuation (D (f y)) ≤ 1)
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) (h1 : O.valuation ξ = 1) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := exists_polynomial_fraction_of_mem_closure f w hξ
  have hQ : Q.eval₂ f w ≠ 0 := by
    intro h
    rw [h, div_zero, map_zero] at h1
    exact zero_ne_one h1
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro rfl
    exact hQ (Polynomial.eval₂_zero _ _)
  obtain ⟨k, hk, hmax⟩ := Q.support.exists_max_image (fun i => O.valuation (f (Q.coeff i)))
    (Polynomial.nonempty_support_iff.2 h_ne_zero_368)
  have hd : Q.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  have hfd : f (Q.coeff k) ≠ 0 := (map_ne_zero f).2 hd
  have h_loc_15804 : O.valuation (f (Q.coeff k)) ≠ 0 := (Valuation.ne_zero_iff _).2 hfd
  have exi_115 : ∀ S : Polynomial K, (Polynomial.C (Q.coeff k)⁻¹ * S).eval₂ f w =
      (f (Q.coeff k))⁻¹ * S.eval₂ f w := by
    intro S
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_inv₀]
  have h_loc_11991 : P.eval₂ f w / Q.eval₂ f w = (Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w /
      (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w := by
    rw [exi_115, exi_115, mul_div_mul_left _ _ (inv_ne_zero hfd)]
  rw [h_loc_11991] at h1 ⊢
  have one_sub_commutes_ad : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * Q).coeff i)) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hi : i ∈ Q.support
    · calc _ ≤ (O.valuation (f (Q.coeff k)))⁻¹ * O.valuation (f (Q.coeff k)) :=
            mul_le_mul_right (hmax i hi) _
        _ = 1 := inv_mul_cancel₀ h_loc_15804
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, map_zero, mul_zero]
      exact zero_le
  have h_loc_3705 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w) = 1 := by
    refine le_antisymm (valuation_evaluation_bounded_by_coefficients O f hw _ one_sub_commutes_ad) ?_
    have := hg (Polynomial.C (Q.coeff k)⁻¹ * Q) k
    rwa [Polynomial.coeff_C_mul, inv_mul_cancel₀ hd, map_one, map_one] at this
  have h_le_5294 : (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_3705
    exact zero_ne_one h_loc_3705
  have hP1 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) = 1 := by
    rw [← div_mul_cancel₀ ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) h_le_5294, map_mul, h1, h_loc_3705,
      one_mul]
  have hPc : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * P).coeff i)) ≤ 1 :=
    fun i => hP1 ▸ hg _ i
  have h_loc_19178 := valuation_bound_of_log_derivative O f hw D hc hD _ hPc fun i => hf _ (hPc i)
  have h_loc_16574 := valuation_bound_of_log_derivative O f hw D hc hD _ one_sub_commutes_ad fun i => hf _ (one_sub_commutes_ad i)
  rw [map_div₀, h1, div_one]
  exact valuation_derivative_quotient_bound O D h_le_5294 h_loc_3705 h1.le h_loc_19178 h_loc_16574

end

section
variable {n : ℕ} {X Y : Mie_100 n} (ι : Y.K →+* X.K) (R : InvariantOrthogonalityConditions X) (a : X.K)

abbrev exists_map_of_aeval_eq_zero_iff : Y.K →+* R.Ω := (algebraMap X.K R.Ω).comp ι

def place_interpolation_coeff (k : Fin n) : R.Ω := algebraMap X.K R.Ω (X.D k a / a)

def valuation_comparison_of_linear_forms (c : Matrix (Fin n) (Fin n) Y.K) : Fin (n + 1) → Derivation ℚ R.Ω R.Ω :=
  Fin.cons (α := fun _ => Derivation ℚ R.Ω R.Ω) (R.D 0) fun j =>
    ∑ k, exists_map_of_aeval_eq_zero_iff ι R (c j k) • (R.D k.succ - place_interpolation_coeff R a k • R.D 0)

def change (c : Matrix (Fin n) (Fin n) Y.K) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.Ω :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → R.Ω) (Fin.cons (α := fun _ => R.Ω) 1 0)
    fun j => Fin.cons (α := fun _ => R.Ω) (-∑ k, exists_map_of_aeval_eq_zero_iff ι R (c j k) * place_interpolation_coeff R a k)
      fun k => exists_map_of_aeval_eq_zero_iff ι R (c j k))

theorem derivation_interpolation_identity (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (x : R.Ω) :
    valuation_comparison_of_linear_forms ι R a c j.succ x = ∑ k, exists_map_of_aeval_eq_zero_iff ι R (c j k) * (R.D k.succ x - place_interpolation_coeff R a k * R.D 0 x) := by
  simp only [valuation_comparison_of_linear_forms, Fin.cons_succ, eval_sum_base_change_derivations, Derivation.smul_apply, Derivation.sub_apply,
    smul_eq_mul]

theorem det_change_eq_initial_term (c : Matrix (Fin n) (Fin n) Y.K) : (change ι R a c).det = exists_map_of_aeval_eq_zero_iff ι R c.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, RingHom.map_det]
  simp [change, Matrix.submatrix, RingHom.mapMatrix_apply, Matrix.map]

theorem log_derivative_matrix_change (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    (Matrix.of fun i l => valuation_comparison_of_linear_forms ι R a c i (ξ l) / ξ l) =
      change ι R a c * Matrix.of fun i l => R.D i (ξ l) / ξ l := by
  ext i l
  induction i using Fin.cases with
  | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, change, valuation_comparison_of_linear_forms]
  | succ j =>
    rw [Matrix.of_apply, derivation_interpolation_identity, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [change, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
    rw [Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem derivation_height_change_of_basis (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    derivation_height (valuation_comparison_of_linear_forms ι R a c) ξ = exists_map_of_aeval_eq_zero_iff ι R c.det * derivation_height R.D ξ := by
  unfold derivation_height
  rw [log_derivative_matrix_change, Matrix.det_mul, det_change_eq_initial_term]

theorem exists_dual_tangent_expansion (F : Derivation ℚ Y.K Y.K) (y : Y.K) : F y = ∑ k, Y.D.repr F k * Y.D k y := by
  conv_lhs => rw [← Y.D.sum_repr F]
  rw [eval_sum_base_change_derivations]
  simp [Derivation.smul_apply]

def exists_sum_mul_of_mem_gen (E : Fin n → Derivation ℚ Y.K Y.K) : Matrix (Fin n) (Fin n) Y.K :=
  Matrix.of fun j k => Y.D.repr (E j) k

theorem derivation_height_change_basis (E : Fin n → Derivation ℚ Y.K Y.K) (v : Fin n → Y.K) :
    derivation_height E v = (exists_sum_mul_of_mem_gen E).det * derivation_height Y.D v := by
  unfold derivation_height
  rw [← Matrix.det_mul]
  congr 1
  ext j i
  simp [Matrix.mul_apply, exists_sum_mul_of_mem_gen, exists_dual_tangent_expansion (E j), Finset.sum_div, mul_div_assoc]

end

end valuation_extension_holds_1

theorem valuation_extension_holds_1 : directional_estimate_of_valuation_lifting := by
  intro hML automorphic_norm_condition_holds n X Y ι R a O hτ ha hG height_ratio_le
  have hD : ∀ k y, ι (Y.D k y) = X.D k (ι y) := ((hML n X).1 Y ι hτ).1
  obtain ⟨hw1, h_loc_17349⟩ := hG
  have pow_dvd_of_mem_sup_span : ∀ (P : Polynomial Y.K) i, O.valuation (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R (P.coeff i)) ≤
      O.valuation (P.eval₂ (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R) (R.u * algebraMap X.K R.Ω a)) := by
    intro P i
    have := h_loc_17349 (P.map ι) i
    rwa [Polynomial.coeff_map, Polynomial.aeval_def, Polynomial.eval₂_map] at this
  have e0 : ∀ x : X.K, R.D 0 (algebraMap X.K R.Ω x) = 0 := R.euler.2
  have e1 : ∀ (k : Fin n) (x : X.K),
      R.D k.succ (algebraMap X.K R.Ω x) = algebraMap X.K R.Ω (X.D k x) :=
    fun k => (R.extend k).2
  have hw0 : R.D 0 (R.u * algebraMap X.K R.Ω a) = 1 * (R.u * algebraMap X.K R.Ω a) := by
    rw [Derivation.leibniz, e0, R.euler.1, smul_eq_mul, smul_eq_mul]
    ring
  have hws : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n),
      valuation_extension_holds_1.valuation_comparison_of_linear_forms ι R a c j.succ (R.u * algebraMap X.K R.Ω a) =
        0 * (R.u * algebraMap X.K R.Ω a) := by
    intro c j
    rw [valuation_extension_holds_1.derivation_interpolation_identity, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : valuation_extension_holds_1.place_interpolation_coeff R a k * algebraMap X.K R.Ω a =
        algebraMap X.K R.Ω (X.D k a) := by
      rw [valuation_extension_holds_1.place_interpolation_coeff, ← map_mul, div_mul_cancel₀ _ ha]
    rw [Derivation.leibniz, Derivation.leibniz, e0, e1, (R.extend k).1, R.euler.1, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (-(valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R (c j k) * R.u)) * hk
  have eq_zero_of_rat_mul_integral : ∀ y, R.D 0 (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R y) = 0 := fun y => e0 (ι y)
  have pairing_sub_left : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (y : Y.K),
      valuation_extension_holds_1.valuation_comparison_of_linear_forms ι R a c j.succ (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R y) =
        valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R (∑ k, c j k * Y.D k y) := by
    intro c j y
    rw [valuation_extension_holds_1.derivation_interpolation_identity, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_zero_of_rat_mul_integral, mul_zero, sub_zero, map_mul]
    simp only [valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff, RingHom.comp_apply, e1, hD]
  obtain ⟨⟨E, u, h_loc_22855, hE⟩, ⟨E', u', h_loc_12803, hu', hle_121⟩⟩ := automorphic_norm_condition_holds n Y _ height_ratio_le
  have hlo_107 : ∀ (F : Fin n → Derivation ℚ Y.K Y.K) (j : Fin n) (y : Y.K),
      ∑ k, valuation_extension_holds_1.exists_sum_mul_of_mem_gen F j k * Y.D k y = F j y := by
    intro F j y
    rw [valuation_extension_holds_1.exists_dual_tangent_expansion (F j) y]
    rfl
  have key : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (v : Fin n → Y.K) (ξ : Fin (n + 1) → R.Ω),
      c.det * derivation_height Y.D v = 1 →
      (∀ i l, O.valuation (valuation_extension_holds_1.valuation_comparison_of_linear_forms ι R a c i (ξ l) / ξ l) ≤ 1) →
      O.valuation (derivation_height R.D ξ) ≤
        O.valuation (algebraMap X.K R.Ω (ι (derivation_height Y.D v))) := by
    intro c v ξ hc h_loc_576
    have h1 := valuation_extension_holds_1.derivation_height_change_of_basis ι R a c ξ
    have h2 : derivation_height R.D ξ = valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R (derivation_height Y.D v) *
        derivation_height (valuation_extension_holds_1.valuation_comparison_of_linear_forms ι R a c) ξ := by
      rw [h1, ← mul_assoc, ← map_mul, mul_comm (derivation_height Y.D v), hc, map_one, one_mul]
    have h3 : O.valuation (derivation_height (valuation_extension_holds_1.valuation_comparison_of_linear_forms ι R a c) ξ) ≤ 1 := by
      unfold derivation_height
      exact valuation_extension_holds_1.valuation_det_le_mul_prod O _ fun i l => h_loc_576 i l
    rw [h2, map_mul]
    calc _ ≤ O.valuation (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R (derivation_height Y.D v)) * 1 :=
          mul_le_mul_right h3 _
      _ = _ := mul_one _
  refine ⟨u, u', fun i => ?_, fun ξ hξ => ⟨?_, fun h1 => ?_⟩⟩
  · obtain ⟨h0, hm, hinv⟩ := valuation_extension_holds_1.nonzero_and_inverse_mem_of_valuation_one (hu' i)
    refine valuation_extension_holds_1.val_100 ((map_ne_zero (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R)).2 h0)
      (ValuationSubring.mem_comap.1 hm) ?_
    have := ValuationSubring.mem_comap.1 hinv
    rwa [map_inv₀] at this
  · refine key (valuation_extension_holds_1.exists_sum_mul_of_mem_gen E) u ξ ?_ fun i l => ?_
    · rw [← valuation_extension_holds_1.derivation_height_change_basis, h_loc_22855]
    induction i using Fin.cases with
    | zero =>
      refine valuation_extension_holds_1.derivation_bound_of_gauss_valuation O _ hw1 pow_dvd_of_mem_sup_span (R.D 0) (c := 1) (by simp) hw0 (fun y => ?_)
        (hξ l)
      rw [eq_zero_of_rat_mul_integral, map_zero]
      exact zero_le
    | succ j =>
      refine valuation_extension_holds_1.derivation_bound_of_gauss_valuation O _ hw1 pow_dvd_of_mem_sup_span _ (c := 0) (by simp) (hws _ j) (fun y => ?_)
        (hξ l)
      rw [pairing_sub_left, hlo_107]
      by_cases hy : y = 0
      · simp [hy]
      have h := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hE j y))
      rw [map_div₀, map_div₀] at h
      have wed_100 : O.valuation (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R y) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
      calc _ = O.valuation (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R (E j y)) /
              O.valuation (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R y) * O.valuation (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R y) :=
            (div_mul_cancel₀ _ wed_100).symm
        _ ≤ 1 * O.valuation (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R y) := mul_le_mul_left h _
        _ = _ := one_mul _
  · refine key (valuation_extension_holds_1.exists_sum_mul_of_mem_gen E') u' ξ ?_ fun i l => ?_
    · rw [← valuation_extension_holds_1.derivation_height_change_basis, h_loc_12803]
    induction i using Fin.cases with
    | zero =>
      refine valuation_extension_holds_1.valuation_derivation_bound O _ hw1 pow_dvd_of_mem_sup_span (R.D 0) (c := 1) (by simp) hw0
        (fun y _ => ?_) (hξ l) (h1 l)
      rw [eq_zero_of_rat_mul_integral, map_zero]
      exact zero_le
    | succ j =>
      refine valuation_extension_holds_1.valuation_derivation_bound O _ hw1 pow_dvd_of_mem_sup_span _ (c := 0) (by simp) (hws _ j)
        (fun y hy => ?_) (hξ l) (h1 l)
      rw [pairing_sub_left, hlo_107]
      have hm : y ∈ O.comap (valuation_extension_holds_1.exists_map_of_aeval_eq_zero_iff ι R) :=
        ValuationSubring.mem_comap.2 ((O.valuation_le_one_iff _).1 hy)
      exact (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hle_121 j y hm))

end w_arith.PolynomialLinearAlgebra_1.Cone
