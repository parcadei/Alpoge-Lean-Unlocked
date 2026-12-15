import P.NumberFieldValuationProperty_M66668
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix
theorem differential_independence : differential_independence_condition_1 := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with h_loc_21112
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [h_loc_21112]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_loc_24386 : 0 ≤ X := by linarith
  have h_le_6745 : (n : ℤ) ≤ X := by rw [h_loc_21112]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [h_loc_21112]; nlinarith
  have h_le_3843 : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [h_loc_21112, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h_loc_8274 : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ h_loc_24386 h_le_3843 _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have h_loc_9449 : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := h_loc_9449.to_subtype
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' ℚ (fun r : R => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (r : complex_coordinate_condition n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → complex_coordinate_condition n ℤ := fun k => ((a k : R) : complex_coordinate_condition n ℤ) with h_loc_5812
  have h_mem_891 : ∀ k, rr k ∈ R := fun k => (a k).2
  have h_linIndep_29 : LinearIndependent ℚ (fun k => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (rr k)) := hli
  have h_le_7361 : Fintype.card κ ≤ n := by
    have := h_linIndep_29.fintype_card_le_finrank
    simpa using this
  have h_loc_19912 : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast h_le_7361 : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans h_le_6745
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← dot_gram_mul_vec_eq A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply integer_relation_eq_zero rr h_linIndep_29 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with h_loc_542
  set v : Fin n → complex_coordinate_condition n ℤ := fun j i => Pm i j with wed_100
  have h_loc_6647 : A * Pm = 0 := mul_scaled_kernel_projector_eq_zero A
  have height_bihomogeneous_le : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun h_loc_6647 k) j
    simpa [Matrix.mul_apply, dotProduct, hA, wed_100] using this
  have h_loc_16840 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero r ∈ Submodule.span ℚ (Set.range (fun k => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (r : complex_coordinate_condition n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← hlo_136] at h
      exact h
    rw [dotProduct_comm]
    exact dot_eq_zero_of_annihilates_span rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact height_bihomogeneous_le k j)
  have h_loc_23078 : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (h_mem_891 k) i).trans (by exact_mod_cast hBX)
  have h_le_410 : ∀ i k, |Aᵀ i k| ≤ X := fun i k => h_loc_23078 k i
  have h_loc_24104 : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := abs_mul_entry_le_1 A Aᵀ X X h_loc_23078 h_le_410 k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have h_le_4943 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have ten_101 : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          abs_adjugate_entry_le H _ h_le_4943 h_loc_24104 k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorial_le_int_pow h_le_7361 h_le_6745 hX1
      _ ≤ X ^ (n + 3 * n) := ten_101 n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := abs_det_le_factorial_mul_pow_1 H _ h_loc_24104
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorial_le_int_pow h_le_7361 h_le_6745 hX1
      _ ≤ X ^ (n + 3 * n) := ten_101 n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          abs_mul_entry_le_1 _ _ _ _ h_le_410 hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          abs_mul_entry_le_1 _ _ _ _ hM1 h_loc_23078 i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [h_loc_542, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg h_loc_24386 (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => h_loc_16840 r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (h_loc_8274 (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (h_mem_891 k)
      simpa [Matrix.mulVec, dotProduct, hA, integer_vector_real_apply, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := scaled_kernel_projector_apply_of_mem A x hAx
    have hsum : ∑ j, x j • projective_line_zero_count (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, integer_vector_real_apply, wed_100, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast has_matrix_derivative_at_ratio
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • projective_line_zero_count (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K h_le_5319 hK hnd
    obtain ⟨N, lie_103, h_le_2509, h_loc_24857⟩ := bounded_nondegenerate_pairing R v h_loc_16840 K hK hnd (X ^ (4 * n + 5)) X (by positivity) h_loc_24386
      hvb (fun i j => (h_le_5319 i j).trans hBX)
    refine ⟨N, lie_103, ?_, h_loc_24857⟩
    have hfin := factorial_polynomial_le_pow n X hX2 h_le_6745
    have := (h_le_2509.trans hfin).trans (h_loc_8274 (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this
end finite_scale_index.polynomial_differentiation_condition_1
