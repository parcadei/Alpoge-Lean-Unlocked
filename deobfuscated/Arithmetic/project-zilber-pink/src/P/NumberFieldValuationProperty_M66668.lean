import Mathlib
import P.AdjointOrbitApproximation_M06423
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix

lemma int_vector_cast_apply {n : ℕ} (v : complex_coordinate_condition n ℤ) (i : Fin n) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v i = (v i : ℚ) := rfl
lemma integer_vector_real_apply {n : ℕ} (v : complex_coordinate_condition n ℤ) (i : Fin n) : projective_line_zero_count v i = (v i : ℝ) := rfl

lemma int_vector_cast_dot_product {n : ℕ} (u w : complex_coordinate_condition n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w = ((u ⬝ᵥ w : ℤ) : ℚ) := by
  simp [dotProduct, int_vector_cast_apply]

lemma dot_eq_zero_of_annihilates_span {n : ℕ} {κ : Type} (s : κ → complex_coordinate_condition n ℤ) (w z : complex_coordinate_condition n ℤ)
    (hw : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w ∈ Submodule.span ℚ (Set.range (fun k => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (s k))))
    (hz : ∀ k, z ⬝ᵥ s k = 0) : z ⬝ᵥ w = 0 := by
  have key : ∀ u ∈ Submodule.span ℚ (Set.range (fun k => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (s k))), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z ⬝ᵥ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [int_vector_cast_dot_product, hz k, Int.cast_zero]
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have := key _ hw
  rw [int_vector_cast_dot_product] at this
  exact_mod_cast this

lemma integer_relation_eq_zero {n : ℕ} {κ : Type} [Fintype κ] (s : κ → complex_coordinate_condition n ℤ)
    (hli : LinearIndependent ℚ (fun k => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (s k))) (y : κ → ℤ)
    (hy : ∀ i, ∑ k, s k i * y k = 0) : y = 0 := by
  have h3 : ∑ k, (y k : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (s k) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, int_vector_cast_apply, Pi.zero_apply]
    have := hy i
    have e : (∑ k, (y k : ℚ) * (s k i : ℚ)) = ((∑ k, s k i * y k : ℤ) : ℚ) := by
      push_cast
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e, this, Int.cast_zero]
  have h4 := Fintype.linearIndependent_iff.mp hli (fun k => (y k : ℚ)) h3
  ext k
  exact_mod_cast h4 k

lemma abs_det_le_factorial_mul_pow_1 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx : ∀ i j, |M i j| ≤ x) : |M.det| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) hx
  simpa [nsmul_eq_mul] using this

lemma abs_adjugate_entry_le {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : κ) :
    |M.adjugate i j| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  rw [Matrix.adjugate_apply]
  apply abs_det_le_factorial_mul_pow_1
  intro p q
  by_cases hp : p = j
  · subst hp
    rw [Matrix.updateRow_self]
    by_cases hq : q = i
    · subst hq; simp [hx1]
    · simp [Pi.single_apply, hq]; linarith
  · rw [Matrix.updateRow_ne hp]; exact hx p q

lemma abs_mul_entry_le_1 {ι κ μ : Type} [Fintype κ] (P : Matrix ι κ ℤ) (Q : Matrix κ μ ℤ) (x y : ℤ)
    (hP : ∀ i j, |P i j| ≤ x) (hQ : ∀ i j, |Q i j| ≤ y) (i : ι) (j : μ) :
    |(P * Q) i j| ≤ (Fintype.card κ : ℤ) * (x * y) := by
  rw [Matrix.mul_apply]
  calc |∑ k, P i k * Q k j| ≤ ∑ k, |P i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, x * y := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hP i k))
    _ = (Fintype.card κ : ℤ) * (x * y) := by simp

lemma factorial_le_int_pow {k n : ℕ} {X : ℤ} (hk : k ≤ n) (h_le_6745 : (n : ℤ) ≤ X) (hX : 1 ≤ X) :
    ((k.factorial : ℕ) : ℤ) ≤ X ^ n := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : (k : ℤ) ^ k ≤ X ^ k := pow_le_pow_left₀ (by positivity) ((by exact_mod_cast hk : (k : ℤ) ≤ n).trans h_le_6745) k
  have h3 : X ^ k ≤ X ^ n := pow_le_pow_right₀ hX hk
  calc ((k.factorial : ℕ) : ℤ) ≤ ((k ^ k : ℕ) : ℤ) := by exact_mod_cast h1
    _ = (k : ℤ) ^ k := by push_cast; rfl
    _ ≤ X ^ n := h2.trans h3

lemma dot_gram_mul_vec_eq {κ m : Type} [Fintype κ] [Fintype m] (A : Matrix κ m ℤ) (y : κ → ℤ) :
    y ⬝ᵥ ((A * Aᵀ) *ᵥ y) = (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y A (Aᵀ *ᵥ y), Matrix.mulVec_transpose]

lemma mul_scaled_kernel_projector_eq_zero {κ m : Type} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    (A : Matrix κ m ℤ) :
    A * (Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A) = 0 := by
  rw [Matrix.mul_sub]
  have e1 : A * (Aᵀ * (A * Aᵀ).adjugate * A) = ((A * Aᵀ) * (A * Aᵀ).adjugate) * A := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  ext k i
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    mul_comm, sub_self]

lemma scaled_kernel_projector_apply_of_mem {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : Matrix κ (Fin n) ℤ)
    (x : complex_coordinate_condition n ℝ) (hAx : (A.map (Int.castRingHom ℝ)) *ᵥ x = 0) :
    ((Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A).map
      (Int.castRingHom ℝ)) *ᵥ x = (((A * Aᵀ).det : ℤ) : ℝ) • x := by
  rw [Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.diagonal_map (map_zero _), Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, Matrix.mulVec_zero,
    sub_zero]
  ext i
  simp [Matrix.mulVec_diagonal]

lemma bounded_nondegenerate_pairing {n : ℕ} (R : Set (complex_coordinate_condition n ℤ)) (v : Fin n → complex_coordinate_condition n ℤ)
    (h_loc_16840 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0) (K : transform_compatible n ℤ) (hK : Kᵀ = K)
    (hnd : ∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0)
    (Y Z : ℤ) (h_mem_1528 : 0 ≤ Y) (h_diff : 0 ≤ Z) (wed_100 : ∀ j i, |v j i| ≤ Y) (h_le_5319 : ∀ i j, |K i j| ≤ Z) :
    ∃ N : ℕ, 0 < N ∧ (N : ℤ) ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n ∧
      ∀ a : complex_coordinate_condition n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0 := by
  classical
  obtain ⟨μ, sec_103, h_loc_15441, h_arg_4468, h_arg_3133⟩ := exists_linearIndependent' ℚ (fun j : Fin n => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v j))
  haveI : Finite μ := Finite.of_injective sec_103 h_loc_15441
  letI : Fintype μ := Fintype.ofFinite μ
  have h_linIndep_43 : LinearIndependent ℚ (fun u => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v (sec_103 u))) := h_arg_3133
  have h_loc_5416 : Fintype.card μ ≤ n := by simpa using h_linIndep_43.fintype_card_le_finrank
  set Q : Matrix (Fin n) μ ℤ := Matrix.of fun i u => v (sec_103 u) i with hQ
  set uniform_transform_bound_at_index : Matrix μ μ ℤ := Qᵀ * K * Q with h_loc_21509
  have ring_hom_ext_of_surjective_mod : ∀ z : complex_coordinate_condition n ℤ, (∀ u, z ⬝ᵥ v (sec_103 u) = 0) → ∀ j, z ⬝ᵥ v j = 0 := by
    intro z hz j
    have hmem : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v j) ∈ Submodule.span ℚ (Set.range (fun u => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v (sec_103 u)))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun j : Fin n => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v j))) ⟨j, rfl⟩
      rw [← h_arg_4468] at h
      exact h
    exact dot_eq_zero_of_annihilates_span (fun u => v (sec_103 u)) (v j) z hmem hz
  have hsym : ∀ x w : complex_coordinate_condition n ℤ, x ⬝ᵥ K *ᵥ w = (K *ᵥ x) ⬝ᵥ w := by
    intro x w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK]
  have hQR : ∀ y : μ → ℤ, ∀ r ∈ R, r ⬝ᵥ (Q *ᵥ y) = 0 := by
    intro y r hr
    rw [Matrix.dotProduct_mulVec]
    have : r ᵥ* Q = 0 := by
      ext u
      simpa [Matrix.vecMul, dotProduct, hQ] using h_loc_16840 r hr (sec_103 u)
    rw [this, zero_dotProduct]
  have h_loc_21966 : ∀ z : complex_coordinate_condition n ℤ, ∀ u, (Qᵀ *ᵥ z) u = z ⬝ᵥ v (sec_103 u) := by
    intro z u
    simp [Matrix.mulVec, dotProduct, hQ, mul_comm]
  have hlo_102 : ∀ z : complex_coordinate_condition n ℤ, Qᵀ *ᵥ (K *ᵥ z) = 0 → ∀ j, z ⬝ᵥ K *ᵥ v j = 0 := by
    intro z hz j
    rw [hsym]
    apply ring_hom_ext_of_surjective_mod
    intro u
    rw [← h_loc_21966, hz, Pi.zero_apply]
  have dif_105 : uniform_transform_bound_at_index.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hx0 : Q *ᵥ y = 0 := by
      apply hnd
      · exact hQR y
      · apply hlo_102
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact hy
    apply hy0
    apply integer_relation_eq_zero (fun u => v (sec_103 u)) h_linIndep_43 y
    intro i
    have := congrFun hx0 i
    simpa [Matrix.mulVec, dotProduct, hQ] using this
  set N : ℕ := uniform_transform_bound_at_index.det.natAbs with hN
  have h_loc_25007 : (N : ℤ) = |uniform_transform_bound_at_index.det| := by rw [hN]; exact Int.natCast_natAbs _
  refine ⟨N, Int.natAbs_pos.mpr dif_105, ?_, ?_⟩
  · have h1 : ∀ i q, |(Qᵀ * K) i q| ≤ (n : ℤ) * (Y * Z) := by
      intro i q
      have := abs_mul_entry_le_1 Qᵀ K Y Z (fun i p => by simpa [hQ] using wed_100 (sec_103 i) p) h_le_5319 i q
      simpa using this
    have h2 : ∀ i w, |uniform_transform_bound_at_index i w| ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by
      intro i w
      have := abs_mul_entry_le_1 (Qᵀ * K) Q _ Y h1 (fun p u => by simpa [hQ] using wed_100 (sec_103 u) p) i w
      simpa [h_loc_21509] using this
    have he0 : 0 ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by positivity
    have hdb := abs_det_le_factorial_mul_pow_1 uniform_transform_bound_at_index ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1)
      (fun i w => (h2 i w).trans (by linarith))
    rw [h_loc_25007]
    have hf : (((Fintype.card μ).factorial : ℕ) : ℤ) ≤ (n.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le h_loc_5416
    have hp : ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ ≤
        ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n := pow_le_pow_right₀ (by linarith) h_loc_5416
    calc |uniform_transform_bound_at_index.det| ≤ (((Fintype.card μ).factorial : ℕ) : ℤ) *
          ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ := hdb
      _ ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n :=
          mul_le_mul hf hp (by positivity) (by positivity)
  · intro a
    set w : μ → ℤ := Qᵀ *ᵥ (K *ᵥ a) with hw
    set ε : ℤ := if 0 < uniform_transform_bound_at_index.det then 1 else -1 with hε
    have h_loc_25206 : ε * uniform_transform_bound_at_index.det = (N : ℤ) := by
      rw [h_loc_25007, hε]
      split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) dif_105)]; ring
    set y : μ → ℤ := ε • (uniform_transform_bound_at_index.adjugate *ᵥ w) with hy
    have h_loc_7876 : uniform_transform_bound_at_index *ᵥ y = (N : ℤ) • w := by
      rw [hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, h_loc_25206]
    have h_loc_19850 : Qᵀ *ᵥ (K *ᵥ (Q *ᵥ y)) = (N : ℤ) • w := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact h_loc_7876
    refine ⟨Q *ᵥ y, hQR y, ?_⟩
    apply hlo_102
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h_loc_19850, ← hw]
    ext u
    simp

lemma factorial_polynomial_le_pow (n : ℕ) (X : ℤ) (hX : 2 ≤ X) (h_le_6745 : (n : ℤ) ≤ X) :
    ((n.factorial : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1) ^ n
      ≤ X ^ (8 * n ^ 2 + 15 * n) := by
  have hX1 : 1 ≤ X := by linarith
  have h_loc_24386 : 0 ≤ X := by linarith
  have hf : ((n.factorial : ℕ) : ℤ) ≤ X ^ n := factorial_le_int_pow le_rfl h_le_6745 hX1
  have combine_arithmetic_bounds : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1 ≤ X ^ (8 * n + 14) := by
    have a1 : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) ≤
        X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) := by gcongr
    have a2 : X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) = X ^ (8 * n + 13) := by ring
    have a3 : 1 ≤ X ^ (8 * n + 13) := one_le_pow₀ hX1
    have le_one_sub_inv_mul : X ^ (8 * n + 14) = X * X ^ (8 * n + 13) := by ring
    rw [a2] at a1
    rw [le_one_sub_inv_mul]
    nlinarith
  calc _ ≤ X ^ n * (X ^ (8 * n + 14)) ^ n :=
        mul_le_mul hf (pow_le_pow_left₀ (by positivity) combine_arithmetic_bounds n) (by positivity) (by positivity)
    _ = X ^ (8 * n ^ 2 + 15 * n) := by rw [← pow_mul, ← pow_add]; ring_nf

theorem number_field_valuation_property_11 : power_series_evaluation_valuation_condition := by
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
