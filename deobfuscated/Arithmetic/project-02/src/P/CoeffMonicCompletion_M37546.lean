module
public import P.ArithmeticPointMono_M57329
public import P.FinitePolynomialSystemEstimate_M34476

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_relation_condition_1
open MvPolynomial IntermediateField

def extension_degree_bound_3 (b : ℕ) : ℕ := b + b * (b + 1)

def monic_completion_degree_bound (b : ℕ) : ℕ := extension_degree_bound_3 b + b * extension_degree_bound_3 b + 1

def embedding_bound (b : ℕ) : ℕ := (b * b + 1) * monic_completion_degree_bound b + (b * b + 1) + 1

def valuation_complexity_bound_1 (b : ℕ) : ℕ := extension_degree_bound_3 b * b + b + monic_completion_degree_bound b

def integral_extension_bound_5 (b : ℕ) : ℕ :=
  b * (b * b * (valuation_complexity_bound_1 b + embedding_bound b) + b * b) + 3 * b + (extension_degree_bound_3 b * b + b)

theorem extension_degree_le_integral_bound (b : ℕ) : extension_degree_bound_3 b ≤ monic_completion_degree_bound b :=
  (Nat.le_add_right (extension_degree_bound_3 b) (b * extension_degree_bound_3 b)).trans (Nat.le_succ _)

theorem succ_le_pow {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
    have := succ_le_pow hX b
    rw [pow_succ]; nlinarith

theorem nat_abs_sub_mul_le_pow {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 := Nat.mul_le_mul_right (X ^ b) (succ_le_pow hX b)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

theorem nat_abs_add_sum_mul_le_pow {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ} (hX : 2 ≤ X) (hs : s ≤ b)
    (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b) (hy : ∀ i, (y i).natAbs ≤ X ^ b) :
    (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hy' : ∀ i, |y i| ≤ (X : ℤ) ^ b := fun i => by have := hy i; zify at this; exact this
  have hx' : |x| ≤ (X : ℤ) ^ b := by zify at hx; exact hx
  have hP : (b : ℤ) + 1 ≤ (X : ℤ) ^ b := by exact_mod_cast succ_le_pow hX b
  have hs' : (s : ℤ) ≤ b := by exact_mod_cast hs
  have hP0 : (0 : ℤ) ≤ (X : ℤ) ^ b := by positivity
  have hsum : |∑ i, (e i : ℤ) * y i| ≤ s * (b * (X : ℤ) ^ b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(e i : ℤ) * y i| ≤ b * (X : ℤ) ^ b := fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast he i) (hy' i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  zify
  have h3 : (X : ℤ) ^ (3 * b) = (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := by
    rw [show 3 * b = b + b + b by ring, pow_add, pow_add]
  rw [h3]
  have hsq : 1 + (b : ℤ) * b ≤ (X : ℤ) ^ b * (X : ℤ) ^ b := by nlinarith
  have qua_113 : (s : ℤ) * (b * (X : ℤ) ^ b) ≤ b * (b * (X : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  calc |x + ∑ i, (e i : ℤ) * y i| ≤ |x| + |∑ i, (e i : ℤ) * y i| := abs_add_le _ _
    _ ≤ (X : ℤ) ^ b + b * (b * (X : ℤ) ^ b) := add_le_add hx' (hsum.trans qua_113)
    _ = (1 + (b : ℤ) * b) * (X : ℤ) ^ b := by ring
    _ ≤ (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := mul_le_mul_of_nonneg_right hsq hP0

theorem nat_abs_pow_mul_le {X B m b' : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b') (hm : m ≤ b') : (h ^ m * c).natAbs ≤ X ^ (B * b' + b') := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans ?_) hc
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)

theorem nat_degree_integral_normalization_le {R : Type} [CommRing R] (p : Polynomial R) :
    (Polynomial.integralNormalization p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.integralNormalization_coeff, ite_eq_right, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  intro h
  have := Polynomial.natDegree_eq_of_degree_eq_some h
  omega

theorem coeff_monic_completion {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : j = n <;> by_cases h2 : j < n <;> first | omega | simp [h1, h2, Finset.mem_range]

theorem minpoly_eval_specialization {s : ℕ} (χ : integral_coordinate_family_1 s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp restrict_derivation_to_int = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : integral_coordinate_family_1 s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (integral_parameter_space s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem rational_shadow_step (hSC : intermediate_field_integrality_2) (h_loc_23420 : arithmetic_point_stability) (h_le_822 : intermediate_field_integrality_condition_3) (h_mem_2352 : integral_extension_condition_2)
    (h_loc_8440 : intermediate_field_integrality_condition) (h_loc_13571 : integral_extension_condition_61) {G : ℕ → ℕ} (hG : ∀ b, integral_extension_bound_5 b ≤ G b) {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : RationalShadowApproximation X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : bounded_field_coordinates X b S.exists_embedding_tensor_retraction) : Nonempty (RationalShadowApproximation X (G b) s (r + 1) a) := by
  obtain ⟨H, h_ne_zero_173, hHs, h_loc_19150⟩ := hrel
  have hb : 1 ≤ b := by omega
  have qua_113 : s + 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have h_loc_1919 := hG b
  have h_le_2024 : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans h_loc_1919
  have h_le_2371 : extension_degree_bound_3 b * b + b ≤ G b := (Nat.le_add_left _ _).trans h_loc_1919
  have hbound : ∀ β, β ≤ valuation_complexity_bound_1 b + embedding_bound b → (s + 1) * (b * b * β + b * b) ≤ G b := fun β hβ =>
    (Nat.mul_le_mul qua_113 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans h_loc_1919)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := exists_nonzero_constant_leading_coeff H h_ne_zero_173
  have lie_bracket_eq_zero_of_ne : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨h_arg_5276, h_loc_6806⟩ := shifted_polynomial_degree_bound hSC e H hX lie_bracket_eq_zero_of_ne hHs
  have h_loc_11353 := eval_shifted_polynomial_1 e H S.exists_embedding_tensor_retraction
  rw [h_loc_19150] at h_loc_11353
  set t' : Fin s → ℚ := fun i => S.exists_embedding_tensor_retraction i.succ - e i * S.exists_embedding_tensor_retraction 0 with ht'
  have h_le_1928 : h₀.natAbs ≤ X ^ extension_degree_bound_3 b := by
    have h := h_arg_5276.2 (finite_polynomial_system_estimate e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact nat_abs_constant_le_pow h
  have hD : 1 ≤ (finite_polynomial_system_estimate e H).natDegree := by
    by_contra h0
    have h_loc_23187 : (finite_polynomial_system_estimate e H).natDegree = 0 := by omega
    have hc0 : (finite_polynomial_system_estimate e H).coeff 0 = C h₀ := by rw [← h_loc_23187, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h_loc_23187, hc0, Polynomial.eval₂_C] at h_loc_11353
    simp at h_loc_11353
    exact hh₀ h_loc_11353
  obtain ⟨χ, h_arg_12835⟩ := h_le_822 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp restrict_derivation_to_int = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp restrict_derivation_to_int).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [h_arg_12835]
  have h_loc_8206 : ∀ P : integral_parameter_space s, χ (restrict_derivation_to_int P) = algebraMap ℚ ℂ (aeval t' P) := fun P => RingHom.congr_fun hχ P
  have h_loc_10935 : ∀ c : ℤ, χ (restrict_derivation_to_int (C c)) = (c : ℂ) := fun c => by rw [h_loc_8206]; simp
  have h_ne_zero_710 : finite_polynomial_system_estimate e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (finite_polynomial_system_estimate e H)).map restrict_derivation_to_int).Monic :=
    (Polynomial.monic_integralNormalization h_ne_zero_710).map _
  have h_loc_15375 : (χ.comp restrict_derivation_to_int) (finite_polynomial_system_estimate e H).leadingCoeff = (h₀ : ℂ) := by rw [hlc, RingHom.comp_apply, h_loc_10935]
  have scaled_root_bound : (((Polynomial.integralNormalization (finite_polynomial_system_estimate e H)).map restrict_derivation_to_int).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.exists_embedding_tensor_retraction 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← h_loc_15375,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂, h_loc_11353, map_zero,
      mul_zero]
  obtain ⟨τ, h_loc_10448, h_arg_1500⟩ := h_loc_8440 s _ χ _ hqm scaled_root_bound
  have h_loc_3988 : arithmetic_point_condition X (monic_completion_degree_bound b) τ := by
    refine h_mem_2352 X (extension_degree_bound_3 b + b * extension_degree_bound_3 b) s _ τ hX hqm (fun j => ?_) h_loc_10448
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]; exact arithmetic_point_mono h_loc_23420 hX (arithmetic_point_condition_one h_loc_23420 hX) (Nat.zero_le _)
    · rw [hlc, map_mul, map_pow]
      refine arithmetic_point_mono h_loc_23420 hX (arithmetic_point_mul h_loc_23420 hX (arithmetic_point_of_restriction h_loc_23420 hX (h_arg_5276.2 j))
        (arithmetic_point_pow h_loc_23420 hX (arithmetic_point_of_restriction h_loc_23420 hX (constant_bound_of_nat_abs_le_1 (σ := Fin s) h_le_1928)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h_loc_14663 : (((Polynomial.integralNormalization (finite_polynomial_system_estimate e H)).map restrict_derivation_to_int).map (integral_coordinate_family_1 s).val.toRingHom).natDegree
      ≤ b := le_trans (by apply Polynomial.natDegree_map_le) (le_trans (by apply Polynomial.natDegree_map_le)
        ((nat_degree_integral_normalization_le _).trans h_loc_6806))
  have com_102 : ∀ y : integral_coordinate_family_1 s, (integral_coordinate_family_1 s).val.toRingHom y = (y : integral_index_type s) := fun _ => rfl
  obtain ⟨h_arg_4502, -, h_le_3157, h_arg_6549, h_mem_1119⟩ := exists_root_witness_of_monic (⊥ : IntermediateField (extension_index_2 s) (integral_index_type s)) b
    (τ : integral_index_type s) _ (hqm.map _) h_loc_14663
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, com_102, integral_parameter_map_condition]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map h_loc_10448)
  rw [IntermediateField.finrank_bot, one_mul] at h_mem_1119
  have h_loc_1731 : arithmetic_point_condition X (valuation_complexity_bound_1 b) (restrict_derivation_to_int (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    arithmetic_point_mul h_loc_23420 hX (arithmetic_point_of_restriction h_loc_23420 hX (constant_bound_of_nat_abs_le_1 (nat_abs_pow_mul_le hX h_le_1928 S.scale_ne_zero_and_abs_le.2 (by omega)))) h_loc_3988
  have h_loc_1043 : ((restrict_derivation_to_int (C (h₀ ^ (b - 1) * S.scale)) * τ : integral_coordinate_family_1 s) : integral_index_type s) ∈ h_arg_4502 := by
    have hc : ((restrict_derivation_to_int (C (h₀ ^ (b - 1) * S.scale)) : integral_coordinate_family_1 s) : integral_index_type s) ∈ h_arg_4502 := by
      rw [integral_parameter_map_condition]; exact IntermediateField.algebraMap_mem _ _
    rw [MulMemClass.coe_mul]; exact mul_mem hc h_le_3157
  have ten_101 : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have h_loc_12424 : χ (restrict_derivation_to_int (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.exists_embedding_tensor_retraction 0) := by
    rw [map_mul, h_loc_10935, h_arg_1500, map_mul, map_mul, map_pow, map_intCast, map_intCast, ten_101]
    push_cast; ring
  have complex_function_pairing : ∀ j : Fin r, ∃ y : integral_coordinate_family_1 s, arithmetic_point_condition X (embedding_bound b) y ∧
      (∃ E : IntermediateField (extension_index_2 s) (integral_index_type s), (y : integral_index_type s) ∈ E ∧ FiniteDimensional (extension_index_2 s) E ∧
        Module.finrank (extension_index_2 s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨h_monic_27, hMs, h_le_2281⟩ := S.equation_spec j
    generalize S.eqn j = M at h_monic_27 hMs h_le_2281
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at h_le_2281 ⊢
    have h_loc_4976 : M.eval₂ (aeval S.exists_embedding_tensor_retraction).toRingHom (S.scale * u) = 0 := h_le_2281
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_monic_27.coeff_natDegree, map_one, one_mul] at h_loc_4976
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h_loc_4976
    have hz : ∀ k : ℕ, ∃ z : integral_coordinate_family_1 s,
        arithmetic_point_condition X ((b * (M.natDegree - k) + 1) * monic_completion_degree_bound b + (b * (M.natDegree - k) + 1)) z ∧
        (z : integral_index_type s) ∈ (extension_index_2 s)⟮(τ : integral_index_type s)⟯ ∧
        ∀ (χ' : integral_coordinate_family_1 s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (finite_polynomial_system_estimate e (M.coeff k)).eval₂ (χ'.comp restrict_derivation_to_int) c := by
      intro k
      obtain ⟨h_mem_1460, h_le_7266⟩ := shifted_polynomial_degree_bound hSC e (M.coeff k) hX lie_bracket_eq_zero_of_ne (hMs.2 k)
      refine exists_integral_arithmetic_point h_loc_23420 hX _ (h_mem_1460.mono hX1 le_rfl (extension_degree_le_integral_bound b)) ?_ h₀
        (h_le_1928.trans (Nat.pow_le_pow_right hX1 (extension_degree_le_integral_bound b))) τ h_loc_3988
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact h_le_7266.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', h_monic_27.coeff_natDegree]; simp [finite_polynomial_system_estimate]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp [finite_polynomial_system_estimate]
    choose z h_mem_2001 hlo_158 h_arg_3503 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at h_loc_4976 h_mem_2001 h_arg_3503 hnb
    have h_loc_15321 : ∀ k, χ (z k) = algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.exists_embedding_tensor_retraction (M.coeff k)) := by
      intro k
      rw [h_arg_3503 k χ _ h_arg_1500, hχ, ← Polynomial.hom_eval₂, ht', eval_shifted_polynomial_1, map_mul, map_pow, map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.exists_embedding_tensor_retraction (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.exists_embedding_tensor_retraction (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k = (h₀ : ℚ) ^ (b * n) * (aeval S.exists_embedding_tensor_retraction (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        have hk' : k ≤ n := (Finset.mem_range.mp hk).le
        have : (h₀ : ℚ) ^ (b * n) = (h₀ : ℚ) ^ (b * (n - k)) * (h₀ : ℚ) ^ (b * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk']
        rw [this]; ring
      have h2 : ((h₀ : ℚ) ^ b * S.scale * u) ^ n = (h₀ : ℚ) ^ (b * n) * (S.scale * u) ^ n := by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h2, ← mul_add, add_comm, h_loc_4976, mul_zero]
    set Q : Polynomial (integral_coordinate_family_1 s) := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k
      with hQ
    have one_sub_commutes_ad : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 := coeff_monic_completion n z
    have h_le_3407 : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [one_sub_commutes_ad, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h_monic_31 : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h_le_3407 (by rw [one_sub_commutes_ad, ite_eq_left rfl])
    have h_loc_13065 : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, h_loc_15321]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, h_loc_9631, h_arg_682⟩ := h_loc_8440 s Q χ _ h_monic_31 h_loc_13065
    refine ⟨y, ?_, ?_, h_arg_682⟩
    · refine h_mem_2352 X ((b * b + 1) * monic_completion_degree_bound b + (b * b + 1)) s Q y hX h_monic_31 (fun k => ?_) h_loc_9631
      rw [one_sub_commutes_ad]
      split_ifs with h1 h2
      · exact arithmetic_point_mono h_loc_23420 hX (arithmetic_point_condition_one h_loc_23420 hX) (Nat.zero_le _)
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact arithmetic_point_mono h_loc_23420 hX (h_mem_2001 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact arithmetic_point_zero h_loc_23420 hX _
    · have hle : (extension_index_2 s)⟮(τ : integral_index_type s)⟯ ≤ h_arg_4502 := IntermediateField.adjoin_simple_le_iff.mpr h_le_3157
      obtain ⟨E, -, h_loc_18099, h_arg_12925, hE⟩ := exists_root_witness_of_monic h_arg_4502 n (y : integral_index_type s) (Q.map (integral_coordinate_family_1 s).val.toRingHom)
        (h_monic_31.map _) (le_trans (by apply Polynomial.natDegree_map_le) h_le_3407)
        (fun k => by
          rw [Polynomial.coeff_map, one_sub_commutes_ad]
          split_ifs
          · rw [map_one]; exact one_mem _
          · rw [com_102]; exact hle (hlo_158 k)
          · rw [map_zero]; exact zero_mem _)
        (Polynomial.IsRoot.map h_loc_9631)
      exact ⟨E, h_loc_18099, h_arg_12925, hE.trans (Nat.mul_le_mul h_mem_1119 hnb)⟩
  choose adic_matrix_lifting_of_estimates h_arg_12989 h_arg_4940 h_arg_147 using complex_function_pairing
  have h_loc_4054 : (fun j : Fin s => ∑ l, (((paired_row_transform (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [paired_row_transform_apply_1, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have h_loc_20204 : ∑ l, (((paired_row_transform (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l = S.exists_embedding_tensor_retraction 0 := by
    simp only [paired_row_transform_apply, Fin.cons_zero]; rfl
  have h_loc_17279 : ∀ j : Fin r, ∑ l, (((paired_row_transform (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
      ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by simp only [paired_row_transform_apply, Fin.cons_succ]
  refine ⟨{
    left := paired_row_transform (r := r) e * S.left
    right := S.right * block_reindex_matrix (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    scale_ne_zero_and_abs_le := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.scale_ne_zero_and_abs_le.1,
      (nat_abs_pow_mul_le hX h_le_1928 S.scale_ne_zero_and_abs_le.2 le_rfl).trans (Nat.pow_le_pow_right hX1 h_le_2371)⟩
    eqn := Fin.cons (minpoly (integral_parameter_space s) (restrict_derivation_to_int (C (h₀ ^ (b - 1) * S.scale)) * τ)) fun j => minpoly (integral_parameter_space s) (adic_matrix_lifting_of_estimates j)
    equation_spec := fun i => ?_ }⟩
  · show paired_row_transform (r := r) e * S.left * (S.right * block_reindex_matrix (r := r) e) = 1
    calc paired_row_transform (r := r) e * S.left * (S.right * block_reindex_matrix (r := r) e) = paired_row_transform (r := r) e * (S.left * S.right) * block_reindex_matrix (r := r) e := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.inv.1, Matrix.mul_one, paired_row_transform_eq]
  · show S.right * block_reindex_matrix (r := r) e * (paired_row_transform (r := r) e * S.left) = 1
    calc S.right * block_reindex_matrix (r := r) e * (paired_row_transform (r := r) e * S.left) = S.right * (block_reindex_matrix (r := r) e * paired_row_transform (r := r) e) * S.left := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [block_reindex_matrix_identity, Matrix.mul_one, S.inv.2.1]
  · intro x l
    rcases x with i | j
    · rw [paired_row_transform_apply_1]
      exact (nat_abs_sub_mul_le_pow hX (lie_bracket_eq_zero_of_ne i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [paired_row_transform_apply]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · intro l x
    rcases x with i | j
    · rw [mul_block_reindex_left]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [mul_block_reindex_last]
        exact (nat_abs_add_sum_mul_le_pow hX (by omega) lie_bracket_eq_zero_of_ne (S.inv.2.2.2 _ _) (fun _ => S.inv.2.2.2 _ _)).trans
          (Nat.pow_le_pow_right hX1 h_le_2024)
      · rw [mul_block_reindex_right]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · exact (@h_loc_13571 X (valuation_complexity_bound_1 b) (b * b) s h_arg_4502 h_arg_6549 _ h_loc_1043 hX (h_mem_1119.trans (Nat.le_mul_of_pos_left b hb))
          h_loc_1731).1.mono hX1 le_rfl (hbound _ (Nat.le_add_right _ _))
      · simp only [Fin.cons_zero]
        rw [h_loc_4054, h_loc_20204, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.exists_embedding_tensor_retraction 0 =
          (h₀ : ℚ) ^ b * S.scale * S.exists_embedding_tensor_retraction 0 by push_cast; ring]
        exact minpoly_eval_specialization χ t' hχ _ _ h_loc_12424
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · obtain ⟨E, h_loc_18099, h_arg_12925, hE⟩ := h_arg_4940 j
        exact (@h_loc_13571 X (embedding_bound b) (b * b) s E h_arg_12925 _ h_loc_18099 hX hE (h_arg_12989 j)).1.mono hX1 le_rfl
          (hbound _ (Nat.le_add_left _ _))
      · simp only [Fin.cons_succ]
        rw [h_loc_4054, h_loc_17279, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
          (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
        exact minpoly_eval_specialization χ t' hχ _ _ (h_arg_147 j)

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_relation_condition_1

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open polynomial_relation_condition_1

theorem integral_intermediate_field_condition : number_ring_sequence_of_integral_extensions := by
  intro hSC h_loc_23420 h_le_822 h_mem_2352 _ h_loc_8440 _ h_loc_13571
  exact ⟨integral_extension_bound_5, fun G _ hG X b s r d a S hd hX hdb hrel =>
    rational_shadow_step hSC h_loc_23420 h_le_822 h_mem_2352 h_loc_8440 h_loc_13571 hG S hd hX hdb hrel⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
