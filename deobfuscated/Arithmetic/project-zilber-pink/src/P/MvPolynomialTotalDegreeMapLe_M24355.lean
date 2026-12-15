import Mathlib
import P.AnalyticIndexList_M55075

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.CyclotomicPolynomialTests

open MvPolynomial

noncomputable section

section IntegralPolynomialTests

variable {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
theorem derivation_eval_polynomial_1 (φ : R →+* CyclotomicBaseField) (η : Fin 10 → CyclotomicBaseField) (δ : Derivation ℚ CyclotomicBaseField CyclotomicBaseField)
    (hφ : ∀ r, δ (φ r) = 0) (G : MvPolynomial (Fin 10) R) :
    δ (eval₂ φ η G) = ∑ m, eval₂ φ η (pderiv m G) * δ (η m) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    rw [Finset.sum_congr rfl (fun m _ => by rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, add_mul])]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ m, eval₂ φ η p * eval₂ φ η (pderiv m (X k)) * δ (η m) = eval₂ φ η p * δ (η k) := by
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [pderiv_X_of_ne hb.symm]; simp) (by simp)]
      simp
    rw [h2]
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => by ring)

omit [IsDomain R] [CharZero R] in
theorem pderiv_eq_zero_of_not_mem_support (S : Finset (Fin 10)) (G : MvPolynomial (Fin 10) R)
    (hS : ∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) (m : Fin 10) (hm : m ∉ S) : pderiv m G = 0 := by
  ext α
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : G.coeff (α + Finsupp.single m 1) = 0
  · rw [h, zero_mul]
  · have := hS _ h m hm
    simp at this

theorem iterated_coordinate_derivation_1 (φ : R →+* CyclotomicBaseField) (η : Fin 10 → CyclotomicBaseField) (S : Finset (Fin 10)) (δ : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField)
    (hφ : ∀ j ∈ S, ∀ r, δ j (φ r) = 0)
    (hη : ∀ j ∈ S, ∀ m ∈ S, δ j (η m) = if m = j then 1 else 0) :
    ∀ (n : ℕ) (G : MvPolynomial (Fin 10) R), G.totalDegree < n → G ≠ 0 →
      (∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) → eval₂ φ η G = 0 →
        ∃ α, G.coeff α ≠ 0 ∧ φ (G.coeff α) = 0 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ n ih =>
    intro G exists_weighted_homogeneous_monic_relation hG hS exi_115
    by_cases hj : ∃ j ∈ S, pderiv j G ≠ 0
    · obtain ⟨j, h_mem_2158, hj0⟩ := hj
      have hsupp : ∀ α, (pderiv j G).coeff α ≠ 0 → G.coeff (α + Finsupp.single j 1) ≠ 0 := by
        intro α h h'
        rw [coeff_pderiv, h', zero_mul] at h
        exact h rfl
      have h_le_2070 : (pderiv j G).totalDegree < n := by
        obtain ⟨α0, hα0⟩ : ∃ α, (pderiv j G).coeff α ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hj0 (MvPolynomial.ext _ _ (fun α => by rw [hc α, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]))
        have key : ∀ α, (pderiv j G).coeff α ≠ 0 → (α.sum fun _ e => e) < n := by
          intro α hα
          have h1 := le_totalDegree (mem_support_iff.mpr (hsupp α hα))
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
          omega
        have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (key α0 hα0)
        unfold totalDegree
        rw [Finset.sup_lt_iff (by simpa using hn)]
        intro α hα
        exact key α (mem_support_iff.mp hα)
      have hS' : ∀ α, (pderiv j G).coeff α ≠ 0 → ∀ m ∉ S, α m = 0 := by
        intro α hα m hm
        have := hS _ (hsupp α hα) m hm
        simp only [Finsupp.add_apply] at this
        omega
      have h_loc_15145 : eval₂ φ η (pderiv j G) = 0 := by
        have h1 := derivation_eval_polynomial_1 φ η (δ j) (hφ j h_mem_2158) G
        rw [exi_115, Derivation.map_zero, Finset.sum_eq_single j] at h1
        · rw [hη j h_mem_2158 j h_mem_2158, if_pos rfl, mul_one] at h1
          exact h1.symm
        · intro b _ hb
          by_cases h_le_3715 : b ∈ S
          · rw [hη j h_mem_2158 b h_le_3715, if_neg hb, mul_zero]
          · rw [pderiv_eq_zero_of_not_mem_support S G hS b h_le_3715, eval₂_zero, zero_mul]
        · simp
      obtain ⟨α, hα, h_loc_14949⟩ := ih _ h_le_2070 hj0 hS' h_loc_15145
      refine ⟨α + Finsupp.single j 1, hsupp α hα, ?_⟩
      rw [coeff_pderiv, map_mul] at h_loc_14949
      rcases mul_eq_zero.mp h_loc_14949 with h | h
      · exact h
      · exfalso
        rw [map_add, map_natCast, map_one] at h
        exact (Nat.cast_add_one_ne_zero (α j)) h
    · push Not at hj
      have house_zero_2 : ∀ α, G.coeff α ≠ 0 → α = 0 := by
        intro α hα
        ext m
        by_cases hm : m ∈ S
        · by_contra eva_108
          simp only [Finsupp.coe_zero, Pi.zero_apply] at eva_108
          have h1 : (pderiv m G).coeff (α - Finsupp.single m 1) ≠ 0 := by
            rw [coeff_pderiv]
            have hle : Finsupp.single m 1 ≤ α :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr eva_108)
            rw [tsub_add_cancel_of_le hle]
            refine mul_ne_zero hα ?_
            have hm1 : (α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 = α m := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            rw [show (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m : ℕ) : R) + 1 =
                (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 : ℕ) : R) by push_cast; ring, hm1]
            exact_mod_cast eva_108
          rw [hj m hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
          exact h1 rfl
        · simpa using hS α hα m hm
      have h0 : G.coeff 0 ≠ 0 := by
        by_contra hc
        apply hG
        ext α
        by_cases hα : G.coeff α = 0
        · rw [hα, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [house_zero_2 α hα] at hα; exact absurd hc hα
      refine ⟨0, h0, ?_⟩
      rw [eval₂_eq, Finset.sum_eq_single 0] at exi_115
      · simpa using exi_115
      · intro b hb analytic_polynomial_condition_of_special_linear
        exact absurd (house_zero_2 b (mem_support_iff.mp hb)) analytic_polynomial_condition_of_special_linear
      · intro h; exact absurd (mem_support_iff.mpr h0) h

end IntegralPolynomialTests

end

end residue_matrix_condition_6.M.CyclotomicPolynomialTests

namespace residue_matrix_condition_6.M.CyclotomicPolynomialTests

open MvPolynomial

noncomputable section

section Chain

variable {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

theorem derivation_aeval_jet (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (analytic_jet_coordinates : Fin 5 → CyclotomicBaseField)
    (hd : ∀ k, d (analytic_jet_coordinates k) = d (analytic_jet_coordinates 0) * aeval analytic_jet_coordinates (D ℚ (X k))) (B : analytic_parameter_space_1 ℚ) :
    d (aeval analytic_jet_coordinates B) = d (analytic_jet_coordinates 0) * aeval analytic_jet_coordinates (D ℚ B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hd k, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    ring

theorem aeval_derivation_first_var (analytic_jet_coordinates : Fin 5 → CyclotomicBaseField) : aeval analytic_jet_coordinates (D ℚ (X 0)) = 1 := by
  simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinate_data, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, pderiv_X]

theorem aeval_derivation_second_var (analytic_jet_coordinates : Fin 5 → CyclotomicBaseField) : aeval analytic_jet_coordinates (D ℚ (X 1)) = -(2 * analytic_jet_coordinates 1 ^ 2 * (2 * analytic_jet_coordinates 0 - 1)) := by
  simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinate_data, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, pderiv_X]

theorem aeval_derivation_rat_eq_int (analytic_jet_coordinates : Fin 5 → CyclotomicBaseField) (k : Fin 5) : aeval analytic_jet_coordinates (D ℚ (X k)) = aeval analytic_jet_coordinates (D ℤ (X k)) := by
  fin_cases k <;> simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinate_data, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, pderiv_X]

theorem jet_derivation_relation (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (analytic_jet_coordinates : Fin 5 → CyclotomicBaseField) (h : aeval analytic_jet_coordinates (tendsto_inv_pow_at_top_zero ℤ) = 0) :
    d (analytic_jet_coordinates 1) = d (analytic_jet_coordinates 0) * (-(2 * analytic_jet_coordinates 1 ^ 2 * (2 * analytic_jet_coordinates 0 - 1))) := by
  have h1 : 2 * analytic_jet_coordinates 0 * (analytic_jet_coordinates 0 - 1) * analytic_jet_coordinates 1 - 1 = 0 := by simpa [tendsto_inv_pow_at_top_zero, weierstrass_coordinates, weierstrass_index_1] using h
  have d2 : d (2 : CyclotomicBaseField) = 0 := by
    have := d.map_natCast 2
    simpa using this
  have h2 := congrArg d h1
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_zero, d2] at h2
  linear_combination analytic_jet_coordinates 1 * h2 - d (analytic_jet_coordinates 1) * h1

theorem jet_derivation_of_relation (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (analytic_jet_coordinates : Fin 5 → CyclotomicBaseField) (hr : aeval analytic_jet_coordinates (tendsto_inv_pow_at_top_zero ℤ) = 0)
    (hn : IsUltrametricSeminorm d analytic_jet_coordinates 0) : ∀ k, d (analytic_jet_coordinates k) = d (analytic_jet_coordinates 0) * aeval analytic_jet_coordinates (D ℚ (X k)) := by
  intro k
  fin_cases k
  · simp [aeval_derivation_first_var]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [jet_derivation_relation d analytic_jet_coordinates hr, aeval_derivation_second_var]
  · have := hn 0
    rw [aeval_derivation_rat_eq_int]
    simpa [triple_index_map_2] using this
  · have := hn 1
    rw [aeval_derivation_rat_eq_int]
    simpa [triple_index_map_2] using this
  · have := hn 2
    rw [aeval_derivation_rat_eq_int]
    simpa [triple_index_map_2] using this

theorem jet_vanishing_transfer (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (analytic_jet_coordinates : Fin 5 → CyclotomicBaseField)
    (hd : ∀ k, d (analytic_jet_coordinates k) = d (analytic_jet_coordinates 0) * aeval analytic_jet_coordinates (D ℚ (X k))) (has_matrix_derivative_at_ratio : d (analytic_jet_coordinates 0) ≠ 0) (B : analytic_parameter_space_1 ℚ)
    (hB : aeval analytic_jet_coordinates B = 0) : ∀ j, aeval analytic_jet_coordinates ((D ℚ)^[j] B) = 0 := by
  intro j
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := derivation_aeval_jet d analytic_jet_coordinates hd ((D ℚ)^[j] B)
    rw [ih, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left has_matrix_derivative_at_ratio

theorem derivation_aeval_eq_zero (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (u : Fin 2 → CyclotomicBaseField) (hu : ∀ b, d (u b) = 0)
    (r : MvPolynomial (Fin 2) ℚ) : d (aeval u r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hu k, mul_zero, mul_zero,
      add_zero]

theorem transfer {F : Type*} [Field F] [CharZero F] (y q : Fin 5 → F) (ξ : Fin 10 → F)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField)
    (hx : ∀ i, aeval ξ (lam i) = residue_matrix_condition_6.E.coordinate_combination y q i)
    (hG : ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0) (B : analytic_parameter_space_1 ℚ)
    (hB : aeval (residue_matrix_condition_6.E.cyclotomic_coordinate_map lam η) B = 0) : aeval y B = 0 := by
  set L : Fin 5 → MvPolynomial (Fin 10) ℚ := fun k => map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 k))
  have e1 : aeval (residue_matrix_condition_6.E.cyclotomic_coordinate_map lam η) B = aeval η (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval η (L k)) = residue_matrix_condition_6.E.cyclotomic_coordinate_map lam η := by
      funext k
      simp only [L, residue_matrix_condition_6.E.cyclotomic_coordinate_map, aeval_map_algebraMap]
    rw [this]
  have e2 : aeval y B = aeval ξ (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval ξ (L k)) = y := by
      funext k
      simp only [L, aeval_map_algebraMap, hx, residue_matrix_condition_6.E.coordinate_combination, Fin.append_left]
    rw [this]
  rw [e2]
  exact hG _ (e1 ▸ hB)

end Chain

end

end residue_matrix_condition_6.M.CyclotomicPolynomialTests

namespace residue_matrix_condition_6.M.CyclotomicPolynomialTests

open MvPolynomial residue_matrix_condition_6.E residue_matrix_condition_6.G

noncomputable section

section Rel

theorem lead_map {j : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (h : polynomial_variable_condition_1 j p) :
    polynomial_variable_condition_1 j (map (algebraMap ℤ ℚ) p) := by
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hsupp : (map (algebraMap ℤ ℚ) p).support = p.support := support_map_of_injective p hinj
  have exists_weighted_homogeneous_monic_relation : (map (algebraMap ℤ ℚ) p).totalDegree = p.totalDegree := by
    unfold totalDegree; rw [hsupp]
  obtain ⟨⟨wed_100, hc⟩, hpos⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_of_injective _ hinj]; exact wed_100
  · rw [exists_weighted_homogeneous_monic_relation, coeff_map]
    intro h0
    apply hc
    exact hinj (by rw [h0, map_zero])
  · rw [exists_weighted_homogeneous_monic_relation]; exact hpos

theorem mv_polynomial_total_degree_map_le (p : MvPolynomial (Fin 10) ℤ) :
    (map (algebraMap ℤ ℚ) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

def ten_variable_exponent (z' transfer_of_algebraic_independent_images : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (transfer_of_algebraic_independent_images + 1)) : Fin 10 →₀ ℕ :=
  ∑ k : Fin z', Finsupp.single (⟨k.val, by omega⟩ : Fin 10) (ι (Sum.inr k)).val

def binary_index_multiplicity {z' transfer_of_algebraic_independent_images : ℕ} (ι : Fin 2 ⊕ Fin z' → Fin (transfer_of_algebraic_independent_images + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (ι (Sum.inl 0)).val + Finsupp.single 1 (ι (Sum.inl 1)).val

theorem encoded_exponent_apply_right (z' transfer_of_algebraic_independent_images : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (transfer_of_algebraic_independent_images + 1)) (k : Fin z') :
    ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι ⟨k.val, by omega⟩ = (ι (Sum.inr k)).val := by
  unfold ten_variable_exponent
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h
    apply hb
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · simp

theorem encoded_exponent_zero_outside_range (z' transfer_of_algebraic_independent_images : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (transfer_of_algebraic_independent_images + 1)) (m : Fin 10)
    (hm : z' ≤ m.val) : ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι m = 0 := by
  unfold ten_variable_exponent
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [Finsupp.single_apply, if_neg]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem encoded_exponent_degree_le (z' transfer_of_algebraic_independent_images : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (transfer_of_algebraic_independent_images + 1)) :
    ((ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι).sum fun _ e => e) ≤ z' * transfer_of_algebraic_independent_images := by
  unfold ten_variable_exponent
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index]
  calc ∑ k : Fin z', (ι (Sum.inr k)).val ≤ ∑ _k : Fin z', transfer_of_algebraic_independent_images :=
        Finset.sum_le_sum (fun k _ => Nat.lt_succ_iff.mp (ι (Sum.inr k)).isLt)
    _ = z' * transfer_of_algebraic_independent_images := by simp

theorem exponent_encoding_injective_2 {z' transfer_of_algebraic_independent_images : ℕ} (hz : z' ≤ 9) (ι ι' : Fin 2 ⊕ Fin z' → Fin (transfer_of_algebraic_independent_images + 1))
    (h1 : ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι = ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι') (h2 : binary_index_multiplicity ι = binary_index_multiplicity ι') : ι = ι' := by
  funext c
  rcases c with b | k
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f b) h2
    fin_cases b <;> simp [binary_index_multiplicity] at this <;> exact Fin.ext this
  · have := congrArg (fun f : Fin 10 →₀ ℕ => f ⟨k.val, by omega⟩) h1
    simp only [encoded_exponent_apply_right] at this
    exact Fin.ext this

theorem monomial_count_lt_dimension (z' δ P : ℕ) (hz : z' ≤ 9) (hδ : 1 ≤ δ) (hP : P ≤ δ ^ 10) :
    1 * P * ((z' + 2) * scaled_adjoint_representation_bound δ + 0 * 1 + 1) ^ (z' + 1) < (scaled_adjoint_representation_bound δ + 1) ^ (2 + z') := by
  set transfer_of_algebraic_independent_images := scaled_adjoint_representation_bound δ with h_le_515
  have hk : transfer_of_algebraic_independent_images = 11 ^ 10 * δ ^ 10 := by rw [h_le_515]; unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation; rfl
  have h1 : (z' + 2) * transfer_of_algebraic_independent_images + 0 * 1 + 1 ≤ (z' + 2) * (transfer_of_algebraic_independent_images + 1) := by nlinarith
  have h2 : (z' + 2) ^ (z' + 1) ≤ 11 ^ 10 :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc 1 * P * ((z' + 2) * transfer_of_algebraic_independent_images + 0 * 1 + 1) ^ (z' + 1)
      ≤ δ ^ 10 * ((z' + 2) * (transfer_of_algebraic_independent_images + 1)) ^ (z' + 1) := by
        rw [one_mul]; exact Nat.mul_le_mul hP (Nat.pow_le_pow_left h1 _)
    _ = δ ^ 10 * (z' + 2) ^ (z' + 1) * (transfer_of_algebraic_independent_images + 1) ^ (z' + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ δ ^ 10 * 11 ^ 10 * (transfer_of_algebraic_independent_images + 1) ^ (z' + 1) := by gcongr
    _ = transfer_of_algebraic_independent_images * (transfer_of_algebraic_independent_images + 1) ^ (z' + 1) := by rw [hk]; ring
    _ < (transfer_of_algebraic_independent_images + 1) * (transfer_of_algebraic_independent_images + 1) ^ (z' + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (transfer_of_algebraic_independent_images + 1) ^ (2 + z') := by ring

variable {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

theorem homogeneous_linear_substitution_bound (submodule_criterion_eq : bounded_relation_mod_power) (z' δ : ℕ) (hz : z' ≤ 9) (h_arg_12566 : 1024 ≤ δ)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (h_loc_16003 : IndicatorDecomposition (z' + 1) δ m)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (homogeneous_pred : ∀ i, (lam i).IsHomogeneous 1)
    (η : Fin 10 → CyclotomicBaseField) (hm0 : ∀ j : Fin 10, z' + 1 ≤ j.val → aeval η (m j) = 0) (i : Fin 5) :
    ∃ G : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ), G ≠ 0 ∧
      (∀ α, G.coeff α ≠ 0 → ∀ m' : Fin 10, z' ≤ m'.val → α m' = 0) ∧
      (∀ α, (G.coeff α).totalDegree ≤ 2 * scaled_adjoint_representation_bound δ) ∧
      eval₂ (aeval (![cyclotomic_coordinate_map lam η 0, cyclotomic_coordinate_map lam η i] : Fin 2 → CyclotomicBaseField)).toRingHom η G = 0 := by
  set transfer_of_algebraic_independent_images := scaled_adjoint_representation_bound δ
  set I := Fin 2 ⊕ Fin z' → Fin (transfer_of_algebraic_independent_images + 1)
  set h_loc_19327 : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 0))
  set LieStructureConstants : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 i))
  let Ψ : I → MvPolynomial (Fin 10) ℚ := fun ι =>
    h_loc_19327 ^ (ι (Sum.inl 0)).val * LieStructureConstants ^ (ι (Sum.inl 1)).val * monomial (ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι) 1
  let Rel : Fin 10 → Polynomial (MvPolynomial (Fin 10) ℚ) := fun j =>
    Polynomial.C (map (algebraMap ℤ ℚ) (m j))
  have hL : ∀ i', (map (algebraMap ℤ ℚ) (lam i')).totalDegree ≤ 1 := fun i' =>
    le_trans (mv_polynomial_total_degree_map_le _) (homogeneous_pred i').totalDegree_le
  have h_le_4836 : ∀ ι, (Ψ ι).totalDegree ≤ (z' + 2) * transfer_of_algebraic_independent_images := by
    intro ι
    have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
    have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
    have a3 := encoded_exponent_degree_le z' transfer_of_algebraic_independent_images hz ι
    calc (Ψ ι).totalDegree
        ≤ (h_loc_19327 ^ (ι (Sum.inl 0)).val).totalDegree + (LieStructureConstants ^ (ι (Sum.inl 1)).val).totalDegree +
            (monomial (ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι) (1 : ℚ)).totalDegree :=
          le_trans (totalDegree_mul _ _) (Nat.add_le_add_right (totalDegree_mul _ _) _)
      _ ≤ (ι (Sum.inl 0)).val * 1 + (ι (Sum.inl 1)).val * 1 + ((ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι).sum fun _ e => e) := by
          gcongr
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact totalDegree_monomial_le _ _
      _ ≤ (z' + 2) * transfer_of_algebraic_independent_images := by nlinarith
  have hP : (∏ j ∈ selected_indices_1 (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree) ≤ δ ^ 10 := by
    calc (∏ j ∈ selected_indices_1 (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree)
        ≤ δ ^ (selected_indices_1 (n := 10) (z' + 1)).card := by
          apply Finset.prod_le_pow_card
          intro j hj
          have hj' : z' + 1 ≤ j.val := by simpa [selected_indices_1] using hj
          simp only [Rel, Polynomial.coeff_C_zero]
          exact le_trans (mv_polynomial_total_degree_map_le _) (h_loc_16003 j hj').2.1
      _ ≤ δ ^ 10 := by
          apply Nat.pow_le_pow_right (by omega)
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hcard : Fintype.card I = (transfer_of_algebraic_independent_images + 1) ^ (2 + z') := by
    simp [I, Fintype.card_sum]
  obtain ⟨v, wed_100, A, -, hA⟩ := submodule_criterion_eq 10 (z' + 1) 1 0 ((z' + 2) * transfer_of_algebraic_independent_images) Rel I Ψ
    (fun j hj => by simpa [Rel] using lead_map (h_loc_16003 j hj).1)
    (fun j _ i' hi' => by
      simp only [Rel, Polynomial.coeff_C, if_neg (show i' ≠ 0 by omega), totalDegree_zero]
      exact Nat.zero_le _)
    h_le_4836
    (by rw [hcard]; exact monomial_count_lt_dimension z' δ _ hz (by omega) hP)
  have h_ne_zero_861 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C, sub_eq_zero] at h_ne_zero_861
  have house_zero_2 : aeval η (∑ ι, v ι • Ψ ι) = 0 := by
    rw [h_ne_zero_861, map_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : z' + 1 ≤ j.val := by simpa [selected_indices_1] using hj
    rw [map_mul, aeval_map_algebraMap, hm0 j hj', mul_zero]
  let h_loc_18145 : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ) :=
    ∑ ι, monomial (ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι) (monomial (binary_index_multiplicity ι) (v ι))
  have hcoeff : ∀ α, h_loc_18145.coeff α =
      ∑ ι, if ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι = α then monomial (binary_index_multiplicity ι) (v ι) else 0 := by
    intro α
    simp only [h_loc_18145, coeff_sum, coeff_monomial]
  refine ⟨h_loc_18145, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h_loc_25129, h_loc_22390⟩ := Function.ne_iff.mp wed_100
    intro hG
    have h := congrArg (fun G => (G.coeff (ten_variable_exponent z' transfer_of_algebraic_independent_images hz h_loc_25129)).coeff (binary_index_multiplicity h_loc_25129)) hG
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [hcoeff, coeff_sum, Finset.sum_eq_single h_loc_25129] at h
    · simp at h; exact h_loc_22390 h
    · intro b _ hb
      by_cases h1 : ten_variable_exponent z' transfer_of_algebraic_independent_images hz b = ten_variable_exponent z' transfer_of_algebraic_independent_images hz h_loc_25129
      · rw [if_pos h1, coeff_monomial, if_neg]
        exact fun h2 => hb (exponent_encoding_injective_2 hz b h_loc_25129 h1 h2)
      · rw [if_neg h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  · intro α hα m' hm'
    rw [hcoeff] at hα
    obtain ⟨ι, -, hι⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    by_cases h1 : ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι = α
    · rw [← h1]; exact encoded_exponent_zero_outside_range z' transfer_of_algebraic_independent_images hz ι m' hm'
    · rw [if_neg h1] at hι; exact absurd rfl hι
  · intro α
    rw [hcoeff]
    unfold totalDegree
    apply Finset.sup_le
    intro s hs
    obtain ⟨ι, -, hι⟩ := Finset.mem_biUnion.mp (support_sum hs)
    by_cases h1 : ten_variable_exponent z' transfer_of_algebraic_independent_images hz ι = α
    · rw [if_pos h1] at hι
      have := support_monomial_subset hι
      rw [Finset.mem_singleton] at this
      subst this
      have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
      have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
      simp only [binary_index_multiplicity]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega
    · rw [if_neg h1] at hι; simp at hι
  · rw [← coe_eval₂Hom, map_sum]
    rw [map_sum] at house_zero_2
    rw [← house_zero_2]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [coe_eval₂Hom, eval₂_monomial]
    change aeval (![cyclotomic_coordinate_map lam η 0, cyclotomic_coordinate_map lam η i] : Fin 2 → CyclotomicBaseField) (monomial (binary_index_multiplicity ι) (v ι)) * _ = _
    rw [aeval_monomial]
    simp only [binary_index_multiplicity]
    rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [Ψ, h_loc_19327, LieStructureConstants, map_mul, map_pow, aeval_map_algebraMap, aeval_monomial, map_one,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, cyclotomic_coordinate_map, Algebra.smul_def, AlgHom.commutes]
    ring

end Rel

end

end residue_matrix_condition_6.M.CyclotomicPolynomialTests

namespace residue_matrix_condition_6.M.CyclotomicPolynomialTests

theorem twice_valuation_degree_le_pow (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * residue_matrix_condition_6.E.scaled_adjoint_representation_bound δ ≤ δ ^ 14 := by
  unfold residue_matrix_condition_6.E.scaled_adjoint_representation_bound residue_matrix_condition_6.E.lie_representation_of_adjoint_generation
  have h4 : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
  calc 2 * (11 ^ 10 * δ ^ 10) = (2 * 11 ^ 10) * δ ^ 10 := by ring
    _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ (by norm_num at h4 ⊢; omega)
    _ = δ ^ 14 := by ring

end residue_matrix_condition_6.M.CyclotomicPolynomialTests

namespace residue_matrix_condition_6.M

open MvPolynomial residue_matrix_condition_6.E residue_matrix_condition_6.G

theorem analytic_index_list_of_polynomial_data (submodule_criterion_eq : residue_matrix_condition_6.E.bounded_relation_mod_power) : residue_matrix_condition_6.M.analytic_index_list_1 := by
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hz hst CyclotomicBaseField _ _ η d hgen hr0 h_loc_16134 w hw h_loc_24226 hN
  obtain ⟨h_le_5012, coefficient_linear_map_3, hx, h_loc_16003, -⟩ := hst
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  set analytic_jet_coordinates := cyclotomic_coordinate_map lam η with h_loc_7969
  have hd : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, d j (analytic_jet_coordinates k) = d j (analytic_jet_coordinates 0) * aeval analytic_jet_coordinates (D ℚ (X k)) :=
    fun j hj => CyclotomicPolynomialTests.jet_derivation_of_relation (d j) analytic_jet_coordinates hr0 (hN j hj)
  have hwz : w.val < z' + 1 := by omega
  intro i hi
  obtain ⟨h_loc_18145, hne_106, hS, h_le_3458, exi_115⟩ := CyclotomicPolynomialTests.homogeneous_linear_substitution_bound submodule_criterion_eq z' δ (by omega) hδ m h_loc_16003 lam
    (fun i => (coefficient_linear_map_3.1 i).1) η hgen.2.2.2.1 i
  let S : Finset (Fin 10) := Finset.univ.filter (fun k => k.val < z')
  let δ' : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField := fun j => d j - (d j (analytic_jet_coordinates 0) / d w (analytic_jet_coordinates 0)) • d w
  have h_loc_10292 : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, δ' j (analytic_jet_coordinates k) = 0 := by
    intro j hj k
    simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rw [hd j hj k, hd w hwz k, ← mul_assoc, div_mul_cancel₀ _ h_loc_24226, sub_self]
  obtain ⟨α, hα, h_loc_14949⟩ := CyclotomicPolynomialTests.iterated_coordinate_derivation_1 (aeval (![analytic_jet_coordinates 0, analytic_jet_coordinates i] : Fin 2 → CyclotomicBaseField)).toRingHom η S δ'
    (fun j hj r => by
      have hj' : j.val < z' := by simpa [S] using hj
      exact CyclotomicPolynomialTests.derivation_aeval_eq_zero (δ' j) ![analytic_jet_coordinates 0, analytic_jet_coordinates i]
        (fun b => by fin_cases b <;> simp [h_loc_10292 j (by omega)]) r)
    (fun j hj m' hm' => by
      have hj' : j.val < z' := by simpa [S] using hj
      have h_lt_340 : m'.val < z' := by simpa [S] using hm'
      have eva_108 : m' ≠ w := fun h => by rw [h] at h_lt_340; omega
      simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_loc_16134 j (by omega) m' (by omega), h_loc_16134 w hwz m' (by omega), if_neg eva_108, mul_zero, sub_zero])
    (h_loc_18145.totalDegree + 1) h_loc_18145 (Nat.lt_succ_self _) hne_106
    (fun α h m' hm' => hS α h m' (by simpa [S] using hm')) exi_115
  refine ⟨h_loc_18145.coeff α, hα, le_trans (h_le_3458 α) (CyclotomicPolynomialTests.twice_valuation_degree_le_pow δ hδ), fun j => ?_⟩
  apply CyclotomicPolynomialTests.transfer y q ξ lam η hx hgen.2.2.2.2.2.2
  apply CyclotomicPolynomialTests.jet_vanishing_transfer (d w) analytic_jet_coordinates (hd w hwz) h_loc_24226
  have hc : aeval analytic_jet_coordinates (aeval (![X 0, X i] : Fin 2 → analytic_parameter_space_1 ℚ) (h_loc_18145.coeff α)) =
      aeval (![analytic_jet_coordinates 0, analytic_jet_coordinates i] : Fin 2 → CyclotomicBaseField) (h_loc_18145.coeff α) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun b => aeval analytic_jet_coordinates ((![X 0, X i] : Fin 2 → analytic_parameter_space_1 ℚ) b)) = ![analytic_jet_coordinates 0, analytic_jet_coordinates i] := by
      funext b
      fin_cases b <;> simp
    rw [this]
  rw [hc]
  exact h_loc_14949

end residue_matrix_condition_6.M
