import P.BoundedMultiIndices_M82585

noncomputable section

namespace w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation

open NumberField Height MvPolynomial Module

namespace polynomial_condition_of_system_and_homogeneity

variable {F : Type} [Field F]

theorem single_mem_bounded_multi_indices (hM : fixed_degree_multiindex_card_bound) {q : ℕ} (k : Fin q) (D : ℕ) : Finsupp.single k D ∈ bounded_multi_indices q D :=
  ((hM q D).1 _).2 (Finsupp.degree_single k D)

theorem eval_family_ne_zero {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F)
    (hz : ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) {x : Fin q → F} (hx : x ≠ 0) :
    (fun a => eval x (f a)) ≠ 0 := by
  intro h
  apply hx
  have ht := hz (algebraMap F (AlgebraicClosure F) ∘ x) fun a => by
    have ha : eval x (f a) = 0 := congrFun h a
    rw [aeval_algebraMap_apply]
    simp [ha]
  funext k
  simpa using congrFun ht k

theorem bounded_monomial_eval_ne_zero (hM : fixed_degree_multiindex_card_bound) {q D : ℕ} {x : Fin q → F} (hx : x ≠ 0) :
    (fun μ : bounded_multi_indices q D => eval x (monomial μ.1 (1 : F))) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  replace hk : x k ≠ 0 := hk
  intro h
  have h1 := congrFun h ⟨_, single_mem_bounded_multi_indices hM k D⟩
  simp [eval_monomial] at h1
  exact hk h1.1

theorem monomial_mul_coeff_zero_or_in_support {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F) (s : Fin q →₀ ℕ) (a : ι)
    (ν : Fin q →₀ ℕ) :
    (monomial s 1 * f a).coeff ν = 0 ∨
      ∃ p : Σ i, (f i).support, (monomial s 1 * f a).coeff ν = (f p.1).coeff p.2 := by
  rw [coeff_monomial_mul']
  split_ifs
  · by_cases h : (f a).coeff (ν - s) = 0
    · left
      simp [h]
    · right
      exact ⟨⟨a, ⟨ν - s, mem_support_iff.mpr h⟩⟩, by simp⟩
  · left
    rfl

theorem single_power_monomial_coordinate (hM : fixed_degree_multiindex_card_bound) {q : ℕ} (k : Fin q) (D : ℕ) :
    (fun ν : bounded_multi_indices q D => (X k ^ D : MvPolynomial (Fin q) F).coeff ν.1) =
      Pi.single (⟨Finsupp.single k D, single_mem_bounded_multi_indices hM k D⟩ : bounded_multi_indices q D) 1 := by
  classical
  funext ν
  rw [coeff_X_pow, Pi.single_apply]
  by_cases h : ν = ⟨Finsupp.single k D, single_mem_bounded_multi_indices hM k D⟩
  · subst h
    simp
  · have h' : Finsupp.single k D ≠ ν.1 := fun h' => h (Subtype.ext h'.symm)
    simp [h, h']

theorem number_field_degree_bound_spec {q m : ℕ} (hq : 0 < q) (hm : 0 < m) : m ≤ number_field_degree_bound q m ∧ 2 ≤ number_field_degree_bound q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  have h3 : 1 ≤ q * m ^ 2 ^ q := Nat.mul_pos hq (by positivity)
  unfold number_field_degree_bound
  omega

theorem pol_103 {q m R : ℕ} (hq : 0 < q) (hm : 0 < m) (hR : R ≤ (number_field_degree_bound q m + 1) ^ (q - 1)) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((R - 1 : ℕ) : ℝ) * c + 2 * d * (R : ℝ) ^ 2 + d * Real.log R ≤ polynomial_degree_bound_13 q m * (c + d) := by
  set N := number_field_degree_bound q m + 1
  have hN : 3 ≤ N := by have := (number_field_degree_bound_spec hq hm).2; omega
  have ten_101 : N ^ (q - 1) ≤ N ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : R - 1 ≤ polynomial_degree_bound_13 q m := by
    show R - 1 ≤ N ^ (2 * q)
    omega
  have h2 : 3 * R ^ 2 ≤ polynomial_degree_bound_13 q m := by
    have hsq : R ^ 2 ≤ N ^ (2 * (q - 1)) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hR 2
    have h_loc_102 : 3 ≤ N ^ 2 := by nlinarith
    calc 3 * R ^ 2 ≤ N ^ 2 * N ^ (2 * (q - 1)) := Nat.mul_le_mul h_loc_102 hsq
      _ = polynomial_degree_bound_13 q m := by
        unfold polynomial_degree_bound_13
        rw [← pow_add]
        congr 1
        omega
  have exh_100 : Real.log R ≤ (R : ℝ) ^ 2 := by
    have hl : Real.log R ≤ R := Real.log_le_self (Nat.cast_nonneg R)
    have h_le_389 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos R with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ R := by exact_mod_cast h
        nlinarith
    linarith
  have h_loc_21736 : ((R - 1 : ℕ) : ℝ) ≤ polynomial_degree_bound_13 q m := by exact_mod_cast h1
  have h2' : 3 * (R : ℝ) ^ 2 ≤ polynomial_degree_bound_13 q m := by exact_mod_cast h2
  nlinarith [mul_le_mul_of_nonneg_right h_loc_21736 hc, mul_le_mul_of_nonneg_left exh_100 hd,
    mul_le_mul_of_nonneg_left h2' hd]

end polynomial_condition_of_system_and_homogeneity

open polynomial_condition_of_system_and_homogeneity in
theorem number_field_polynomial_relation_11 : polynomial_condition_of_system_and_homogeneity := by
  intro hN hM h_arg_14177 h_arg_13136 h_arg_5581 h_arg_11011 h_loc_13884 q m ι F _ _ _ f hf hz x
  classical
  have hc : 0 ≤ coeffHeight_1 f := logHeight_nonneg _
  have h0 : 0 ≤ logHeight (fun a => eval x (f a)) + polynomial_degree_bound_13 q m * (coeffHeight_1 f + finrank ℚ F) := by
    have := logHeight_nonneg (fun a => eval x (f a))
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [logHeight_eq_zero_of_subsingleton x]
    simpa using h0
  by_cases hx : x = 0
  · subst hx
    rw [logHeight_zero]
    simpa using h0
  obtain ⟨h_loc_17229, -⟩ := number_field_degree_bound_spec hq hm
  set E := number_field_degree_bound q m
  set R := (bounded_multi_indices q E).card
  set d := (finrank ℚ F : ℝ) with hd
  let e : bounded_multi_indices q (E - m) × ι → MvPolynomial (Fin q) F := fun p => monomial p.1.1 1 * f p.2
  have he : ∀ b, (e b).IsHomogeneous E := fun b => by
    have h1 : (monomial b.1.1 (1 : F)).IsHomogeneous (E - m) :=
      isHomogeneous_monomial _ (((hM q (E - m)).1 _).1 b.1.2)
    simpa [Nat.sub_add_cancel h_loc_17229] using h1.mul (hf b.2)
  obtain ⟨complexity_select_option, dif_105⟩ := h_arg_13136 F q E _ e he (h_arg_14177 hN q m ι F f hq hf hz)
  set M := Matrix.of fun μ ν : bounded_multi_indices q E => (e (complexity_select_option μ)).coeff ν
  let w : bounded_multi_indices q E → F := fun μ => eval x (e (complexity_select_option μ))
  let A : Fin q × bounded_multi_indices q E → F := fun p => M.adjugate ⟨Finsupp.single p.1 E, single_mem_bounded_multi_indices hM p.1 E⟩ p.2
  have local_valuation_transfer_of_variable_family : M.det • x ^ E = fun k => ∑ μ, A (k, μ) * w μ := by
    funext k
    have h1 := congrArg (eval x) (h_arg_5581 F q E _ e complexity_select_option he (X k ^ E) (isHomogeneous_X_pow _ _))
    simp only [map_mul, eval_C, map_pow, eval_X, map_sum] at h1
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, h1, single_power_monomial_coordinate hM k E, Matrix.single_one_vecMul]
    rfl
  have coefficient_linear_map_3 : (E : ℝ) * logHeight x ≤ d * Real.log R + logHeight A + logHeight w := by
    rw [← logHeight_pow, ← logHeight_smul_eq_logHeight _ dif_105, local_valuation_transfer_of_variable_family, hd, ← totalWeight_eq_finrank]
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using logHeight_linearMap_apply_le A w
  have hA : logHeight A ≤ ((R - 1 : ℕ) : ℝ) * coeffHeight_1 f + 2 * d * (R : ℝ) ^ 2 := by
    have h1 : logHeight A ≤ logHeight (fun p : bounded_multi_indices q E × bounded_multi_indices q E => M.adjugate p.1 p.2) :=
      logHeight_comp_le (fun p : Fin q × bounded_multi_indices q E => ((⟨Finsupp.single p.1 E, single_mem_bounded_multi_indices hM p.1 E⟩ :
        bounded_multi_indices q E), p.2)) (fun p : bounded_multi_indices q E × bounded_multi_indices q E => M.adjugate p.1 p.2)
    have h2 := h_arg_11011 F (bounded_multi_indices q E) (Σ a, (f a).support) M (fun p => (f p.1).coeff p.2)
      (fun μ ν => monomial_mul_coeff_zero_or_in_support f (complexity_select_option μ).1.1 (complexity_select_option μ).2 ν.1) dif_105
    rw [Fintype.card_coe] at h2
    exact h1.trans h2
  have hw : logHeight w ≤ ((E - m : ℕ) : ℝ) * logHeight x + logHeight (fun a => eval x (f a)) := by
    have h1 : logHeight w ≤ logHeight (fun p : bounded_multi_indices q (E - m) × ι =>
        eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) := by
      have hcomp : w = (fun p : bounded_multi_indices q (E - m) × ι => eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) ∘ complexity_select_option :=
        funext fun μ => map_mul _ _ _
      rw [hcomp]
      exact logHeight_comp_le _ _
    rw [logHeight_fun_mul_eq (bounded_monomial_eval_ne_zero hM hx) (eval_family_ne_zero f hz hx)] at h1
    linarith [h_loc_13884 F q (E - m) x]
  have hconst := pol_103 hq hm ((hM q E).2 hq) hc (Nat.cast_nonneg (finrank ℚ F))
  rw [Nat.cast_sub h_loc_17229] at hw
  nlinarith

end w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation
