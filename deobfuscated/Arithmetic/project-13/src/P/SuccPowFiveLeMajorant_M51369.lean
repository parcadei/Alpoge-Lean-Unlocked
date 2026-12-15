import P.EvalFrobeniusScaling_M51173
import P.MapEvalNestedMvPolynomial_M90901

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.local_taylor_congruence
  w_arith.V.CoprimeSumHypotheses.arithmetic_polynomial_condition_3
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem constant_coordinate_eval_mem {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → padic_matrix_set_transform p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    eval_nested_mv_polynomial (fun g => (C (c₀ g) : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine graded_polynomial_evaluation_bound
    (fun e : ℕ => {Q | Q ∈ weight_filtration_1 p (fun _ : Fin s => n) (padic_matrix_set_transform p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => mem_iff_support_weight_le.2 fun d hd => (mem_iff_support_weight_le.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (weight_filtration_1 p (fun _ : Fin s => n) (padic_matrix_set_transform p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : padic_matrix_set_transform p →+* Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) m]
    exact constant_mem_unit_weight_filtration _ le_rfl
  · have h := mul_mem_weight_filtration_add_2 hQ hQ'
    change Q * Q' ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact constant_mem_unit_weight_filtration _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := SeparatingFormFamily.variable_mem_weight_filtration_const_two p (padic_matrix_set_transform p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [exists_monic_division_degree_bound] using h

private theorem succ_pow_five_le_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem generator_step_product_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := succ_pow_five_le_majorant hS.1
  have hmono := hS.1.1
  have local_valuation_transfer_of_variable_family : ∀ b, b ≤ G b := by
    intro b
    have h_lt_190 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at h_lt_190
    omega
  set X := G (g + (2 * g + 1)) with hX
  have h_le_6348 : g ≤ X := le_trans (by omega) (local_valuation_transfer_of_variable_family (g + (2 * g + 1)))
  have h_le_511 : c₂ ≤ X := h₂.trans (hmono (by omega))
  have exists_mvpolynomial_of_bivariate : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have h_loc_10886 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (h_loc_10886.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := exists_mvpolynomial_of_bivariate.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := le_iterate_of_growth local_valuation_transfer_of_variable_family 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem polynomial_condition_of_siegel_step_1 : arithmetic_polynomial_condition_3 := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, h_loc_21030, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have h_loc_15276 := hB.2.1
  have h_mem_1894 := hB.2.2.1
  have h_loc_15666 := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := generator_step_product_bound hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, h_loc_13222, b₀, e₀, h_mem_1386⟩ := h_loc_21030
  by_cases hU : Nontrivial (localized_polynomial_adjoin_root 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := exists_padic_polynomial_transform 𝓜 c exists_ad_nilpotent_eigenvector_of_row_pairings
    exact absurd φ.domain_nontrivial hU
  obtain ⟨h_arg_5988, successor_relation_term, h_le_3767, h_arg_8819⟩ := exists_series_with_root_constant 𝓜 c hM hc
  set h_mem_1173 := witt_coordinates 𝓜 c with hTU
  set h_loc_11205 := witt_vector_family_1 𝓜 c with hcU
  set measure_parameter := AdjoinRoot.root (localized_polynomial 𝓜 c) with hθ₀
  set D := eval_nested_mv_polynomial h_loc_11205 h_mem_1173 𝓜.dl with h_arg_1973
  have hD : IsUnit D := h_arg_8819.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := localized_polynomial_adjoin_root 𝓜 c))
  set u : localized_polynomial_adjoin_root 𝓜 c := ↑hD0.unit⁻¹ with h_arg_9824
  have h_loc_23061 : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (localized_polynomial_adjoin_root 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p measure_parameter) h_mem_1173 with hx
  set y : Option (Option (Fin s)) → WittVector p (localized_polynomial_adjoin_root 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, h_arg_469, h_arg_8949, hsub⟩ := SeparatingFormFamily.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) n _ (localized_polynomial_adjoin_root 𝓜 c) y
  have hTy' : ∀ l, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y 1 (h_mem_1173 l) := fun l =>
    SeparatingFormFamily.bounded_adjoin_generator_2 p (padic_matrix_set_transform p) n y (some (some l))
  have h_loc_19835 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y 1 (WittVector.teichmuller p measure_parameter) :=
    SeparatingFormFamily.bounded_adjoin_generator_2 p (padic_matrix_set_transform p) n y (some none)
  have h_loc_4646 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y 1 (WittVector.teichmuller p u) :=
    SeparatingFormFamily.bounded_adjoin_generator_2 p (padic_matrix_set_transform p) n y none
  have h_loc_9721 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p measure_parameter) := by
    rw [Nat.cast_one]; exact h_loc_19835
  have huy : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact h_loc_4646
  have h_mem_2362 : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y 1 (h_loc_11205 i) := fun i => by
    have h := witt_map_adjoin_representation (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_loc_8028 : ∀ l, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n x 1 (h_mem_1173 l) := fun l =>
    SeparatingFormFamily.bounded_adjoin_generator_2 p (padic_matrix_set_transform p) n x (some l)
  have hcx : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n x 1 (h_loc_11205 i) := fun i => by
    have h := witt_map_adjoin_representation (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_loc_1804 : ∀ m : ℤ, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y g (m : WittVector p (localized_polynomial_adjoin_root 𝓜 c)) := fun m =>
    boa_100 (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set AffineLieDomainMap := 𝓜.W.map (eval_nested_mv_polynomial h_loc_11205 h_mem_1173) with h_loc_23711
  have h_le_1 : AffineLieDomainMap.natDegree ≤ g := Polynomial.natDegree_map_le.trans h_mem_1894.1
  have h_loc_16232 : ∀ k, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((2 * g + 1 : ℕ) : ℝ) (AffineLieDomainMap.coeff k) := fun k => by
    rw [h_loc_23711, Polynomial.coeff_map]
    exact boa_100 (adjoin_evaluation_degree_bound y h_loc_11205 h_mem_1173 h_mem_2362 hTy' _ (h_mem_1894.2 k).1) (by omega)
  have h_loc_349 : AffineLieDomainMap.eval h_arg_5988 = 0 := by rw [h_loc_23711, Polynomial.eval_map]; exact h_arg_8819.2.1
  have h_exists_135 : graded_configuration_bound I h_loc_11205 := solution_map (WittVector.map (algebraMap (padic_matrix_set_transform p) (localized_polynomial_adjoin_root 𝓜 c))) hc
  obtain ⟨-, -, h_loc_20351⟩ := h_mem_1386 (WittVector p (localized_polynomial_adjoin_root 𝓜 c)) h_loc_11205 h_mem_1173 h_arg_5988 successor_relation_term h_exists_135 h_arg_8819.1 h_arg_8819.2.1 h_arg_8819.2.2
  have h_loc_18684 : (successor_relation_term e₀).coeff 0 * ((Polynomial.derivative AffineLieDomainMap).eval h_arg_5988).coeff 0 = 1 := by
    rw [h_loc_23711, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (successor_relation_term e₀ * eval_polynomial_mv_polynomial h_loc_11205 h_mem_1173 h_arg_5988 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [h_loc_20351, WittVector.one_coeff_zero]
  have h_loc_9611 : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (eval_polynomial_mv_polynomial h_loc_11205 h_mem_1173 h_arg_5988 a').coeff 0 = (eval_polynomial_mv_polynomial h_loc_11205 h_mem_1173
          (WittVector.teichmuller p measure_parameter) a').coeff 0 := by
    intro a'
    have e1 := derivation_eval_nested_polynomial WittVector.constantCoeff h_loc_11205 h_mem_1173 h_arg_5988 a'
    have e2 := derivation_eval_nested_polynomial WittVector.constantCoeff h_loc_11205 h_mem_1173 (WittVector.teichmuller p measure_parameter) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, h_le_3767, WittVector.teichmuller_coeff_zero]
  have h_loc_12398 : (successor_relation_term e₀).coeff 0 =
      u * (eval_polynomial_mv_polynomial h_loc_11205 h_mem_1173 (WittVector.teichmuller p measure_parameter) (𝓜.el e₀)).coeff 0 := by
    rw [← h_loc_9611, ← h_arg_8819.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, h_loc_23061, one_mul]
  have h_loc_6084 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((successor_relation_term e₀).coeff 0)) := by
    rw [h_loc_12398, map_mul]
    have hz := bounded_adjoin_teichmuller_const (bounded_adjoin_polynomial_specialization y h_loc_11205 h_mem_1173 h_mem_2362 hTy' (𝓜.el e₀) (h_loc_15666 e₀) h_loc_9721)
    exact boa_100 (h_arg_8949 _ _ _ _ huy hz) (by omega)
  have h_loc_20000 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y c₁ h_arg_5988 :=
    hR₁ p (padic_matrix_set_transform p) _ (localized_polynomial_adjoin_root 𝓜 c) y AffineLieDomainMap h_arg_5988 ((successor_relation_term e₀).coeff 0) h_le_1 h_loc_16232 h_loc_349 h_loc_18684
      (by rw [h_le_3767]; exact boa_100 h_loc_9721 (by omega)) h_loc_6084
  set h_loc_9331 : WittVector p (localized_polynomial_adjoin_root 𝓜 c) := ↑hD.unit⁻¹ with h_mem_583
  have h_loc_1639 : D * h_loc_9331 = 1 := hD.mul_val_inv
  have h_loc_18655 : h_loc_9331.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [h_loc_23061, ← WittVector.mul_coeff_zero, h_loc_1639, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (localized_polynomial_adjoin_root 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have h_loc_14663 : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have h_loc_17360 : ∀ k, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y g (q.coeff k) := by
    intro k
    have hlo_117 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y g D := adjoin_evaluation_degree_bound y h_loc_11205 h_mem_1173 h_mem_2362 hTy' _ h_loc_15276.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact hlo_117
      · simpa using h_loc_1804 0
    have hB' : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using h_loc_1804 1
      · simpa using h_loc_1804 0
    exact (h_arg_469 g _ _ hA' (h_arg_469 g _ _ hB' hB').2).1
  have h_loc_21062 : q.eval h_loc_9331 = 0 := by simp [hq, h_loc_1639]
  have h_loc_17830 : u * ((Polynomial.derivative q).eval h_loc_9331).coeff 0 = 1 := by
    simp [hq, mul_comm u, h_loc_23061]
  have h_loc_13212 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y c₂ h_loc_9331 :=
    hR₂ p (padic_matrix_set_transform p) _ (localized_polynomial_adjoin_root 𝓜 c) y q h_loc_9331 u h_loc_14663 h_loc_17360 h_loc_21062 h_loc_17830
      (by rw [h_loc_18655]; exact boa_100 huy hg1) (boa_100 huy hg1)
  have hvy : ∀ f, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y (c₂ + (g + g * c₁) : ℕ) (successor_relation_term f) := by
    intro f
    have e : successor_relation_term f = h_loc_9331 * eval_polynomial_mv_polynomial h_loc_11205 h_mem_1173 h_arg_5988 (𝓜.el f) := by
      rw [← h_arg_8819.2.2 f, ← mul_assoc, mul_comm h_loc_9331, h_loc_1639, one_mul]
    rw [e]
    exact h_arg_8949 _ _ _ _ h_loc_13212 (bounded_adjoin_polynomial_specialization y h_loc_11205 h_mem_1173 h_mem_2362 hTy' (𝓜.el f) (h_loc_15666 f) h_loc_20000)
  have h_loc_15097 : ev (padic_matrix_set_transform p) _ successor_relation_term P ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ successor_relation_term _ g hvy ⟨P, hP, rfl⟩
  have hne_103 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    bounded_adjoin_teichmuller_const (adjoin_evaluation_degree_bound x h_loc_11205 h_mem_1173 hcx h_loc_8028 _ h_loc_15276.1)
  have nonvanishing_on_closed_ball_of_frequently := SeparatingFormFamily.polynomial_parametrization_condition_holds p (padic_matrix_set_transform p) n (Option (Fin s)) (localized_polynomial_adjoin_root 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn h_loc_23061 hne_103 _ h_loc_15097
  set ω : Fin 𝓜.W.natDegree → Pol_101 (padic_matrix_set_transform p) (fun _ : Fin s => n) := fun k =>
    eval_nested_mv_polynomial (fun g => (C ((c g).coeff 0) : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have h_mem_1380 : ∀ k, ω k ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine mem_iff_support_weight_le.2 fun d hd => (mem_iff_support_weight_le.1 (constant_coordinate_eval_mem hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h_mem_1894.2 k).1) hq'
  have h_loc_15603 : ∀ k : ℕ, ev (padic_matrix_set_transform p) _ h_mem_1173 (eval_nested_mv_polynomial
      (fun g => (C ((c g).coeff 0) : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        eval_nested_mv_polynomial (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c) (coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, map_eval_nested_mv_polynomial]
    have e1 : ((ev (padic_matrix_set_transform p) (fun _ : Fin s => n) h_mem_1173 : Pol_101 (padic_matrix_set_transform p) (fun _ : Fin s => n) →+* localized_polynomial_adjoin_root 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n)) = coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c := by
      funext i; simp [polynomial_generator, specialization_eq_algebra_map_1]
    have e2 : ((ev (padic_matrix_set_transform p) (fun _ : Fin s => n) h_mem_1173 : Pol_101 (padic_matrix_set_transform p) (fun _ : Fin s => n) →+* localized_polynomial_adjoin_root 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n)) = coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s := by
      funext l
      simp [ev, h_mem_1173, witt_coordinates, prime_polynomial_generators]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : measure_parameter ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (padic_matrix_set_transform p) _ h_mem_1173 (ω k) * measure_parameter ^ (k : ℕ) := by
    have h0 := localized_root_vanishes 𝓜 c
    rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, h_loc_15603]
    rw [← Finset.sum_range (fun k => eval_nested_mv_polynomial (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c) (coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s)
      (𝓜.W.coeff k) * measure_parameter ^ k)]
    linear_combination h0
  obtain ⟨A, hA, h_mem_1180⟩ := adjoin_filtration_weight_bound ω h_mem_1380 hθ nonvanishing_on_closed_ball_of_frequently
  refine ⟨A, fun j => mem_iff_support_weight_le.2 fun d hd => (mem_iff_support_weight_le.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := char_p_of_padic_map (algebraMap (padic_matrix_set_transform p) S)
  obtain ⟨φ, hφ, h_loc_13818⟩ := exists_padic_polynomial_transform 𝓜 c exists_ad_nilpotent_eigenvector_of_row_pairings
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g) with h_mem_621
  have hf : ∀ k, φ (algebraMap (padic_matrix_set_transform p) (localized_polynomial_adjoin_root 𝓜 c) k) = algebraMap (padic_matrix_set_transform p) S k := fun k => by
    rw [← specialization_eq_algebra_map_1, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ h_loc_11205 = cS := by
    funext g; ext j; simp [h_loc_11205, witt_vector_family_1, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ h_mem_1173 = T := by
    funext i; ext j; simp [h_mem_1173, witt_coordinates, WittVector.map_coeff, hφ]
  have hS2 := presentation_map 𝓜 (WittVector.map φ) h_arg_8819
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ h_arg_5988 = Θ := by
    refine witt_simple_root_unique (𝓜.W.map (eval_nested_mv_polynomial cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact exists_ad_nilpotent_eigenvector_of_row_pairings.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, h_le_3767, h_loc_13818]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_mem_895 : graded_configuration_bound I cS := solution_map (WittVector.map (algebraMap (padic_matrix_set_transform p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_mem_895 exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2).1).map
        WittVector.constantCoeff
  have wed_100 : (fun f => WittVector.map φ (successor_relation_term f)) = v := by
    funext f
    apply exists_ad_nilpotent_eigenvector_of_row_pairings.1.mul_left_cancel
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (eval_nested_mv_polynomial cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, h_arg_1973, map_eval_nested_mv_polynomial, hP', hC]
  have key := congrArg φ h_mem_1180
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', h_loc_13818, ← eval_frobenius_scaling φ hf successor_relation_term P, wed_100] at key
  simp only [← eval_frobenius_scaling φ hf h_mem_1173, show (fun l => WittVector.map φ (h_mem_1173 l)) = T from hC] at key
  exact key

end w_arith.V.CoprimeSumHypotheses

end

end

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.local_taylor_congruence w_arith.V.CoprimeSumHypotheses.PolynomialSubstitution_9
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section PolynomialSubstitution_9
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ Unit)
  (c : γ → WittVector p (padic_matrix_set_transform p)) (n : ℕ) (hn : 0 < n)

private theorem auxiliary_polynomial_component (i : Fin (polynomial_list (padic_auxiliary_polynomial_1 𝓜 c)).length) :
    Fact (Irreducible (indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n (padic_auxiliary_polynomial_1 𝓜 c) hn i)) :=
  ⟨indexed_lift_irreducible (padic_matrix_set_transform p) s n (padic_auxiliary_polynomial_monic 𝓜 c) hn i⟩

private abbrev presentation_component_type (i : Fin (polynomial_list (padic_auxiliary_polynomial_1 𝓜 c)).length) : Type :=
  AdjoinRoot (indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n (padic_auxiliary_polynomial_1 𝓜 c) hn i)

private def presentation_component_map (i : Fin (polynomial_list (padic_auxiliary_polynomial_1 𝓜 c)).length) :
    polynomial_coefficient_ring (padic_matrix_set_transform p) s n →ₐ[padic_matrix_set_transform p] presentation_component_type 𝓜 c n hn i :=
  ((Algebra.ofId (factorization_ring (padic_matrix_set_transform p) s n) (presentation_component_type 𝓜 c n hn i)).restrictScalars (padic_matrix_set_transform p)).comp
    (IsScalarTower.toAlgHom (padic_matrix_set_transform p) (polynomial_coefficient_ring (padic_matrix_set_transform p) s n) (factorization_ring (padic_matrix_set_transform p) s n))

private def indexed_witt_lift_1 (i : Fin (polynomial_list (padic_auxiliary_polynomial_1 𝓜 c)).length) :
    WittCoordinateLift p (Fin s) (presentation_component_type 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then presentation_component_map 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem indexed_witt_lift_transform (i : Fin (polynomial_list (padic_auxiliary_polynomial_1 𝓜 c)).length) :
    ev (padic_matrix_set_transform p) (fun _ : Fin s => n) (indexed_witt_lift_1 𝓜 c n hn i) = presentation_component_map 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, indexed_witt_lift_1, w.2]
    rfl

private theorem auxiliary_embedding_injective (i : Fin (polynomial_list (padic_auxiliary_polynomial_1 𝓜 c)).length) :
    Function.Injective (presentation_component_map 𝓜 c n hn i) := by
  have := auxiliary_polynomial_component 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (polynomial_coefficient_ring (padic_matrix_set_transform p) s n) (factorization_ring (padic_matrix_set_transform p) s n)
  exact (algebraMap (factorization_ring (padic_matrix_set_transform p) s n) (presentation_component_type 𝓜 c n hn i)).injective h

private theorem auxiliary_embedding_comp_constant (i : Fin (polynomial_list (padic_auxiliary_polynomial_1 𝓜 c)).length) :
    matrix_period_point (indexed_witt_lift_1 𝓜 c n hn i) = (presentation_component_map 𝓜 c n hn i).comp (constant_degree_atlas (padic_matrix_set_transform p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [matrix_period_point, indexed_witt_lift_1, hn, constant_degree_atlas, coordinate_relation_term_3]

private theorem component_polynomial_evaluation (i : Fin (polynomial_list (padic_auxiliary_polynomial_1 𝓜 c)).length) :
    ((indexed_polynomial_component (padic_auxiliary_polynomial_1 𝓜 c) i).map
      (matrix_period_point (indexed_witt_lift_1 𝓜 c n hn i) :
        MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* presentation_component_type 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (matrix_period_point (indexed_witt_lift_1 𝓜 c n hn i) :
      MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* presentation_component_type 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (factorization_ring_hom (padic_matrix_set_transform p) s n hn) := by
    rw [auxiliary_embedding_comp_constant]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end PolynomialSubstitution_9

theorem arithmetic_bound_of_dedekind_valuations : polynomial_size_arithmetic_bound_1 := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : padic_coordinate_polynomial 𝓜 c = 0
  · refine ⟨0, fun _ => padic_matrix_set_transform p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' scale_eq_1 v' h _ => ?_⟩
    exfalso
    have h0 : (eval_nested_mv_polynomial (witt_vector_family c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [coeff_zero_nested_eval]
      change matrix_period_point T' (padic_coordinate_polynomial 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := padic_auxiliary_polynomial_1 𝓜 c with h_arg_8980
  have hq : q.Monic := padic_auxiliary_polynomial_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n q hn i)) := auxiliary_polynomial_component 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (presentation_component_type 𝓜 c n hn i))
      (v : WittCoordinateLift p Φ (presentation_component_type 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        WittCoordinatePoint 𝓜 p c (indexed_witt_lift_1 𝓜 c n hn i) Θ v := fun i =>
    auxiliary_polynomial_specialization_bound 𝓜 hM hc _ _
      (by
        rw [auxiliary_embedding_comp_constant, AlgHom.comp_apply]
        intro h0
        have h1 : constant_degree_atlas (padic_matrix_set_transform p) s n hn (padic_coordinate_polynomial 𝓜 c) = 0 :=
          auxiliary_embedding_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (constant_degree_atlas_injective (padic_matrix_set_transform p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (padic_auxiliary_polynomial_1 𝓜 c).map (matrix_period_point (indexed_witt_lift_1 𝓜 c n hn i) :
            MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* presentation_component_type 𝓜 c n hn i) =
              (indexed_polynomial_component q i * polynomial_list_entry q i).map (matrix_period_point (indexed_witt_lift_1 𝓜 c n hn i) :
                MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* presentation_component_type 𝓜 c n hn i) by rw [indexed_factor_mul_complement hq i],
          Polynomial.map_mul, Polynomial.eval_mul, component_polynomial_evaluation, zero_mul])
  choose Θ v h_le_3767 exists_ad_nilpotent_eigenvector_of_row_pairings using hex
  let G : Option (Fin s) → MvPolynomial Φ (padic_matrix_set_transform p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have h_loc_23745 : ∀ i, graded_configuration_bound I (witt_vector_family c (presentation_component_type 𝓜 c n hn i)) := fun i =>
    solution_map (WittVector.map (algebraMap (padic_matrix_set_transform p) (presentation_component_type 𝓜 c n hn i))) hc
  have com_102 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm (polynomial_list_entry q i))) =
        ((polynomial_list_entry q i).map (matrix_period_point (indexed_witt_lift_1 𝓜 c n hn j) :
          MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (h_loc_23745 j) (exists_ad_nilpotent_eigenvector_of_row_pairings j).1 (exists_ad_nilpotent_eigenvector_of_row_pairings j).2.1 (exists_ad_nilpotent_eigenvector_of_row_pairings j).2.2
    have h_mem_1968 := (hCe _ _ _ _ _ (h_loc_23745 j) (exists_ad_nilpotent_eigenvector_of_row_pairings j).1 (exists_ad_nilpotent_eigenvector_of_row_pairings j).2.1 (exists_ad_nilpotent_eigenvector_of_row_pairings j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (indexed_witt_lift_1 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff h_mem_1968
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aeval_option_equiv_symm]
    rfl
  refine ⟨(polynomial_list q).length, presentation_component_type 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, indexed_witt_lift_1 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm (polynomial_list_entry q i)),
    fun i => ⟨exists_ad_nilpotent_eigenvector_of_row_pairings i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [indexed_witt_lift_transform]; exact auxiliary_embedding_injective 𝓜 c n hn i
  · refine (total_degree_aeval_le_of_weighted_homogeneous G hG _).trans ?_
    have hsym := total_degree_option_equiv_symm_le_1 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h_arg_8980, padic_auxiliary_polynomial_1, Polynomial.coeff_map]
        exact (total_degree_nested_eval_le _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm (indexed_polynomial_component q i) ≠ 0 := fun h =>
      (indexed_component_monic hq i).ne_zero
        ((optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm (polynomial_list_entry q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => indexed_component_monic hq k).ne_zero
        ((optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← indexed_factor_mul_complement hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [com_102]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (h_loc_23745 i) (exists_ad_nilpotent_eigenvector_of_row_pairings i).1 (exists_ad_nilpotent_eigenvector_of_row_pairings i).2.1 (exists_ad_nilpotent_eigenvector_of_row_pairings i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, constant_coeff_specialized_polynomial, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← indexed_factor_mul_complement hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h_le_3767 i, component_polynomial_evaluation] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [polynomial_list_entry, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h_le_3767 j]
      exact component_polynomial_evaluation 𝓜 c n hn j
  · intro Ω' _ _ T' scale_eq_1 v' h hinj
    have h_loc_2521 : graded_configuration_bound I (witt_vector_family c Ω') :=
      solution_map (WittVector.map (algebraMap (padic_matrix_set_transform p) Ω')) hc
    obtain ⟨h_arg_8115, v'', h'', h_arg_6539, hv''⟩ := exists_derivative_of_vanishing 𝓜 hM hc hn h
    let μ : factorization_ring (padic_matrix_set_transform p) s n →ₐ[padic_matrix_set_transform p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (polynomial_coefficient_ring (padic_matrix_set_transform p) s n) (factorization_ring (padic_matrix_set_transform p) s n) x) =
        ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T').comp (constant_degree_atlas (padic_matrix_set_transform p) s n hn) = matrix_period_point T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, constant_degree_atlas, rename_X, matrix_period_point, aeval_X, ev]
        exact aeval_X _ _
    have h_ne_zero_699 : (q.map (matrix_period_point T' : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* Ω')).eval (scale_eq_1.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (constant_coeff_specialized_polynomial c T' scale_eq_1 𝓜.W).symm
    rw [← prod_indexed_components hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h_ne_zero_699
    obtain ⟨i, -, hi⟩ := h_ne_zero_699
    have hcomp : (μ : factorization_ring (padic_matrix_set_transform p) s n →+* Ω').comp (factorization_ring_hom (padic_matrix_set_transform p) s n hn) =
        (matrix_period_point T' : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have scaled_root_bound : Polynomial.eval₂ (μ : factorization_ring (padic_matrix_set_transform p) s n →+* Ω') (scale_eq_1.coeff 0)
        (indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n q hn i) = 0 := by
      rw [indexed_polynomial_lift_1, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n q hn i) μ (scale_eq_1.coeff 0) scaled_root_bound
    have h_loc_19139 : ∀ x, χ (presentation_component_map 𝓜 c n hn i x) = ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of scaled_root_bound
    have h_loc_18004 : χ (AdjoinRoot.root _) = scale_eq_1.coeff 0 := AdjoinRoot.lift_root scaled_root_bound
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω') ∘
        witt_vector_family c (presentation_component_type 𝓜 c n hn i) = witt_vector_family c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω') ∘ indexed_witt_lift_1 𝓜 c n hn i =
        witt_lift_transform n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, indexed_witt_lift_1, witt_lift_transform]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h_loc_19139, ev]
        exact aeval_X _ _
      · simp [hk]
    have h_loc_12400 := presentation_map 𝓜 (WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω')) (exists_ad_nilpotent_eigenvector_of_row_pairings i)
    rw [hP, hT] at h_loc_12400
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (padic_matrix_set_transform p) Ω').injective p
    have h_loc_16972 : WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω') (Θ i) = h_arg_8115 := by
      refine witt_simple_root_unique (𝓜.W.map (eval_nested_mv_polynomial (witt_vector_family c Ω') (witt_lift_transform n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h_loc_12400.2.1
      · rw [WittVector.map_coeff, h_le_3767 i, h_arg_6539]
        exact h_loc_18004.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ h_loc_2521 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h_loc_1475 : WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← h_loc_16972]
      exact h_loc_12400.2.2 f
    rw [← hv'' f j hj, ← h_loc_1475, WittVector.map_coeff]
    rfl

end w_arith.V.CoprimeSumHypotheses

end

end
