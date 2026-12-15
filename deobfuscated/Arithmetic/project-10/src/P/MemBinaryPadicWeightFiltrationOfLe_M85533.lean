import P.ExistsNonzeroIntegerSpecialization_M38878

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section tangent_finrank_eq_trdeg_of_adjoin_eq_top
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem mem_binary_padic_weight_filtration_of_le {Q : Pol_101 K dep} {γ γ' : ℝ} (h : Q ∈ weight_filtration_1 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weight_filtration_1 p dep K 1 γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ

private theorem one_mem_weight_filtration : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 0 := by
  simpa using pow_mem_weight_filtration_4 (p := p) (ω := 1) (γ := 0) (Q := (0 : Pol_101 K dep)) (zero_mem _) 0

private theorem exists_filtered_polynomial_pair {S T C V : Pol_101 K dep} (hS : S ∈ weight_filtration_1 p dep K 1 1) (hT : T ∈ weight_filtration_1 p dep K 1 1)
    (hC : C ∈ weight_filtration_1 p dep K 1 1) (hV : V ∈ weight_filtration_1 p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : Pol_101 K dep, α ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weight_filtration_1 p dep K 1 2 := mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hT) (by norm_num)
  have h_loc_16063 : C * V ∈ weight_filtration_1 p dep K 1 2 := mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ weight_filtration_1 p dep K 1 2 := Submodule.add_mem _ hST h_loc_16063
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G h_loc_25199 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_loc_19997, e₂⟩ := h_loc_25199
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hα₁) ?_) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 h_loc_16063 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hST hβ₁) ?_) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC h_loc_19997) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem exists_filtered_geometric_sum {B : Pol_101 K dep} (hB : B ∈ weight_filtration_1 p dep K 1 2) (N : ℕ) :
    ∃ γ : Pol_101 K dep, γ ∈ weight_filtration_1 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ weight_filtration_1 p dep K 1 2 :=
    Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le one_mem_weight_filtration (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le hγ (by push_cast; linarith))
      (mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem exists_filtered_bezout_triple {S T C V B : Pol_101 K dep} (hS : S ∈ weight_filtration_1 p dep K 1 1) (hT : T ∈ weight_filtration_1 p dep K 1 1)
    (hC : C ∈ weight_filtration_1 p dep K 1 1) (hV : V ∈ weight_filtration_1 p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : Pol_101 K dep, α ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ weight_filtration_1 p dep K 1 2 :=
    Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hT) (by norm_num)) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC hV) (by norm_num))
  have hB' : B ∈ weight_filtration_1 p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (mem_binary_padic_weight_filtration_of_le one_mem_weight_filtration (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := exists_filtered_polynomial_pair hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := exists_filtered_geometric_sum hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (mem_binary_padic_weight_filtration_of_le hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem variable_pow_mem_weight_filtration_3 (v : RelationTerm dep) (k : ℕ) (hk : (k : ℝ) * exists_monic_division_degree_bound p v ≤ 1) :
    (X v ^ k : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 1 := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end tangent_finrank_eq_trdeg_of_adjoin_eq_top

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem universal_witt_coeff_zero_2 (hn : 0 < n) (l : augmented_variable_index ι φ s) :
    (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : RelationTerm fun _ : augmented_variable_index ι φ s => n) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  exact dif_pos hn

private theorem coordinate_mem_weight_filtration_2 (hn : 0 < n) (l : augmented_variable_index ι φ s) :
    (X (⟨(l, 0), hn⟩ : RelationTerm fun _ : augmented_variable_index ι φ s => n) ^ p ^ (n - 1) : Pol_101 K fun _ : augmented_variable_index ι φ s => n) ∈
      weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine variable_pow_mem_weight_filtration_3 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem polynomial_criterion_holds_2 : augmented_witt_coefficient_decomposition := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  haveI : CharP (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (PrimeLocalAnalysis.padic_matrix_set_transform p)) p
  haveI : ExpChar (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : augmented_variable_index ι φ s → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : RelationTerm fun _ : augmented_variable_index ι φ s => n)
  have h_loc_16210 : disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (augmented_variable j f 0)) = x (augmented_variable j f 0) ^ p ^ (n - 1) := by
    rw [disjoint_average_norm_dist_bounds, aeval_X, universal_witt_coeff_zero_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) hn]
    rfl
  have h_loc_2694 : constant_atlas_hypotheses p (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn = x aeval_sum_eq_zero_iff ^ p ^ (n - 1) := rfl
  have hlo_150 : augmented_polynomial_family (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1 := rfl
  have hcoeff : (augmented_witt_lift (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (augmented_variable j f 2) * x aeval_sum_eq_zero_iff + x (augmented_variable j f 3) * x (augmented_variable j f 0) - 1 := by
    have e : (augmented_witt_lift (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
          (X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1 : MvPolynomial (augmented_variable_index ι φ s) ℤ)) := by
      rw [augmented_witt_lift, hlo_150]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) = x l :=
      fun l => universal_witt_coeff_zero_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((augmented_witt_lift (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (augmented_variable j f 2) ^ p ^ (n - 1) * constant_atlas_hypotheses p (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn +
        x (augmented_variable j f 3) ^ p ^ (n - 1) * disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (augmented_variable j f 0)) - 1 := by
    rw [hcoeff, h_loc_16210, h_loc_2694, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 :=
    fun l => coordinate_mem_weight_filtration_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) hn l
  have hT : constant_atlas_hypotheses p (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn ∈ weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := hx aeval_sum_eq_zero_iff
  have hV : disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (augmented_variable j f 0)) ∈ weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
    rw [h_loc_16210]
    exact hx _
  exact exists_filtered_bezout_triple (hx _) hT (hx _) hV hB a G

end w_arith.E.finsupp_integer_weight_compatibility
