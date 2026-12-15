import P.ExistsNonzeroIntegerSpecialization_M38878

section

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

private theorem exists_filtered_polynomial_pair {S T C V : Pol_101 K dep} (hS : S ∈ weight_filtration_1 p dep K 1 1)
    (hT : T ∈ weight_filtration_1 p dep K 1 1)
    (hC : C ∈ weight_filtration_1 p dep K 1 1) (hV : V ∈ weight_filtration_1 p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : Pol_101 K dep, α ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weight_filtration_1 p dep K 1 2 := mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hT) (by norm_num)
  have h_loc_16063 : C * V ∈ weight_filtration_1 p dep K 1 2 := mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ weight_filtration_1 p dep K 1 2 := Submodule.add_mem _ hST h_loc_16063
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 hx G) (by push_cast; linarith),
        zero_mem _, by simp⟩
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
      · refine Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hα₁) ?_)
            (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 h_loc_16063 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hST hβ₁) ?_)
            (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC h_loc_19997) ?_) <;>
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

private theorem exists_filtered_bezout_triple {S T C V B : Pol_101 K dep} (hS : S ∈ weight_filtration_1 p dep K 1 1)
    (hT : T ∈ weight_filtration_1 p dep K 1 1)
    (hC : C ∈ weight_filtration_1 p dep K 1 1) (hV : V ∈ weight_filtration_1 p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : Pol_101 K dep, α ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ weight_filtration_1 p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ weight_filtration_1 p dep K 1 2 :=
    Submodule.add_mem _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hT) (by norm_num))
        (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hC hV) (by norm_num))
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
    (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : RelationTerm fun _ : augmented_variable_index ι φ s => n) := by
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
  haveI : ExpChar (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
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
          (X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1 :
              MvPolynomial (augmented_variable_index ι φ s) ℤ)) := by
      rw [augmented_witt_lift, hlo_150]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff
        (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) = x l :=
      fun l => universal_witt_coeff_zero_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((augmented_witt_lift (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (augmented_variable j f 2) ^ p ^ (n - 1) * constant_atlas_hypotheses p (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn +
        x (augmented_variable j f 3) ^ p ^ (n - 1) * disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (augmented_variable j f 0)) - 1 := by
    rw [hcoeff, h_loc_16210, h_loc_2694, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 :=
    fun l => coordinate_mem_weight_filtration_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) hn l
  have hT : constant_atlas_hypotheses p (PrimeLocalAnalysis.padic_matrix_set_transform p) n hn ∈ weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := hx aeval_sum_eq_zero_iff
  have hV : disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (augmented_variable j f 0)) ∈ weight_filtration_1 p (fun _ : augmented_variable_index ι φ s => n)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
    rw [h_loc_16210]
    exact hx _
  exact exists_filtered_bezout_triple (hx _) hT (hx _) hV hB a G

end w_arith.E.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem weighted_monomial_index_eq (m : ℕ) :
    weighted_monomial_index (φ := φ) (s := s) p n k τ (Finsupp.single (adjoint_relation_of_comparison n hn) m) = m := by
  unfold weighted_monomial_index
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [adjoint_relation_of_comparison, aeval_sum_eq_zero_iff, augmented_exponent]

theorem weighted_monomial_index_add (a b : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) :
    weighted_monomial_index p n k τ (a + b) = weighted_monomial_index p n k τ a + weighted_monomial_index p n k τ b := by
  unfold weighted_monomial_index
  exact map_add _ a b

theorem monomial_weight_completion (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n))
    (S : Finset (Mat_100 (fun _ : augmented_variable_index ι φ s => n)))
    (hS : F.support ⊆ S) :
    weighted_atlas_transform p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a))
        (F.coeff a) := by
  unfold weighted_atlas_transform
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem weighted_transform_add_1 (F G : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    weighted_atlas_transform p K n k hn τ N (F + G) = weighted_atlas_transform p K n k hn τ N F + weighted_atlas_transform p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [monomial_weight_completion p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    monomial_weight_completion p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    monomial_weight_completion p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem weighted_polynomial_transform_smul (c : K) (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    weighted_atlas_transform p K n k hn τ N (c • F) = c • weighted_atlas_transform p K n k hn τ N F := by
  rw [monomial_weight_completion p K n k hn τ N (c • F) F.support support_smul, weighted_atlas_transform, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def weighted_atlas_transform.augmented_polynomial_linear_map : Pol_101 K (fun _ : augmented_variable_index ι φ s => n) →ₗ[K] Pol_101 K (fun _ : augmented_variable_index ι φ s => n) where
  toFun := weighted_atlas_transform p K n k hn τ N
  map_add' := weighted_transform_add_1 p K n k hn τ N
  map_smul' := weighted_polynomial_transform_smul p K n k hn τ N

theorem weighted_transform_sum_1 {α : Type*} (S : Finset α) (f : α → Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    weighted_atlas_transform p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, weighted_atlas_transform p K n k hn τ N (f i) :=
  map_sum (weighted_atlas_transform.augmented_polynomial_linear_map p K n k hn τ N) f S

theorem weighted_monomial_homogenization (b : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) (c : K) :
    weighted_atlas_transform p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ b)) c := by
  classical
  rw [monomial_weight_completion p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem weighted_transform_mem_restrict_support (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n))
    (S : Set (Mat_100 (fun _ : augmented_variable_index ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a) ∈ S) :
    weighted_atlas_transform p K n k hn τ N F ∈ restrictSupport K S := by
  unfold weighted_atlas_transform
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem weighted_index_le_of_mem_support {F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} (hF : F ∈ augmented_weight_submodule p K n k τ N)
    {a : Mat_100 (fun _ : augmented_variable_index ι φ s => n)} (ha : a ∈ F.support) : weighted_monomial_index p n k τ a ≤ N := by
  unfold augmented_weight_submodule at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem weighted_transform_mul_2 (N' : ℕ) {F G : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} (hF : F ∈ augmented_weight_submodule p K n k τ N)
    (hG : G ∈ augmented_weight_submodule p K n k τ N') :
    weighted_atlas_transform p K n k hn τ (N + N') (F * G) = weighted_atlas_transform p K n k hn τ N F * weighted_atlas_transform p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, monomial_weight_completion p K n k hn τ N F F.support subset_rfl,
    monomial_weight_completion p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [weighted_transform_sum_1, weighted_monomial_homogenization]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := weighted_index_le_of_mem_support p K n k τ N hF ha
  have h2 := weighted_index_le_of_mem_support p K n k τ N' hG hb
  rw [monomial_mul, weighted_monomial_index_add,
    show N + N' - (weighted_monomial_index p n k τ a + weighted_monomial_index p n k τ b) =
        (N - weighted_monomial_index p n k τ a) + (N' - weighted_monomial_index p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem weighted_transform_of_polynomial_relation : weighted_atlas_transform (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (adjoint_relation_of_comparison n hn) ^ N := by
  rw [← C_1, C_apply, weighted_monomial_homogenization, X_pow_eq_monomial]
  congr 1
  simp [weighted_monomial_index]

theorem transform_mem_weighted_submodule {F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} (hF : F ∈ augmented_weight_submodule p K n k τ N) :
    weighted_atlas_transform p K n k hn τ N F ∈ weighted_polynomial_submodule p K n k τ N := by
  unfold weighted_polynomial_submodule
  refine weighted_transform_mem_restrict_support p K n k hn τ N F _ fun a ha => ?_
  show weighted_monomial_index p n k τ (a + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a)) = N
  rw [weighted_monomial_index_add, weighted_monomial_index_eq]
  have := weighted_index_le_of_mem_support p K n k τ N hF ha
  omega

theorem weighted_relation_degree_estimate (ω : augmented_variable_index ι φ s → ℝ) (a : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) (m : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (a + Finsupp.single (adjoint_relation_of_comparison n hn) m) =
            finrank_adjoin_le_card_of_galois_labels p ω a + m * (ω aeval_sum_eq_zero_iff * exists_monic_division_degree_bound p (adjoint_relation_of_comparison (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem distinguished_variable_degree_bound : exists_monic_division_degree_bound p (adjoint_relation_of_comparison (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [exists_monic_division_degree_bound, adjoint_relation_of_comparison, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem weighted_transform_mem_filtration {F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} (d : ℝ) (hF : F ∈ weight_filtration_1 p _ K 1 d) :
    weighted_atlas_transform p K n k hn τ N F ∈ weight_filtration_1 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold weight_filtration_1 at hF ⊢
  refine weighted_transform_mem_restrict_support p K n k hn τ N F _ fun a ha => ?_
  have h1 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show finrank_adjoin_le_card_of_galois_labels p 1 (a + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [weighted_relation_degree_estimate, distinguished_variable_degree_bound p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - weighted_monomial_index p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - weighted_monomial_index p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem augmented_transform_preserves_filtration {F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} (d : ℝ)
    (hF : F ∈ weight_filtration_1 p _ K (algebraic_independent_rat (ι := ι) (φ := φ) (s := s)) d) :
    weighted_atlas_transform p K n k hn τ N F ∈ weight_filtration_1 p _ K (algebraic_independent_rat (ι := ι) (φ := φ) (s := s)) d := by
  unfold weight_filtration_1 at hF ⊢
  refine weighted_transform_mem_restrict_support p K n k hn τ N F _ fun a ha => ?_
  have h1 : finrank_adjoin_le_card_of_galois_labels p algebraic_independent_rat a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show finrank_adjoin_le_card_of_galois_labels p algebraic_independent_rat (a + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a)) ≤ d
  have h0 : algebraic_independent_rat (ι := ι) (φ := φ) (s := s) aeval_sum_eq_zero_iff = 0 := rfl
  rw [weighted_relation_degree_estimate, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem augmented_weight_eq_normalized_index (a : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) :
    finrank_adjoin_le_card_of_galois_labels p (augmented_weights n k τ) a = (weighted_monomial_index p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [finrank_adjoin_le_card_of_galois_labels, weighted_monomial_index, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : augmented_weights n k τ l = (augmented_exponent n k τ l : ℝ) := by rcases l with l | u | q <;> simp [augmented_weights, augmented_exponent]
  simp only [exists_monic_division_degree_bound, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem mem_augmented_filtration_iff (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) (E : ℕ) :
    F ∈ weight_filtration_1 p _ K (augmented_weights n k τ) E ↔ F ∈ augmented_weight_submodule p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have h_loc_4613 : {a : Mat_100 (fun _ : augmented_variable_index ι φ s => n) | finrank_adjoin_le_card_of_galois_labels p (augmented_weights n k τ) a ≤ (E : ℝ)} =
      {a | weighted_monomial_index p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, augmented_weight_eq_normalized_index p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold weight_filtration_1 augmented_weight_submodule
  rw [h_loc_4613]

theorem specialize_monomial_add_single (e : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) (he : e (adjoint_relation_of_comparison n hn) = 0) (m : ℕ)
    (c : K) :
    exists_nonzero_integer_specialization K n hn (monomial (e + Finsupp.single (adjoint_relation_of_comparison n hn) m) c) = monomial e c := by
  have h1 : exists_nonzero_integer_specialization K n hn (X (adjoint_relation_of_comparison (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [exists_nonzero_integer_specialization]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold exists_nonzero_integer_specialization
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v wed_100 => ?_
  have hv' : v ≠ adjoint_relation_of_comparison n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp wed_100) he
  simp [hv']

theorem transform_specialization_eq_self {G : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} (hG : G ∈ weighted_polynomial_submodule p K n k τ N) :
    weighted_atlas_transform p K n k hn τ N (exists_nonzero_integer_specialization K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, weighted_monomial_index p n k τ b = N := fun b hb => by
    unfold weighted_polynomial_submodule at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, weighted_transform_sum_1]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := weighted_monomial_index_add p n k τ (b.erase (adjoint_relation_of_comparison n hn)) (Finsupp.single (adjoint_relation_of_comparison n hn) (b (adjoint_relation_of_comparison n hn)))
  rw [Finsupp.erase_add_single, weighted_monomial_index_eq, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (adjoint_relation_of_comparison n hn) + Finsupp.single (adjoint_relation_of_comparison n hn) (b (adjoint_relation_of_comparison n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [specialize_monomial_add_single K n hn _ Finsupp.erase_same, weighted_monomial_homogenization,
    show N - weighted_monomial_index p n k τ (b.erase (adjoint_relation_of_comparison n hn)) = b (adjoint_relation_of_comparison n hn) by omega]

end

theorem polynomial_relation_property_holds : polynomial_relation_existence_condition := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact weighted_transform_mul_2 p K n k hn τ N N' hF hG
  · exact weighted_transform_of_polynomial_relation p K n k hn τ N'
  · exact weighted_transform_add_1 p K n k hn τ N F G
  · exact weighted_polynomial_transform_smul p K n k hn τ N c F
  · exact transform_mem_weighted_submodule p K n k hn τ N hF
  · exact weighted_transform_mem_filtration p K n k hn τ N d hF
  · exact augmented_transform_preserves_filtration p K n k hn τ N d hF
  · exact mem_augmented_filtration_iff p K n k hn τ F E
  · exact transform_specialization_eq_self p K n k hn τ N hG

end w_arith.E.finsupp_integer_weight_compatibility

end

end
