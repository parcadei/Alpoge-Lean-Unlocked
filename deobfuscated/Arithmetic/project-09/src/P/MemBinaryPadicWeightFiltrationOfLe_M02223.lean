module
public import P.DifferentialGenericPoint_M06456

@[expose] public section

noncomputable section
namespace w_arith.V.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem mem_binary_padic_weight_filtration_of_le {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K 1 x) (h : x ≤ y) : Q ∈ weight_filtration_1 p dep K 1 y :=
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans h

theorem pow_mem_weight_filtration_2 {Q : Pol_101 K dep} {k : ℕ} (hQ : Q ∈ weight_filtration_1 p dep K 1 k) (a : ℕ) :
    Q ^ a ∈ weight_filtration_1 p dep K 1 ((a * k : ℕ) : ℝ) := by
  have h := pow_mem_weight_filtration_4 hQ a
  push_cast
  exact h

end degree

theorem projective_image_polynomial_criterion {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (κ : AdmissiblePolynomialFamily Φ B s) {l E p n : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => n}
    {R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Tow_100 Φ s => n} (h : κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l E p n c Q R) (a : ℕ) :
    AdmissiblePolynomialFamily.CommonFormallyEtaleHypersurfaceChart 𝓜 { κ with N := a * κ.N } (a * l) (a * E) p n c (Q ^ a) (R ^ a) := by
  intro S _ _ T Θ v u c' hdl hW wed_100
  have key := h S T Θ v u hdl hW wed_100
  have hg : AdmissiblePolynomialFamily.local_exponent_sum_sub_correction 𝓜 { κ with N := a * κ.N } (a * l) (a * E) v u = AdmissiblePolynomialFamily.local_exponent_sum_sub_correction 𝓜 κ l E v u ^ a := by
    show v (𝓜.normalized_coordinate_ratio κ.frame) ^ (a * l) * v κ.top ^ (a * E) * (((u κ.side)⁻¹ ^ (a * κ.N) : (WittVector p S)ˣ) :
        WittVector p S) = (v (𝓜.normalized_coordinate_ratio κ.frame) ^ l * v κ.top ^ E * (((u κ.side)⁻¹ ^ κ.N : (WittVector p S)ˣ) :
        WittVector p S)) ^ a
    rw [mul_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul', ← pow_mul', ← pow_mul']
  have hc : ∀ x : WittVector p S, (x ^ a).coeff 0 = x.coeff 0 ^ a := fun x => map_pow WittVector.constantCoeff x a
  have ht : AdmissiblePolynomialFamily.tower_1 𝓜 { κ with N := a * κ.N } v u = AdmissiblePolynomialFamily.tower_1 𝓜 κ v u := rfl
  rw [map_pow, map_pow, key, hg, ht, hc]
  ring

theorem polynomial_arithmetic_property : polynomial_domain_condition := by
  intro taylor elim γ Φ B _ s 𝓜 I hM hC n hn
  obtain ⟨D', hD'⟩ := taylor γ Φ B s 𝓜 I hM hC n (2 * (s + 1) * n) hn
  refine ⟨D', fun k a => ?_⟩
  obtain ⟨e₀, he₀⟩ := elim s n (a * k) hn
  refine ⟨max e₀ (a * k + D'), fun p _ hp c hc Q₀ h_monic_37 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, hme_112⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (Q₀ ^ a) (pow_ne_zero a h_monic_37) (pow_mem_weight_filtration_2 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, exists_weighted_homogeneous_monic_relation.trans (le_max_left _ _), h_loc_16210, fun i =>
    ⟨mem_binary_padic_weight_filtration_of_le (hme_112 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (pow_mem_weight_filtration_2 hR₀ a) (projective_image_polynomial_criterion 𝓜 κ hF a) (J i) (hme_112 i).1
  exact ⟨R', mem_binary_padic_weight_filtration_of_le hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end w_arith.V.local_taylor_congruence
