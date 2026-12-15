import P.Core_M46214
import P.ExistsHomogeneousPair_M42316
import P.MemBinaryWeightFiltrationOfLe_M67784

noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem mul_mem_mul_weight_filtration {S : Submodule K (Pol_101 K dep)} {γ γ' : ℝ} {x y : Pol_101 K dep}
    (hx : x ∈ S * weight_filtration_1 p dep K 1 γ) (hy : y ∈ weight_filtration_1 p dep K 1 γ') :
    x * y ∈ S * weight_filtration_1 p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (mul_mem_weight_filtration_add_2 hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem constant_depth_weight_filtration_mono {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K 1 γ ≤ weight_filtration_1 p dep K 1 γ' :=
  fun _ hx => Alg_101.meb_100 (fun _ => le_rfl) h hx

private theorem valuation_mul_le_1 {M N P Q : Submodule K (Pol_101 K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

theorem polynomial_extension_bound_holds : polynomial_extension_bound_1 := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold cubic_place_bound at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have h_linIndep_45 : ∀ l : bid_100 r, 1 ≤ (fun _ : bid_100 r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : Pol_101 (padic_matrix_set_transform p) (fun _ : bid_100 r => m + 1) :=
    disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hT
  have pol_110 : T ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (bid_100 r)
        (padic_matrix_set_transform p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem (p := p) (K := padic_matrix_set_transform p) h_linIndep_45 (hl.pow (2 * κ + 1)))
  have h_mem_1604 : T ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k :=
    Alg_101.meb_100 (fun _ => le_rfl) (by exact_mod_cast
                                                    (by omega : 2 * (2 * κ + 1) ≤ k)) pol_110
  have h_mem_1886 : T ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) τ ((2 * κ + 1) / 2) := by
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    have h1 := adjoint_bound_mono (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [Alg_101.constant_label_weight] at h1
    have h2 := mem_iff_support_weight_le.1 pol_110 a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (q₁ q₂ : MvPolynomial (Fin 2) (padic_matrix_set_transform p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (padic_matrix_set_transform p) {V} ⊔ associated_submodule_2 p (padic_matrix_set_transform p) (m + 1) k (triple_witt_coordinates p (padic_matrix_set_transform p) r m) ⊔
        weighted_coordinate_set p (padic_matrix_set_transform p) r m D N κ k τ 1) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have h_loc_17865 : T = exponent_substitution p (padic_matrix_set_transform p) r m (disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) h) * disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (rename Sum.inl q₁) +
        V * disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => disjoint_average_norm_dist_bounds p (fun _ : bid_100 r => m + 1) (padic_matrix_set_transform p) (rename Sum.inl f)) e
      rw [hV, (hU p (padic_matrix_set_transform p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA : exponent_substitution p (padic_matrix_set_transform p) r m (disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) h) ∈
        weighted_coordinate_set p (padic_matrix_set_transform p) r m D N κ k τ 1 * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (exponent_substitution p (padic_matrix_set_transform p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine valuation_mul_le_1 ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (padic_matrix_set_transform p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (padic_matrix_set_transform p) r m).1 1 δ P hP
    have h_mem_1130 : disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (rename Sum.inl q₁) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      Alg_101.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem h_linIndep_45 (hq₁.rename_isHomogeneous))
    have h_mem_728 : disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (rename Sum.inl q₂) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k :=
      Alg_101.meb_100 (fun _ => le_rfl) (by exact_mod_cast
                                                      (by omega : 2 * (2 * κ + 1) -
                                                            (3 * κ + 2) ≤ k))
        (Alg_101.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem h_linIndep_45 (hq₂.rename_isHomogeneous)))
    rw [h_loc_17865]
    refine add_mem ?_ ?_
    · refine valuation_mul_le_1 le_sup_right (constant_depth_weight_filtration_mono ?_) (mul_mem_mul_weight_filtration hA h_mem_1130)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) h_mem_728
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_mem_1604, h_mem_1886⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [place_degree_bound] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : Pol_101 (padic_matrix_set_transform p) fun _ : bid_100 r => m + 1)))) h_mem_1604
  · have h_le_337 : δ ≤ 2 * κ + 1 := by omega
    have h_le_2470 : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   Alg_101.exists_homogeneous_decomposition h0 hh h_le_337 h_le_2470
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [exists_alg_closed_valuation_extension, place_degree_bound, gram_form_eq_quadratic_of_sum])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   Alg_101.exists_homogeneous_pair h0 hh h_le_337 h_le_2470
      exact key (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [exists_alg_closed_valuation_extension, place_degree_bound, gram_form_eq_quadratic_of_sum])

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
