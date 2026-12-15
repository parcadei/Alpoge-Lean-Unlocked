import P.MemMulOfLeOfLe_M08841
import P.TotalDegreePresentationLe_M21147
import P.LiftedVariableMemWeightFiltrationOne_M64962

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem weight_filtration_estimate_1 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k j : ℕ} {rel : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → Pol_101 K fun _ : ι => n} {x : Pol_101 K fun _ : ι => n}
    (h₁ : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 k) (h₂ : x ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j))
    (h₃ : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w_arith.associated_submodule_2 p K n k rel ⊔
      w_arith.null p K n k rel τ γ U j) * weight_filtration_1 p (fun _ : ι => n) K 1 k) :
    x ∈ w_arith.null p K n k rel τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h₁, h₂⟩, (Submodule.mem_iInf _).2 h₃⟩)

private theorem filtration_of_component_bounds {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k d transfer_of_algebraic_independent_images : ℕ} {rel : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → Pol_101 K fun _ : ι => n} (F : ℕ → Pol_101 K fun _ : ι => n) (hd : 1 ≤ d)
    (hk : 2 * transfer_of_algebraic_independent_images ≤ k)
    (h₀ : F 0 ∈ (w_arith.null p K n k rel τ γ U 1 ⊔ w_arith.associated_submodule_2 p K n k rel) *
      weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ))
    (exists_square_parameter_configuration : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ w_arith.associated_submodule_2 p K n k
        rel ⊔
      Submodule.span K {F j}) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ))
    (exists_weighted_homogeneous_monic_relation : ∀ j, 1 ≤ j → j ≤ d → F j ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ w_arith.null p K n k rel τ γ U (d + 1) := by
  have h_le_515 : weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) ≤ weight_filtration_1 p _ K 1 (k : ℝ) :=
    mem_weight_filtration_mono_2 (by exact_mod_cast (by omega : transfer_of_algebraic_independent_images ≤ k))
  suffices ∀ j, 1 ≤ j → j ≤ d → F j ∈ w_arith.null p K n k rel τ γ U (j + 1) from this d hd le_rfl
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ h_loc_2026
    obtain ⟨h_loc_10892, h_le_4438⟩ := exists_weighted_homogeneous_monic_relation (j + 1) (by omega) h_loc_2026
    refine weight_filtration_estimate_1 h_loc_10892 h_le_4438 fun f => ?_
    set S := Submodule.span K {U (j + 1) f} ⊔ w_arith.associated_submodule_2 p K n k rel ⊔
      w_arith.null p K n k rel τ γ U (j + 1)
    have hF : Submodule.span K {F j} * weight_filtration_1 p _ K 1 (transfer_of_algebraic_independent_images : ℝ) ≤ S * weight_filtration_1 p _ K 1 (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · calc Submodule.span K {F 0} * weight_filtration_1 p _ K 1 (transfer_of_algebraic_independent_images : ℝ)
            ≤ (w_arith.null p K n k rel τ γ U 1 ⊔ w_arith.associated_submodule_2 p K n k rel) * weight_filtration_1 p _ K 1 (transfer_of_algebraic_independent_images : ℝ) *
                weight_filtration_1 p _ K 1 (transfer_of_algebraic_independent_images : ℝ) :=
              mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 h₀) le_rfl
          _ = (w_arith.null p K n k rel τ γ U 1 ⊔ w_arith.associated_submodule_2 p K n k rel) *
                (weight_filtration_1 p _ K 1 (transfer_of_algebraic_independent_images : ℝ) * weight_filtration_1 p _ K 1 (transfer_of_algebraic_independent_images : ℝ)) := mul_assoc _ _ _
          _ ≤ S * weight_filtration_1 p _ K 1 (k : ℝ) :=
              mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                ((weight_mul_le _ _).trans (mem_weight_filtration_mono_2 (by exact_mod_cast (by omega : transfer_of_algebraic_independent_images + transfer_of_algebraic_independent_images ≤ k))))
      · exact mul_le_mul'
          ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega)) |>.trans le_sup_right) h_le_515
    have hle : (Submodule.span K {U (j + 1) f} ⊔ w_arith.associated_submodule_2 p K n k rel ⊔ Submodule.span K {F
        j}) *
        weight_filtration_1 p _ K 1 (transfer_of_algebraic_independent_images : ℝ) ≤ S * weight_filtration_1 p _ K 1 (k : ℝ) := by
      rw [Submodule.sup_mul]
      exact sup_le (mul_le_mul' le_sup_left h_le_515) hF
    exact hle (exists_square_parameter_configuration j (by omega) f)

theorem initial_filtration_bound (p : ℕ) [Fact p.Prime] (d r m k transfer_of_algebraic_independent_images : ℕ) (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) (γ : ℕ →
    ℝ)
    (g : ℕ → ℕ) (F : ℕ → Pol_101 (padic_matrix_set_transform p) (presentation_multiindex d r m)) (hd : 1 ≤ d) (hk : 2 * transfer_of_algebraic_independent_images ≤ k)
    (h₀ : F 0 ∈ (w_arith.translated_modular_norm.bounded_polynomial_subspace_1 p (padic_matrix_set_transform p) d r m k τ γ g 1 ⊔ multiindex_presentation_submodule p (padic_matrix_set_transform p) d r m
        k) *
      weight_filtration_1 p (presentation_multiindex d r m) _ 1 (transfer_of_algebraic_independent_images : ℝ))
    (exists_square_parameter_configuration : ∀ j < d, F (j + 1) ∈
      (Submodule.span (padic_matrix_set_transform p) {(∏ i, disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i))) ^ g
          (j + 1)} ⊔
          multiindex_presentation_submodule p (padic_matrix_set_transform p) d r m k ⊔ Submodule.span (padic_matrix_set_transform p) {F j}) *
        weight_filtration_1 p (presentation_multiindex d r m) _ 1 (transfer_of_algebraic_independent_images : ℝ))
    (exists_weighted_homogeneous_monic_relation : ∀ j, 1 ≤ j → j ≤ d → F j ∈ weight_filtration_1 p (presentation_multiindex d r m) _ 1 (k : ℝ) ∧
      F j ∈ weight_filtration_1 p (presentation_multiindex d r m) _ (fun x => τ x.1) (γ j)) :
    F d ∈ w_arith.translated_modular_norm.bounded_polynomial_subspace_1 p (padic_matrix_set_transform p) d r m k τ γ g (d + 1) :=
  filtration_of_component_bounds F hd hk h₀ (fun j hj _ => exists_square_parameter_configuration j hj) exists_weighted_homogeneous_monic_relation

theorem prime_matrix_condition_of_aux : w_arith.translated_modular_norm.number_field_polynomial_condition_17 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨hr₂, hκ, -⟩ := remaining_size_bounds s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, h_loc_16015⟩ := hC p (padic_matrix_set_transform p) (r ^ 2) (by omega) (by omega)
  refine ⟨shifted_exponent d κ δ, base_exponent d κ, ?_⟩
  rw [← coordinate_power_expansion_1 (padic_matrix_set_transform p) d r κ δ h]
  exact initial_filtration_bound p d r m k (w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ / 2) τ (w_arith.translated_modular_norm.recursive_weight_bound d r s l m κ τ)
      (w_arith.translated_modular_norm.bilinear_mem_span_of_mem_span d s l m κ)
    (fun j => disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ j)) hd (by omega)
    (binary_form_filtration_bound s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ h_loc_16015 τ hτ)
    (fun j hj => binary_form_weight_bound s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    fun j hj₁ hj₂ =>
      have hF := nonnegative_weight_index_bound s l m κ d r hd hr p h δ hh hδ τ hτ j hj₁ hj₂
      ⟨mem_binary_padic_weight_filtration_of_le hF.1 (by exact_mod_cast hk), hF.2⟩

end ExplicitBounds_1.PolynomialDegree_4
