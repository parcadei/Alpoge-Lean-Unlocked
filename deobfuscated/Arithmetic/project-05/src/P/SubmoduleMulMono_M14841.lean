import P.MappedPolynomialMemWittRelationSpan_M63488

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n}

theorem weight_filtration_mono_1 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    weight_filtration_1 p (fun _ : ι => n) K ω a ≤ weight_filtration_1 p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact mem_iff_support_weight_le.2 fun x hx => (mem_iff_support_weight_le.1 hQ x hx).trans h

theorem weight_filtration_le_add_left {ω : ι → ℝ} {a b : ℝ} :
    weight_filtration_1 p (fun _ : ι => n) K ω a * weight_filtration_1 p (fun _ : ι => n) K ω b ≤ weight_filtration_1 p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_weight_filtration_add_2 hQ hR

theorem submodule_mul_mono_1 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem associated_submodule_span_bound {j : ℕ} {x : Pol_101 K fun _ : ι => n} (h1 : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U j) *
      weight_filtration_1 p (fun _ : ι => n) K 1 k) :
    x ∈ w_arith.null p K n k rr τ γ U (j + 1) := by
  rw [w_arith.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem filtered_derivative_induction {d transfer_of_algebraic_independent_images : ℕ} (F : ℕ → Pol_101 K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * transfer_of_algebraic_independent_images ≤ k)
    (h0 : F 0 ∈ (w_arith.null p K n k rr τ γ U 1 ⊔ associated_submodule_2 p K n k rr) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔
      Submodule.span K {F j}) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ))
    (exists_weighted_homogeneous_monic_relation : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ w_arith.null p K n k rr τ γ U (d + 1) := by
  have h_le_515 : (transfer_of_algebraic_independent_images : ℝ) ≤ k := by exact_mod_cast (by omega : transfer_of_algebraic_independent_images ≤ k)
  have h2 : (transfer_of_algebraic_independent_images : ℝ) + transfer_of_algebraic_independent_images ≤ k := by exact_mod_cast (by omega : transfer_of_algebraic_independent_images + transfer_of_algebraic_independent_images ≤ k)
  have hD : weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) ≤ weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) := weight_filtration_mono_1 h_le_515
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ w_arith.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h_loc_2026
      obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := exists_weighted_homogeneous_monic_relation (j + 1) (by omega) h_loc_2026
      refine associated_submodule_span_bound exists_normalized_moment_derivative has_deriv_at_linear_mul_difference fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : associated_submodule_2 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : w_arith.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1)) *
            weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (w_arith.null p K n k rr τ γ U 1 ⊔ associated_submodule_2 p K n k rr) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ)
              ≤ (w_arith.null p K n k rr τ γ U 1 ⊔ associated_submodule_2 p K n k rr) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) *
                  weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) := submodule_mul_mono_1 hs0 le_rfl
            _ = (w_arith.null p K n k rr τ γ U 1 ⊔ associated_submodule_2 p K n k rr) * (weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) *
                  weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := submodule_mul_mono_1 (sup_le hC hB) (weight_filtration_le_add_left.trans (weight_filtration_mono_1 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact submodule_mul_mono_1 hs1 hD
      have szp_100 : (Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ Submodule.span K {F j}) *
          weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1)) *
            weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (submodule_mul_mono_1 hA hD) (submodule_mul_mono_1 hB hD)) hF
      exact szp_100 (hs j (by omega) f)
  exact key d hd le_rfl
end

theorem prime_submodule_condition_2 : bounded_polynomial_subspace_membership := by
  intro p _ d r m k transfer_of_algebraic_independent_images τ γ g F hd hk h0 hs exists_weighted_homogeneous_monic_relation
  exact filtered_derivative_induction (rr := polynomial_presentation_data p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, disjoint_average_norm_dist_bounds p (presentation_degree d r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (X (height_data_reindex r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) exists_weighted_homogeneous_monic_relation

end w_arith.A
