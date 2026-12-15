import P.SplitSystemBounds_M61294
import P.EffectiveFormBoundMono_M06258

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace specialization_preserves_constraints

variable {s r : ℕ} {φ : Type} (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r)

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : Bounded_1 a p) : Bounded_1 b p :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b p 0).1 h hp

private theorem degree_coeff_bound_variable {σ : Type} (v : σ) : Bounded_1 1 (X v : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 v

private theorem bounded_of_variable_or_constant {σ : Type} : Bounded_1 1 (1 : MvPolynomial σ ℤ) := by
  have h := (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem bounded_zero_1 {σ : Type} : Bounded_1 1 (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.1

private theorem bounded_coordinate_relations (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded_1 1 (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := 𝓛.γ)) j l k) := by
  unfold SplitIndexSystem.valuation_comparison_of_linear_forms
  split_ifs
  · exact degree_coeff_bound_variable _
  · exact bounded_of_variable_or_constant
  · exact bounded_zero_1

private theorem polynomial_component_bound (j : ℕ) :
    Bounded_1 ((s + r) * (1 + (s + r))) (split_index_polynomial_1 (γ := 𝓛.γ) P j) := by
  have h := (bombieri_lang_height_conjecture_holds_1 (𝓛.γ ⊕ polynomial_index_family s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => bounded_coordinate_relations P 𝓛 j _ _)
  simpa [split_index_polynomial_1, Fintype.card_fin] using h

private theorem etale_jacobian_bound {g : ℕ} (h_arg_14030 : 𝓛.Pol_100 g) :
    Bounded_1 (r * (2 * g + r)) (etale_jacobian_matrix (φ := φ) 𝓛) := by
  have hρ : ∀ i, Bounded_1 g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (bombieri_lang_height_conjecture_holds_1 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1 (h_arg_14030.2.2 i) _
  have hd : ∀ i (k : Fin r), Bounded_1 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (bombieri_lang_height_conjecture_holds_1 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have dif_105 := (bombieri_lang_height_conjecture_holds_1 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r) (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at dif_105
  exact (bombieri_lang_height_conjecture_holds_1 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (𝓛.γ ⊕ polynomial_index_family s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 dif_105 _

private theorem split_index_polynomial_bound [Fintype φ] {D W T θ e t g : ℕ} (h_loc_4613 : split_system_bounds D W T θ e t g P 𝓛)
    (i : polynomial_variable_type_1 s r φ) : Bounded_1 ((g + 2) ^ 4) (split_index_polynomial P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := h_loc_4613.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact effective_form_bound_mono h1 (degree_coeff_bound_variable _)
  · exact effective_form_bound_mono h1 (degree_coeff_bound_variable _)
  · exact effective_form_bound_mono h1 (degree_coeff_bound_variable _)
  · refine effective_form_bound_mono ?_ (polynomial_component_bound P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show Bounded_1 _ (matrix_entry_poly j f (k, k))
    simp only [matrix_entry_poly, le_refl, ↓reduceIte]
    exact effective_form_bound_mono h1 (degree_coeff_bound_variable _)
  · refine effective_form_bound_mono ?_ (etale_jacobian_bound 𝓛 h_loc_4613.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R)

private theorem eval_relation_eq_product (g : ℕ) :
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) = ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g := by
  simp [exists_denominator_of_polynomial_relation, map_prod, map_pow]

private theorem split_index_degree_estimate (g : ℕ) (k : polynomial_variable_type_1 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g k a) =
      eval_nested_mv_polynomial c x a * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ (place_degree_bound g - k i) := by
  simp [exists_affine_germ_fraction, map_mul, map_prod, map_pow]

private theorem exists_bounded_nested_representation (hFE : multivariate_polynomial_condition_21) {g : ℕ}
    (h_loc_19293 : ∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a))
    (E : R) (hE : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : Bounded_1 ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ polynomial_index_family s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      eval_nested_mv_polynomial c x a = E * eval_nested_mv_polynomial c x A := by
  have hle_121 : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [← eval_relation_eq_product, mul_comm]; exact hE
  have h := hFE R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g) 0 E
    (eval_nested_mv_polynomial c x a) (fun _ => Nat.zero_le _) hle_121
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨exists_affine_germ_fraction P 𝓛 g 0 a, (h_loc_19293 0 a ha).1, ?_⟩
  rw [split_index_degree_estimate]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem exists_nested_eval_lift [DecidableEq φ] (hFE : multivariate_polynomial_condition_21) {g : ℕ}
    (h_loc_19293 : ∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a))
    (E : R) (hE : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1) (i : polynomial_variable_type_1 s r φ) :
    ∃ a', eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ polynomial_index_family s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * eval_nested_mv_polynomial c x A := by
  have hle_121 : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [← eval_relation_eq_product, mul_comm]; exact hE
  have hk : ∀ i', parametrization_of_codim_one i 1 i' ≤ place_degree_bound g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold parametrization_of_codim_one place_degree_bound
    split_ifs <;> omega
  have h := hFE R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g)
    (parametrization_of_codim_one i 1) E 1 hk hle_121
  have height_bound_prod : ∏ i', eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i') ^ parametrization_of_codim_one i 1 i' = eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [parametrization_of_codim_one]
    · intro b _ hb; simp [parametrization_of_codim_one, hb]
    · simp
  rw [height_bound_prod] at h
  refine ⟨E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g (parametrization_of_codim_one i 1) 1), ?_,
    exists_affine_germ_fraction P 𝓛 g (parametrization_of_codim_one i 1) 1, (h_loc_19293 _ 1 (effective_form_bound_mono (Nat.one_le_pow _ _ (by omega)) bounded_of_variable_or_constant)).1, rfl⟩
  rw [split_index_degree_estimate, map_one]
  linear_combination h

end specialization_preserves_constraints

open specialization_preserves_constraints in
theorem specialization_preserves_constraints_proof : specialization_preserves_constraints := by
  intro hFE h_le_5518 blo_104 s r D W T θ e t g φ _ _ P 𝓛 h_loc_4613 h_loc_19293 R _ c x E hE q q' z
  have key : ∀ i, q' (eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) := fun i =>
    ⟨exists_bounded_nested_representation P 𝓛 c x hFE h_loc_19293 E hE _ (split_index_polynomial_bound P 𝓛 h_loc_4613 i),
      exists_nested_eval_lift P 𝓛 c x hFE h_loc_19293 E hE i⟩
  have bounded_field_representation_one : q' 1 := by
    have h1 : Bounded_1 ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      effective_form_bound_mono (Nat.one_le_pow _ _ (by omega)) bounded_of_variable_or_constant
    obtain ⟨A, hA, hA'⟩ := exists_bounded_nested_representation P 𝓛 c x hFE h_loc_19293 E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (eval_nested_mv_polynomial c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact bounded_field_representation_one
    · exact key (.inr (.inr (.inl ())))
  · rw [← (h_le_5518 s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) _)
    rw [blo_104 s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end w_arith.FixedDegree_1
