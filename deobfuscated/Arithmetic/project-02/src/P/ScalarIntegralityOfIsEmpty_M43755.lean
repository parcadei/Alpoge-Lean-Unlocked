module
public import P.DerivationScalarIntegralityOfLeadingBo_M21582

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion w_arith.V.number_field_polynomial_relation_1

private theorem scalar_integrality_of_is_empty (S : System) (hσ : IsEmpty S.σ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (e : ℕ) {C : ℝ}
    (hC : 0 ≤ C) : derivation_scalar_integrality S d ε e C := by
  intro F _ _ _ x v _
  refine Or.inr ?_
  have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
    ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
  rw [logHeight_eq_zero_of_subsingleton]
  simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _))
    (add_nonneg (log_abs_number_field_discr_nonneg_1 F) hC)

open NumberFieldHypersurfaces in
theorem number_field_polynomial_criterion_17 : derivation_scalar_integrality_of_leading_bounds := by
  intro S d ε e C hε he hC hN
  by_cases hσ : IsEmpty S.σ
  · exact scalar_integrality_of_is_empty S hσ d hε e hC
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.valid_leading_assignment lead := fun s => hlead _ ⟨s, rfl⟩
  have hB := hN lead hL
  intro F _ _ hd x v hx
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, projective_condition_variable_1 _ he s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_arg_3144
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have has_deriv_at_radial_eval : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (monomial_value c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (weighted_derivative_scaling (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h_loc_1195 : S.CubicSplittingHeightData (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [eval_weighted_homogeneous_smul (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => monomial_value c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, has_deriv_at_radial_eval]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => monomial_value_ne_zero hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have h_loc_5629 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * monomial_value c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [has_deriv_at_radial_eval]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => h_loc_5629 l, ← Finset.mul_sum, h4, mul_zero]
  have h_loc_23042 : S.leading_coordinate_condition_1 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_arg_3144]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ h_loc_1195 h_loc_23042 with hE | hle
  ·
    obtain ⟨H, h_ne_zero_173, hHs, h_loc_9833⟩ := hE
    refine Or.inl ⟨H, h_ne_zero_173, hHs, ?_⟩
    obtain ⟨trace_projected_ad_mul_ad, h_loc_3057⟩ := hHs.1
    have hs := eval_weighted_homogeneous_smul (β := S.β ∘ Sum.inl) h_loc_3057 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = monomial_value c trace_projected_ad_mul_ad * aeval (x ∘ Sum.inl) H := hs
    rw [h_loc_9833] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (monomial_value_ne_zero hc _)
  · right
    have hP : S.min_115 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.min_115 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.min_115]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, fib_104 S.β (fun l => c (S.β l) * x l) b = fib_104 S.β x b := fun b => by
      simp only [fib_104]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
