import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum modular_observable_condition)

private theorem lifted_field_basis_scale_iff {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (witt_vector_ring p)) (c : σ → witt_vector_ring p) (hc : ∀ α, IsUnit (c α)) :
    IntegralDifferentialBasis (Matrix.of fun α l => c α * w α l) ↔ IntegralDifferentialBasis w := by
  let v : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold IntegralDifferentialBasis
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold IntegralDifferentialBasis
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) (P : A.IntegralFieldRealization) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem projective_direction_scale_iff (w : σ → 𝒜 → A.Pol_101) (u : σ → A.Pol_101)
    (hu : ∀ α, IsUnit (P.2 (u α))) : projective_direction_relation P (scale_family u w) ↔ projective_direction_relation P w := by
  have h := lifted_field_basis_scale_iff (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [projective_direction_relation, scale_family, map_mul] using h

omit [DecidableEq σ] in
private theorem weighted_realization_scale_iff (hP : P ∈ S.W) (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (u : σ → A.Pol_101)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.weighted_realization_estimate P Z (scale_family u w) a y e p ↔ S.weighted_realization_estimate P Z w a y e p := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : projective_direction_relation P w → ∀ E : prime_power_residue_family_condition A n P 𝒜, modular_observable_condition ((P.1 : ℕ) ^ n) Z E p →
      S.field_range_le_of_ratios_generate (scale_family u w) a P E = S.field_range_le_of_ratios_generate w a P E := by
    intro hw E hE
    have h := (S.cont P hP).exists_nonsingular_derivative_matrix.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, scale_family, map_mul] using h
  rw [SubobjectIntervalQuotient.weighted_realization_estimate, SubobjectIntervalQuotient.weighted_realization_estimate, projective_direction_scale_iff P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← exists_ad_nilpotent_eigenvector_of_row_pairings hw E hE]
    exact h E hE
  · rw [exists_ad_nilpotent_eigenvector_of_row_pairings hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_zero_row_add (w : σ → 𝒜 → A.Pol_101) (c : A.Pol_101) (α γ β : σ) (l : 𝒜) :
    (P.2 (weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [weighted_incidence_operator, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem weighted_incidence_preserves_condition [Finite σ] (w : σ → 𝒜 → A.Pol_101) (c : A.Pol_101) {α γ : σ} (hαγ : α ≠ γ)
    (hw : projective_direction_relation P w) : projective_direction_relation P (weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [projective_direction_relation, IntegralDifferentialBasis, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_zero_row_add,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem realization_estimate_swap (hPK : number_field_prime_condition_7) (hP : P ∈ S.W) (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.weighted_realization_estimate P Z w a y e p) :
    S.weighted_realization_estimate P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem row_norm_comparison (hPK : number_field_prime_condition_7) (hP : P ∈ S.W) (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.Pol_101) {α γ : σ} (hαγ : α ≠ γ)
    (h_loc_9611 : ∀ l, norm_kronecker_eq_mul (fun j => a (α, j)) l ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) l)
    (h : S.weighted_realization_estimate P Z w a y e p) :
    S.weighted_realization_estimate P Z (weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨weighted_incidence_preserves_condition P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).finite_polynomial_system_estimate _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr h_loc_9611]
  exact h E hE

theorem comparison_principle_holds_1 : comparison_principle := by
  intro hPK h_mem_550 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => weighted_realization_scale_iff S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ h_ne_170 hM h_loc_8730 h
  have h_loc_15339 : IsUnit ((N : witt_vector_ring P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact h_loc_8730
  have hN : IsUnit (P.2 (-(N : A.Pol_101))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left h_loc_15339).neg
  have wed_100 : IsUnit (P.2 (v : A.Pol_101)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right h_loc_15339
  have h_loc_9611 : ∀ l, norm_kronecker_eq_mul (fun j => relation_of_nonmembership (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      norm_kronecker_eq_mul (fun j => relation_of_nonmembership (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (h_mem_550 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 h_ne_170) h2
    · exact zero_le
    · exact le_rfl
  have h2 := realization_estimate_swap S P hPK hP Z _ _ y e p α γ h
  have h3 := (weighted_realization_scale_iff S P hP Z _ (Function.update 1 α (-(N : A.Pol_101)))
    (relation_of_nonmembership (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := row_norm_comparison S P hPK hP Z _ _ y e p 1 hαγ h_loc_9611 h3
  have h5 := (weighted_realization_scale_iff S P hP Z _ (Function.update 1 γ (v : A.Pol_101))
    (relation_of_nonmembership (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using wed_100
      · simp [hβ]).2 h4
  convert h5 using 2
  have h_mem_1248 : ((M : ℤ) : A.Pol_101) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [weighted_incidence_operator, scale_family, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h_arg_3275 : β = γ
    · subst h_arg_3275
      simp [hαγ, hβα, Equiv.swap_apply_right, h_mem_1248]
      ring
    · simp [hβα, h_arg_3275, Ne.symm hβα, Ne.symm h_arg_3275, Equiv.swap_apply_of_ne_of_ne hβα h_arg_3275]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
