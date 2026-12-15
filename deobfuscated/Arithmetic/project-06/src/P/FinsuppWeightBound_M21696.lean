import P.DerivedDegreeBound_M63155
import P.OneLeLogarithmicFieldHeight_M39189

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm Ari_102.Pri_101.PolynomialElimination_2

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}

theorem IntegralCoefficientBounds.mono {Λ Λ' : ℝ} (hG : IntegralCoefficientBounds a N Λ G) (hΛ : Λ ≤ Λ') : IntegralCoefficientBounds a N Λ' G :=
  ⟨hG.nonneg.trans hΛ, hG.form, fun i m => (hG.size i m).trans hΛ, hG.lead⟩

theorem wt_nonneg (a : ℕ) (l : Fin 5) : 0 ≤ wt a l := by
  fin_cases l <;> simp [wt]

theorem finsupp_weight_bound (ha : 1 ≤ a) (l : Fin 5) : wt a l ≤ a := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases l <;> simp [wt, h]

theorem ArithmeticCoordinateBounds.mono {Λ Λ' h : ℝ} {m₀ : 𝓞 F} {z : Fin 5 → 𝓞 F} (hz : ArithmeticCoordinateBounds a N Λ G h m₀ z)
    (hΛ : Λ ≤ Λ') : ArithmeticCoordinateBounds a N Λ' G h m₀ z where
  rel i := ⟨(hz.rel i).1, fun m => ((hz.rel i).2.1 m).trans hΛ, (hz.rel i).2.2⟩
  negligible_height_of_weight_bound := hz.negligible_height_of_weight_bound.trans hΛ
  size l := (hz.size l).trans (mul_le_mul_of_nonneg_left (by linarith) (wt_nonneg a l))
  norm := le_trans (by linarith) hz.norm
  ne := hz.ne
  off := hz.off

omit [NumberField F] in
theorem eval_adjoint_map {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_ring p) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) (q : Fin 2)
    (h : MvPolynomial.eval z (lie_representation_of_adjoint_generation G m₀ q) = 0) :
    MvPolynomial.eval (fun l => σ (z l)) (lie_representation_of_adjoint_generation (G.map (MvPolynomial.map σ)) (σ m₀) q) = 0 := by
  have e := MvPolynomial.eval₂_comp_left σ (RingHom.id _) z (lie_representation_of_adjoint_generation G m₀ q)
  rw [map_binary_specialization, MvPolynomial.eval_map]
  simpa [h, Function.comp_def] using e.symm

theorem witt_weight_filtration_estimate {p : ℕ} [Fact p.Prime] {n k : ℕ} {ρ : Fin 2 → MvPolynomial (Fin 5) (witt_vector_ring p)} {u : ℕ → Fin 5}
    {g : ℕ → ℕ} {τ : Fin 5 → ℝ} {γ : ℕ → ℝ} {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin 5 => n}
    (h₁ : P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) (h₂ : P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (γ 0))
    (h₃ : P ∈ (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.X (u 0)) ^ g 0} ⊔
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k fun i => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (exists_universal_support_polynomial p (fun _ : Fin 5 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)) * weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) :
    P ∈ weighted_poly_filtration p n k ρ u g τ γ 1 := by
  simp only [weighted_poly_filtration, w_arith.null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf]
  exact ⟨⟨h₁, h₂⟩, fun _ => h₃⟩

theorem log_residue_norm_le (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [log_residue_norm, div_le_iff₀ hd, mul_comm]
  exact norm_height_le_finrank_mul x

end w_arith.AllDegreesForm_1
