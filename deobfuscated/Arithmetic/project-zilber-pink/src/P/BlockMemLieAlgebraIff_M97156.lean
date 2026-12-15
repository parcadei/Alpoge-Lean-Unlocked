import P.PadicComplexValuation_M31693
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticFamily
open MvPolynomial Matrix PolynomialMethods.NumberFieldPolynomials_5 Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

section
variable {κ : Type} {P Q : MvPolynomial κ ℂ}
theorem complex_polynomial_condition_one : complex_polynomial_condition_2 ζ 1 (1 : MvPolynomial κ ℂ) := ⟨1, ⟨by simp, fun m => by rw [coeff_one]; split_ifs <;> simp⟩, by simp⟩
theorem polynomial_condition_mul_var (h : complex_polynomial_condition_2 ζ R P) (i : κ) : complex_polynomial_condition_2 ζ (R + 1) (P * X i) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  refine ⟨P * X (.inr i), ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega), fun m => ?_⟩, by simp⟩
  rw [coeff_mul_X']
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 R.le_succ)
  · rw [abs_zero]; positivity
theorem complex_polynomial_sub (h : complex_polynomial_condition_2 ζ R P) (k : complex_polynomial_condition_2 ζ R' Q) : complex_polynomial_condition_2 ζ (R + R') (P - Q) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  obtain ⟨Q, ⟨d', c'⟩, rfl⟩ := k
  refine ⟨P - Q, ⟨(totalDegree_sub _ _).trans (by omega), fun m => ?_⟩, by simp⟩
  rw [coeff_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (c m) (c' m))
theorem complex_polynomial_condition_mono (h : complex_polynomial_condition_2 ζ R P) (l : R ≤ R') : complex_polynomial_condition_2 ζ R' P :=
  let ⟨P, ⟨d, c⟩, e⟩ := h; ⟨P, ⟨d.trans l, fun m => (c m).trans (Nat.cast_le.2 l)⟩, e⟩
theorem smul_mixed_monomial_inl (i : κ) : complex_polynomial_condition_2 ζ 2 (X i : MvPolynomial κ ℂ) := one_mul (X i : MvPolynomial κ ℂ) ▸ polynomial_condition_mul_var complex_polynomial_condition_one i
end
theorem bounded_matrix_comparison_mono (l : ρ ≤ ρ') : BoundedMatrixComparison ρ a ⊆ BoundedMatrixComparison ρ' a := fun _ h j => ⟨(h j).1, (h j).2.trans_le l⟩
theorem reduction_lifts_iff_dvd_sub : GeneratedFunctionAlgebra a ⊆ BoundedMatrixComparison 1000 a := fun _ h j => ⟨(h j).1, (h j).2.trans_lt (by norm_num)⟩
theorem thi_100 (i : Fin a) (x : V a) : AnalyticAt ℂ (fun y : V a => y i) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt x
theorem wei_100 {f : V a → V r} {x : V a} : AnalyticAt ℂ f x ↔ ∀ i, AnalyticAt ℂ (f · i) x := analyticAt_pi_iff (f := fun i x => f x i)
theorem integral_projection_criterion {φ : V a → V r} (p : MinimalPole ζ R ρ φ) (i : Fin r) : characters_agree_on_domain ζ R (BoundedMatrixComparison ρ a) (φ · i) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := p
  obtain ⟨l, e⟩ := e i
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := g l
  exact ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, fun x hx => by simpa only [e x hx] using eva_104 x hx⟩
theorem exists_finite_generated_algebra_cover {S : Set (V r)} {Q : ∀ a, (V a → V r) → Prop} {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ R) (d : ι → ℕ)
    (φ : ∀ i, V (d i) → V r) (h1 : ∀ i, OppositeUnipotentFactorization ζ R 1000 (φ i)) (h2 : ∀ p ∈ S, ∃ i, Q _ (φ i) ∧ ∃ x ∈ GeneratedFunctionAlgebra (d i), φ i x = p) : AuxiliaryPolynomialBounds ζ R S Q := by
  let e := (Fintype.equivFin {i // Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans c, fun n => d (e n).1, fun n => φ (e n).1, fun n => ⟨h1 _, (e n).2⟩, fun p hp => ?_⟩
  obtain ⟨i, q, x⟩ := h2 p hp
  obtain ⟨n, hn⟩ := e.surjective ⟨i, q⟩
  obtain rfl : i = (e n).1 := by rw [hn]
  exact ⟨n, x⟩

structure H (ζ : V s) (F : ℕ → ℕ) (R : ℕ) : Prop where
  (cmp : general_type_finite_sup_condition) (unit : nonvanishing_analytic_monomial_comparison) (exists_eval_growth_lipschitz : analytic_lipschitz_on_inner_domain) (ref : maps_to_and_image_diameter_bound) (ord : even_theta_compatibility) (L : GradedGeneratorBounds ζ F) (B : ContainsSpecialLinear_1 R)
namespace H
variable (h : H ζ F R) {φ : V a → V r} {ψ : V a' → V a} {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop} {x : ℕ}
include h
theorem le (p : x ≤ F^[j] R) (l : j ≤ k := by omega) : x ≤ F^[k] R :=
  p.trans (Function.monotone_iterate_of_id_le (fun y => (polynomial_sum_range_bound le_rfl).trans (h.L.transfer_invariant_valuation_predicate.le y)) l R)
theorem exi_138 (j : ℕ) : ContainsSpecialLinear_1 (F^[j] R) := h.le (j := 0) h.B
theorem optional_place_transition {i : ℕ} (p : x ≤ A i (F^[j] R)) (l : j + 1 ≤ k := by omega) (e : i ≤ 9 := by decide) : x ≤ F^[k] R :=
  h.le (((up p e).trans (h.L.transfer_invariant_valuation_predicate.le _)).trans_eq (Function.iterate_succ_apply' F j R).symm) l
theorem on {P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop} (p : power_series_evaluation_condition k P) (j : ℕ) : P ζ (F^[j] R) (F^[k + j] R) :=
  (Function.iterate_add_apply F k j R).symm ▸ p s ζ F _ h.L (h.exi_138 j)
theorem ana_103 (p : MinimalPole ζ (F^[j] R) ρ φ) : AnalyticOnNhd ℂ φ (BoundedMatrixComparison ρ a) := (h.on h.cmp j a r ρ φ p).1
theorem period_embedding_of_projective_criterion (p : MinimalPole ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : MinimalPole ζ (F^[k] R) ρ φ := (h.on h.cmp j a r ρ φ p).2.1 _ _ (h.le le_rfl l) le_rfl
theorem is_algebraic_of_mem_adjoin_1 (p : OppositeUnipotentFactorization ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : OppositeUnipotentFactorization ζ (F^[k] R) ρ φ := ⟨h.period_embedding_of_projective_criterion p.1 l, p.2⟩
theorem block_mem_lie_algebra_iff (p : OppositeUnipotentFactorization ζ (F^[j] R) ρ φ) (q : OppositeUnipotentFactorization ζ (F^[j] R) ρ' ψ) (m : MapsTo ψ (BoundedMatrixComparison ρ' a') (BoundedMatrixComparison ρ a)) : OppositeUnipotentFactorization ζ (F^[4 + j] R) ρ' (φ ∘ ψ) :=
  ⟨(h.on h.cmp j a r ρ φ p.1).2.2.1 _ _ _ q.1 m, fun x hx => by
    rw [fderiv_comp x (h.ana_103 p.1 _ (m hx)).differentiableAt (h.ana_103 q.1 x hx).differentiableAt]
    exact (p.2 _ (m hx)).comp (q.2 x hx)⟩
theorem definable_coordinate_bounds {r' : ℕ} (p : MinimalPole ζ (F^[j] R) ρ φ) (l : r' ≤ F^[j] R) (f : V a → V r') (P : Fin r' → MvPolynomial (Option (Fin r)) ℂ)
    (n : AnalyticOnNhd ℂ f (BoundedMatrixComparison ρ a)) (z : ∀ i, complex_polynomial_condition_2 ζ 9 (P i))
    (e : ∀ x ∈ BoundedMatrixComparison ρ a, ∀ i, (exi_113 (P i) (φ x)).eval (f x i) = 0 ∧ (exi_113 (P i) (φ x)).derivative.eval (f x i) ≠ 0) : MinimalPole ζ (F^[4 + j] R) ρ f :=
  (h.on h.cmp j a r ρ φ p).2.2.2.2 r' l f P n fun i => ⟨complex_polynomial_condition_mono (z i) (le_trans (by decide) (h.exi_138 j)), fun x hx => e x hx i⟩
theorem smooth_mollifier_commutator_deriv_bound (p : AuxiliaryPolynomialBounds ζ (F^[j] R) S Q) (hs : S' ⊆ S) (hq : ∀ a ψ, Q a ψ → Q' a ψ) (l : j ≤ k := by omega) : AuxiliaryPolynomialBounds ζ (F^[k] R) S' Q' :=
  let ⟨n, hn, d, φ, h1, h2⟩ := p
  ⟨n, h.le hn l, d, φ, fun i => ⟨h.is_algebraic_of_mem_adjoin_1 (h1 i).1 l, hq _ _ (h1 i).2⟩, fun p hp => h2 p (hs hp)⟩
theorem is_homogeneous_bind_bihomogeneous {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ F^[j] R) (d : ι → ℕ) (χ : ∀ i, V (d i) → V r)
    (h1 : ∀ i, OppositeUnipotentFactorization ζ (F^[j] R) ρ (χ i)) (W : ∀ i a, (V a → V (d i)) → Prop)
    (hc : ∀ i, AuxiliaryPolynomialBounds ζ (F^[j] R) (GeneratedFunctionAlgebra (d i)) fun a ψ => MapsTo ψ (BoundedMatrixComparison 1000 a) (BoundedMatrixComparison ρ (d i)) ∧ W i a ψ)
    (hp : ∀ p ∈ S, ∃ i, ∃ z ∈ GeneratedFunctionAlgebra (d i), χ i z = p ∧ ∀ a ψ, MapsTo ψ (BoundedMatrixComparison 1000 a) (BoundedMatrixComparison ρ (d i)) → W i a ψ → ∀ x ∈ GeneratedFunctionAlgebra a, ψ x = z →
      Q a (χ i ∘ ψ)) : AuxiliaryPolynomialBounds ζ (F^[4 + j] R) S Q := by
  choose n hn b ψ h2 h3 using hc
  refine exists_finite_generated_algebra_cover (ι := Σ i, Fin (n i)) (h.optional_place_transition (le_trans ?_ (exists_bounded_conjugate_cocharacter (j := 0) (h.exi_138 j) c le_rfl))) (fun q => b q.1 q.2) (fun q => χ q.1 ∘ ψ q.1 q.2)
    (fun q => h.block_mem_lie_algebra_iff (h1 _) (h2 _ _).1 (h2 _ _).2.1) fun p hs => ?_
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (Fintype.card_fin _).trans_le (hn i)
  · obtain ⟨i, z, hz, rfl, e⟩ := hp p hs
    obtain ⟨m, x, hx, rfl⟩ := h3 i z hz
    exact ⟨⟨i, m⟩, e _ _ (h2 _ _).2.1 (h2 _ _).2.2 x hx rfl, x, hx, rfl⟩
theorem localized_indicator_weight_sub_eq (j : ℕ) : (1 : ℝ) ≤ F^[j] R := Nat.one_le_cast.2 (le_trans (by decide) (h.exi_138 j))
theorem exists_rescaled_parameter_bounds (j : ℕ) : 1 + 1 / (F^[j] R : ℝ) ≤ 2 := by linarith [(div_le_one (one_pos.trans_le (h.localized_indicator_weight_sub_eq j))).2 (h.localized_indicator_weight_sub_eq j)]
theorem factorial_bound_absorption (l : a ≤ F^[j] R) : AuxiliaryPolynomialBounds ζ (F^[4 + (3 + j)] R) (GeneratedFunctionAlgebra a) fun a' ψ => MapsTo ψ (BoundedMatrixComparison 1000 a') (BoundedMatrixComparison (1 + 1 / F^[j] R) a) ∧
    ∀ x ∈ BoundedMatrixComparison 1000 a', ∀ y ∈ BoundedMatrixComparison 1000 a', ∀ q : V a → ℂ, AnalyticOnNhd ℂ q (BoundedMatrixComparison (1 + 1 / F^[j] R) a) →
      (∀ z ∈ BoundedMatrixComparison (1 + 1 / F^[j] R) a, ‖q z‖ ≤ F^[j] R) → ‖q (ψ x) - q (ψ y)‖ < 1 / 2 := by
  obtain ⟨n, hn, d, χ, h1, h2⟩ := h.on h.ref j a l
  refine h.is_homogeneous_bind_bihomogeneous (ρ := 1000) ((Fintype.card_fin n).trans_le (h.le hn)) d χ (fun i => h.is_algebraic_of_mem_adjoin_1 (h1 i).1) (fun i a ψ => MapsTo ψ (BoundedMatrixComparison 1000 a) (BoundedMatrixComparison 2 (d i)) ∧
    ∀ x ∈ BoundedMatrixComparison 1000 a, ∀ y ∈ BoundedMatrixComparison 1000 a, ‖ψ x - ψ y‖ ≤ 1 / F^[2 + j] R) (fun i => h.smooth_mollifier_commutator_deriv_bound (h.on h.ref (2 + j) _ (h.le (h1 i).1.1.1)) subset_rfl
      fun _ _ m => ⟨m.1.mono_right (bounded_matrix_comparison_mono ((h.exists_rescaled_parameter_bounds _).trans (by norm_num))), m.1.mono_right (bounded_matrix_comparison_mono (h.exists_rescaled_parameter_bounds _)), m.2⟩) fun p hp => ?_
  obtain ⟨i, z, hz, e⟩ := h2 p hp
  refine ⟨i, z, hz, e, fun b ψ m w _ _ _ => ⟨(h1 i).2.1.comp m, fun x hx y hy q n c => ?_⟩⟩
  have t : BoundedMatrixComparison 3 (d i) ⊆ BoundedMatrixComparison 1000 (d i) := bounded_matrix_comparison_mono (by norm_num)
  have e1 := h.exists_eval_growth_lipschitz _ (q ∘ χ i) _ ((n.comp (h.ana_103 (h1 i).1.1) (h1 i).2.1).mono t) (fun u hu => c _ ((h1 i).2.1 (t hu))) _ (w.1 hx) _ (w.1 hy)
  have e2 : 3 * (d i * F^[j] R) ≤ F^[2 + j] R := h.optional_place_transition (exists_bounded_conjugate_cocharacter (h.exi_138 (1 + j)) (algebraic_relation_of_cofinite_specializations (h.exi_138 _) (by decide))
    (exists_bounded_conjugate_cocharacter (j := 0) (h.exi_138 _) (h1 i).1.1.1 (h.le le_rfl)))
  have spe_100 : 3 * ((d i : ℝ) * F^[j] R) ≤ F^[2 + j] R := by exact_mod_cast e2
  have finite_prime_condition_of_max_valuation_diff := h.localized_indicator_weight_sub_eq (2 + j)
  refine (e1.trans (mul_le_mul_of_nonneg_left (w.2 x hx y hy) (by positivity))).trans_lt ?_
  rw [mul_one_div, div_lt_iff₀ (by linarith)]
  linarith
end H

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticFamily
