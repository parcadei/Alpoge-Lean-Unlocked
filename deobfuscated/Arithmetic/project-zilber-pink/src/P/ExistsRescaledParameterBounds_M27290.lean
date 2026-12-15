import P.AevalPreservesCongruence_M13995

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9.PolynomialCharts
open Matrix finite_scale_index Sym_100.B Sym_100.MatrixDifferential B.rational_matrix_point_condition MvPolynomial
variable {D : IsHypersurfacePresentation} {Γ Λ : Subgroup (matrix_transformation_group D.n)} {k j r : ℕ} {f : DifferentialGeneratingSystem D.L D.y₀ → ℂ} {θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {J J' : complex_coordinate_condition D.n ℝ}
  {B B' : DifferentialGeneratingSystem D.L D.y₀}
variable (Γ k) in
def automorphic_subspace : Submodule ℂ (DifferentialGeneratingSystem D.L D.y₀ → ℂ) where
  carrier := {f | IsForm_1 D.L D.y₀ Γ k f}
  add_mem' := is_form_add
  zero_mem' := eq_zero_of_ne_nonzero
  smul_mem' := fun c f h => by
    have := is_form_mul (f := fun _ => c) (k := 0) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖c‖ ^ 2, fun _ _ _ => by simp⟩ h
    rw [zero_add] at this
    exact this
theorem valuation_eval_le_one (l : Λ ≤ Γ) (h : IsForm_1 D.L D.y₀ Γ k f) : IsForm_1 D.L D.y₀ Λ k f := ⟨h.1, h.2, fun γ u => h.3 γ (l u), h.4⟩
theorem is_form_eval_homogeneous (h : ∀ i, IsForm_1 D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    IsForm_1 D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, P.coeff m • ∏ i ∈ m.support, θ i ^ m i from funext fun B => by simp [eval_eq]]
  refine (automorphic_subspace Γ (k * j)).sum_mem fun m u => (automorphic_subspace Γ _).smul_mem _ ?_
  rw [← show ∑ i ∈ m.support, m i = j from by_contra fun z => mem_support_iff.1 u (p.coeff_eq_zero z), Finset.mul_sum]
  exact is_form_prod _ fun i => is_form_pow (h i) _
def differential_function_condition (f : DifferentialGeneratingSystem D.L D.y₀ → ℂ) (J : complex_coordinate_condition D.n ℝ) : Prop := ∀ B, IntegralDifferentialBasis D.L D.y₀ J B → f B = 0
theorem auxiliary_quartic_bounds (lv : F.CanonicalHeights_1) (l : Λ ≤ Γ) (g : Γ ≤ D.norm_kronecker_eq_mul 1) (h : (Λ.subgroupOf (D.norm_kronecker_eq_mul 1)).FiniteIndex) : is_arithmetic_subgroup D.L D.y₀ Γ :=
  ⟨fun _ u => RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv (g u), _, Set.finite_range fun q : D.norm_kronecker_eq_mul 1 ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul 1) => q.out.1, fun γ u =>
    ⟨_, ⟨(⟨γ, RationalBoxApproximation.mem_unit_bound_of_transformation lv u⟩ : D.norm_kronecker_eq_mul 1), rfl⟩, l (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))⟩⟩
theorem fin (lv : F.CanonicalHeights_1) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : PolynomialMethods.B.finite_encoding_bound) (a : is_arithmetic_subgroup D.L D.y₀ Γ) {ι : Type} (g : ι → DifferentialGeneratingSystem D.L D.y₀ → ℂ)
    (h : ∀ i, ∃ k, IsForm_1 D.L D.y₀ Γ k (g i)) : ∃ s : Set ι, s.Finite ∧ ∀ J ∈ D.X, (∀ i ∈ s, differential_function_condition (g i) J) → ∀ i, differential_function_condition (g i) J := by
  obtain ⟨_, ⟨s, u, rfl⟩, m⟩ := (exists_bezout_on_zero_locus D Γ a).1.wf ((fun s : Set ι => {J ∈ D.X | ∀ i ∈ s, differential_function_condition (g i) J}) '' {s | s.Finite})
    ⟨_, ∅, Set.finite_empty, rfl⟩ (Set.forall_mem_image.2 fun s _ => (exists_valuation_comparison_family D Γ (fun γ u => RationalBoxApproximation.mem_unit_bound_of_transformation lv (a.1 γ u)) _).1
      ⟨g '' s, Set.forall_mem_image.2 fun i _ => h i, Set.ext fun J => and_congr_right fun _ =>
        ⟨fun z => Set.forall_mem_image.2 z, fun z i v => z _ ⟨i, v, rfl⟩⟩⟩)
  exact ⟨s, u, fun J x y i => (m ⟨insert i s, u.insert i, rfl⟩ (fun _ z => ⟨z.1, fun i v => z.2 i (.inr v)⟩) ⟨x, y⟩).2 i (.inl rfl)⟩
variable (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition)
include fr
theorem exists_rescaled_parameter_bounds (u : IntegralDifferentialBasis D.L D.y₀ J B) (v : IntegralDifferentialBasis D.L D.y₀ J B') (k : ℕ) : ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ f, IsForm_1 D.L D.y₀ Γ k f → f B' = s * f B := by
  obtain ⟨B₀, T, d, _, -, -, -, h⟩ := fr D
  obtain ⟨w, wei_121, tez_100, -⟩ := ((h J u.1).2.2.2.2.2 B u).2
  obtain ⟨w', twm_100, analytic_tensor_entry, -⟩ := ((h J u.1).2.2.2.2.2 B' v).2
  refine ⟨w.det ^ k / w'.det ^ k, div_ne_zero (pow_ne_zero k wei_121) (pow_ne_zero k twm_100), fun Γ f a => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k twm_100), mul_comm (w.det ^ k)]
  exact ((congrArg (f · * _) analytic_tensor_entry).trans (a.wt _ _ (h J u.1).1 w' twm_100)).trans ((congrArg (f · * _) tez_100).trans (a.wt _ _ (h J u.1).1 w wei_121)).symm
variable (h : ∀ i, IsForm_1 D.L D.y₀ Γ k (θ i))
include h
theorem fderiv_scalar_mul_at_one (u : IntegralDifferentialBasis D.L D.y₀ J B) {x} : x ∈ con_100 D.L D.y₀ θ {J} ↔ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B :=
  ⟨by
    rintro ⟨_, rfl, B', v, s, s0, rfl⟩
    obtain ⟨t, t0, e⟩ := exists_rescaled_parameter_bounds fr u v k
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by rw [e Γ _ (h i), mul_assoc]⟩, fun e => ⟨J, rfl, B, u, e⟩⟩
theorem exists_common_indicator_set (σ : ℂ ≃+* ℂ) (u : IntegralDifferentialBasis D.L D.y₀ J B) (v : IntegralDifferentialBasis D.L D.y₀ J' B') {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, σ (θ i B) = s * θ i B') :
    (σ ∘ ·) '' con_100 D.L D.y₀ θ {J} = con_100 D.L D.y₀ θ {J'} := Set.ext fun x => by
  simp only [Set.mem_image, fderiv_scalar_mul_at_one fr h u, fderiv_scalar_mul_at_one fr h v]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, t0, rfl⟩, rfl⟩
    exact ⟨σ t * s, mul_ne_zero (by simpa using t0) s0, funext fun i => by simp [e, mul_assoc]⟩
  · rintro ⟨t, t0, rfl⟩
    exact ⟨_, ⟨σ.symm (t * s⁻¹), by simp [t0, s0], rfl⟩, funext fun i => by simp [e, mul_assoc, s0]⟩
end PolynomialMethods.ArithmeticPolynomials_9.PolynomialCharts
