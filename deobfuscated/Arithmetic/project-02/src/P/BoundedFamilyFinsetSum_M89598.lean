import P.WeightedEvaluationSumDelta_M83610
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialRelations_1
open w_arith.EffectiveForm_1 MvPolynomial
open scoped Classical

def finset_of_finite {α : Type} (h : Finite α) : Finset α := @Finset.univ _ (@Fintype.ofFinite _ h)

variable (local_basis_condition : V.EffectiveForm_1.bombieri_lang_height_conjecture_1) (D : PredicateClosureAxioms) {Γ : AnalyticLocalSection}
include local_basis_condition D

theorem bounded_family_finset_sum {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : SublatticeShiftAndTailConditions fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : parameterized_family_condition Γ K φ) : scalar_family_condition Γ fun π x => ∑ k ∈ s π, φ π x k :=
  (scalar_family_aeval local_basis_condition D (fun π => ∑ k ∈ s π, X k) (bounded_homogeneous_vanishing (g := fun π => 1 + (s π).card) ((SublatticeShiftAndTailConditions.const 1).add hs)
    fun π => fourier_expansion_linear_combination local_basis_condition _ _ fun k _ => variable_degree_and_coeff_sum_le local_basis_condition k) h).congr fun _ _ => by simp

theorem scalar_family_finset_prod {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : SublatticeShiftAndTailConditions fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : parameterized_family_condition Γ K φ) : scalar_family_condition Γ fun π x => ∏ k ∈ s π, φ π x k :=
  (scalar_family_aeval local_basis_condition D (fun π => ∏ k ∈ s π, X k) (bounded_homogeneous_vanishing (g := fun π => (s π).card * 1) (hs.mul (.const 1))
    fun π => exists_height_bound_of_log_norm_le local_basis_condition _ _ fun k _ => variable_degree_and_coeff_sum_le local_basis_condition k) h).congr fun _ _ => by simp

theorem scalar_family_finset_sum {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : SublatticeShiftAndTailConditions fun π => (s π).card)
    (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      scalar_family_condition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : scalar_family_condition Γ fun π x => ∑ j ∈ s π, φ π x j :=
  (bounded_family_finset_sum local_basis_condition D (K := fun π => s π) (fun _ => Finset.univ) (hs.hei_100 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (parameterized_family_condition.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.sum_coe_sort (s π) (φ π x)).symm

theorem scalar_family_finset_product {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : SublatticeShiftAndTailConditions fun π => (s π).card)
    (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      scalar_family_condition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : scalar_family_condition Γ fun π x => ∏ j ∈ s π, φ π x j :=
  (scalar_family_finset_prod local_basis_condition D (K := fun π => s π) (fun _ => Finset.univ) (hs.hei_100 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (parameterized_family_condition.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.prod_coe_sort (s π) (φ π x)).symm

theorem scalar_family_det {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} (hn : SublatticeShiftAndTailConditions n)
    (h : parameterized_family_condition Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) : scalar_family_condition Γ fun π x => (M π x).det :=
  (scalar_family_aeval local_basis_condition D (fun π => (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ)).det)
    (bounded_homogeneous_vanishing (g := fun π => n π * (1 + n π)) (hn.mul ((SublatticeShiftAndTailConditions.const 1).add hn)) fun π => by
      simpa using bounded_det_1 local_basis_condition (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ))
        fun i j => by simpa using variable_degree_and_coeff_sum_le local_basis_condition (i, j)) h).congr fun π x => by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp

theorem scalar_family_finite_sum {K : Γ.P → Type} (hK : subgroup_growth_condition K) {φ : ∀ π, Γ.X π → K π → ℂ} (h : parameterized_family_condition Γ K φ) :
    scalar_family_condition Γ fun π x => ∑ k ∈ finset_of_finite (hK.1 π), φ π x k :=
  bounded_family_finset_sum local_basis_condition D _ (hK.2.hei_100 fun π => by
    letI := hK.1 π
    letI : Fintype (K π) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact le_of_eq Finset.card_univ) h

theorem linear_independence_matrix_condition_2 {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} (hI : subgroup_growth_condition I) (blo_104 : subgroup_growth_condition J)
    (ha : parameterized_family_condition Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) :
    matrix_abs_value Γ fun π x => LinearIndependent ℂ (a π x) := by
  refine (D.polynomial_bound_eq_1 (W := I)
    (R := fun π x g => (∀ j, ∑ i ∈ finset_of_finite (hI.1 π), g i * a π x i j = 0) → ∀ i, g i = 0)
    fun Γ' ρ c hc => D.imp (D.hom_bound (blo_104.comp ρ.inertia_action_of_finite_order) fun Γ'' ρ' j =>
      scalar_family_eq D (scalar_family_finite_sum local_basis_condition D (hI.comp (ρ'.trans ρ).inertia_action_of_finite_order) (parameterized_family_condition.intro fun h_arg_8693 h_arg_1510 i =>
        scalar_family_mul local_basis_condition D (hc.pullback_of_parameter_condition (h_arg_1510.trans ρ') i) (ha.pullback_of_parameter_condition ((h_arg_1510.trans ρ').trans ρ) fun π => (i π, j (h_arg_1510.par π)))))
        (scalar_family_zero local_basis_condition D))
      (D.hom_bound (hI.comp ρ.inertia_action_of_finite_order) fun Γ'' ρ' i => scalar_family_eq D (hc.pullback_of_parameter_condition ρ' i) (scalar_family_zero local_basis_condition D))).congr fun π x => ?_
  letI := hI.1 π
  letI : Fintype (I π) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun g => imp_congr ?_ Iff.rfl
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rfl

end w_arith.EffectiveForm_1.PolynomialRelations_1
