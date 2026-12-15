import P.PadicComplexValuation_M31693
import P.ValuationPowDegreeLeOfTotalDegreeLe_M75216

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.DifferentialCalculus
open MvPolynomial Complex Metric Filter Topology Function Set
variable {a R : ℕ} {f : V a → ℂ} {x : ℂ} {B ρ : ℝ} {y : V a} {j : Fin a}

theorem valuation_of_transcendence_basis (m : y ∈ BoundedMatrixComparison ρ a) (j : Fin a) (h : x ≠ 0 ∧ ‖x‖ < ρ) : update y j x ∈ BoundedMatrixComparison ρ a :=
  (forall_update_iff y fun _ t => t ≠ 0 ∧ ‖t‖ < ρ).2 ⟨h, fun i _ => m i⟩
theorem exists_homogeneous_block_restriction (d : DifferentiableOn ℂ f (BoundedMatrixComparison ρ a)) (m : y ∈ BoundedMatrixComparison ρ a) (j : Fin a) {s : Set ℂ} (h : s ⊆ ball 0 ρ) :
    DifferentiableOn ℂ (fun t => f (update y j t)) (s \ {0}) :=
  d.comp (fun t _ => (hasFDerivAt_update y t).differentiableAt.differentiableWithinAt) fun _ i => valuation_of_transcendence_basis m j ⟨i.2, mem_ball_zero_iff.1 (h i.1)⟩
theorem exists_eval_growth_lipschitz : analytic_lipschitz_on_inner_domain := fun a f B d h x m y m' => by
  have s : ∀ S : Finset (Fin a), S.piecewise x y ∈ BoundedMatrixComparison 3 a := fun S i => by
    by_cases c : i ∈ S <;> simp [c, (m i).1, (m' i).1] <;> linarith [(m i).2, (m' i).2]
  suffices ∀ S : Finset (Fin a), ‖f (S.piecewise x y) - f y‖ ≤ S.card * B * ‖x - y‖ by simpa using this Finset.univ
  refine Finset.induction (by simp) fun j S n ih => ?_
  have := lipschitz_on_punctured_ball (exists_homogeneous_block_restriction d.differentiableOn (s S) j subset_rfl) (fun t i => h _ (valuation_of_transcendence_basis (s S) j ⟨i.2, mem_ball_zero_iff.1 i.1⟩)) (m j) (m' j)
  rw [← Finset.piecewise_insert, update_eq_self_iff.2 (S.piecewise_eq_of_notMem _ _ n).symm] at this
  rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_comm, add_mul, add_mul, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (this.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j)
    ((norm_nonneg _).trans (h _ (s S))))) ih)

instance : PreconnectedSpace (BoundedMatrixComparison 900 a) := Subtype.preconnectedSpace (by
  convert isPreconnected_univ_pi fun _ : Fin a => (convex_halfSpace_re_lt (Real.log 900)).isPreconnected.image exp continuous_exp.continuousOn
  refine Set.ext fun y => .trans (forall_congr' fun j => ⟨fun m => ⟨log (y j), ?_, exp_log m.1⟩, fun ⟨z, m, e⟩ =>
    e ▸ ⟨exp_ne_zero z, norm_exp z ▸ (Real.lt_log_iff_exp_lt (by norm_num)).1 m⟩⟩) mem_univ_pi.symm
  exact (log_re _).trans_lt (Real.log_lt_log (norm_pos_iff.2 m.1) m.2))
theorem det_rename_update_eq_update_row {M : Type} [CommMonoid M] (φ : Fin a → ℂ → M) (y : V a) (j : Fin a) (t : ℂ) :
    ∏ i, φ i (update y j t i) = φ j t * ∏ i ∈ {j}ᶜ, φ i (y i) := by
  rw [Fintype.prod_eq_mul_prod_compl j, update_self]
  exact congrArg _ (Finset.prod_congr rfl fun i c => by rw [update_of_ne (by simpa using c)])
theorem norm_le_of_disc_boundary (d : DifferentiableOn ℂ f (BoundedMatrixComparison 900 a)) (m : y ∈ BoundedMatrixComparison 900 a) {k : ℤ} (b : has_normalized_inverse_data fun t => f (update y j t) * t ^ k) (c : ℂ)
    (h : ∀ t ∈ D, ‖t‖ = 850 → ‖c * (f (update y j t) * t ^ k)‖ ≤ B) (i : x ∈ D) : ‖c * (f (update y j x) * x ^ k)‖ ≤ B :=
  has_normalized_inverse_data.homogeneous_relation_matrix (g := fun t => c * (f (update y j t) * t ^ k)) (b.reindex_bounded_family c fun _ _ => rfl) (.const_mul ((exists_homogeneous_block_restriction d m j exists_subst_hom_preserving_constant).mul (derivation_eq_on_transcendence_basis k)) c) h i
theorem tensor_coordinate_equiv {g : ℂ → ℂ} (m : y ∈ BoundedMatrixComparison 900 a) (h : ∀ t ∈ D, ‖(∏ i ∈ {j}ᶜ, y i ^ R) * g t‖ ≤ B) : has_normalized_inverse_data g :=
  has_normalized_inverse_data.reindex_bounded_family (g := fun t => (∏ i ∈ {j}ᶜ, y i ^ R) * g t) ⟨B, h⟩ (∏ i ∈ {j}ᶜ, y i ^ R)⁻¹ fun _ _ =>
    (inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (m i).1) _).symm
theorem addition_formula_derivatives (h : ∀ y ∈ BoundedMatrixComparison 900 a, ‖f y‖ * ∏ j, ‖y j‖ ^ R ≤ B) (m : y ∈ BoundedMatrixComparison 900 a) (j : Fin a) (i : x ∈ D) :
    ‖(∏ i ∈ {j}ᶜ, y i ^ R) * (f (update y j x) * x ^ R)‖ ≤ B := by
  have := h _ (valuation_of_transcendence_basis m j (dyadic_quadratic_valuation_bound i))
  rw [det_rename_update_eq_update_row fun _ t => ‖t‖ ^ R] at this
  simp only [norm_mul, norm_prod, norm_pow]
  exact ((mul_comm _ _).trans (mul_assoc _ _ _)).trans_le this
end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.DifferentialCalculus
