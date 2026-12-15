import P.ExistsBoundedAnnihilatorOfAeval_M98519

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K
open Finset AckermannBounds_1 Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] [WeightedAutomorphyFactor K γ] [WeightedAutomorphyFactor K δ] [WeightedAutomorphyFactor K E]

namespace PadicComplexValuation
open Complex
variable {α : Type} [WeightedAutomorphyFactor ℝ α] {f : α → ℂ} {g g' : α → ℝ} [h : PadicComplexValuation ℝ s f i]
instance chain_of_injective_reindexing : PadicComplexValuation ℝ s (fun a => (f a).re) i := ⟨h.c, co h.h (0 : Fin 2)⟩
instance res_100 : PadicComplexValuation ℝ s (fun a => (f a).im) i := ⟨h.c, co h.h (1 : Fin 2)⟩
omit h in
theorem real_linear_combination_period_formula [h : PadicComplexValuation ℝ s g i] [h' : PadicComplexValuation ℝ s g' j] : PadicComplexValuation ℝ s (fun a => (⟨g a, g' a⟩ : ℂ)) (max i j) :=
  ⟨h.up.c, of_fn_eq_sub_leading_term (Fin.forall_fin_two.2 ⟨h.up.h, h'.up.h⟩)⟩
omit h in
instance padic_complex_valuation_of_real [h : PadicComplexValuation ℝ s g i] : PadicComplexValuation ℝ s (fun a => (g a : ℂ)) i := have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.c⟩; (real_linear_combination_period_formula (g' := fun _ => 0)).up
instance exists_basis_with_residue_control : PadicComplexValuation ℝ s (fun a => star (f a)) (i + 1) := (real_linear_combination_period_formula (g := fun a => (f a).re) (g' := fun a => -(f a).im)).up
instance exists_alg_equiv_of_fixed_values : PadicComplexValuation ℝ s (fun a => starRingEnd ℂ (f a)) (i + 1) := exists_basis_with_residue_control
instance exists_bounded_radical_certificate : PadicComplexValuation ℝ s (fun a => normSq (f a)) (i + 2) :=
  (add (h := mul (h := chain_of_injective_reindexing) (h' := chain_of_injective_reindexing)) (h' := mul (h := res_100) (h' := res_100))).up.symplectic_similitude_restriction fun _ => normSq_apply _
instance (priority := 1100) isi_100 : PadicComplexValuation ℝ s (fun a => ‖f a‖ ^ 2) (i + 2) := exists_bounded_radical_certificate.symplectic_similitude_restriction fun _ => (normSq_eq_norm_sq _).symm
omit h
instance real_part_valuation : PadicComplexValuation ℝ s Complex.re 0 := chain_of_injective_reindexing (h := id')
instance imaginary_part_valuation : PadicComplexValuation ℝ s Complex.im 0 := res_100 (h := id')
instance complexity_real_embedding : PadicComplexValuation ℝ s ofReal 0 := padic_complex_valuation_of_real (h := id')
instance inst_conjugation_valuation : PadicComplexValuation ℝ s (star : ℂ → ℂ) 1 := exists_basis_with_residue_control (h := id')
variable [Fintype σ] [Fintype τ]
instance complexity_conjugate {f : α → σ → ℂ} [h : MapComplexityBound ℝ s f i] : PadicComplexValuation ℝ s (fun a => star (f a)) (i + 1) :=
  ⟨h.p.up.c, fun y => (exists_basis_with_residue_control (h := cont_diff_at_complex_linear_apply (h := h.p))).h y.2⟩
instance matrix_reduction_of_auxiliary_bounds {f : α → Matrix σ τ ℂ} [h : PadicComplexValuation ℝ s f i] : PadicComplexValuation ℝ s (fun a => (f a)ᴴ) (i + 1) :=
  exists_invertible_matrix_of_embeddings h.up.c fun x y => exists_basis_with_residue_control (h := h.exists_uniform_residue_bound y x)
instance : RelativelyClosedPullbackField ℝ ℂ ℝ := ⟨fun h h' => (mul (h := padic_complex_valuation_of_real (h := h)) (h' := h')).up.symplectic_similitude_restriction fun _ => real_smul⟩
theorem siegel_lattice_integrality {β : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] [WeightedAutomorphyFactor ℝ β] [CompatibleRealComplexCoordinates α] [CompatibleRealComplexCoordinates β] {f : α → β} (h : PadicComplexValuation ℂ s f i) [ScaleDominates s (smooth_transition_chain_rule ℝ α) j] : PadicComplexValuation ℝ s f (max i j + 1) :=
  mem_succ_of_bounded_iteration (o097893 s _ _) (P.siegel_lattice_integrality (s.definable_vector_combination _) h.up.c (o097893 s _ _) h.up.h)
end PadicComplexValuation

end PolynomialMethods.K
