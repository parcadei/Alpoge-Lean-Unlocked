import P.ExistsFiniteFiberOffExceptionalSet_M70600
set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.ValuedFieldExtension
open MvPolynomial finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.PadicLieComparison AckermannBounds_1 NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem finite_fiber_of_ring_hom_restriction (exists_bounded_analytic_order : K.power_series_valuation_extension_principle) {B : Type} [CommRing B] {f : σ → B} {υ : τ → B} (b : ContainsSpecialLinear_1 R) (r : Fintype.card σ ≤ R) (z : C.compatible_residue_maps R υ)
    (e : ∀ l, C.HasComplexityBound R υ (f l)) (x : B →+* ℂ) (group_action_of_lie_data : {y : B →+* ℂ | y ∘ f = x ∘ f}.Finite) : ArithmeticProjectorData ℂ (A 2 R) (x ∘ f) (x ∘ υ) := by
  choose P p1 p2 using e
  have k : ∀ x : B →+* ℂ, BoundedCentralizerWitness P (x ∘ f) (x ∘ υ) := fun x => funext fun l =>
    ((congrArg x (p2 l)).trans (comp_aeval_apply υ x.toIntAlgHom (P l)) : x (f l) = aeval (x ∘ υ) (P l))
  have u : ∀ {a a' b}, BoundedCentralizerWitness P a b → BoundedCentralizerWitness P a' b → a = a' := fun h h' => Eq.trans h (Eq.symm h')
  have c : {b : τ → ℂ | (∃ x : B →+* ℂ, b = x ∘ υ) ∧ BoundedCentralizerWitness P (x ∘ f) b}.Countable := ((group_action_of_lie_data.image fun y : B →+* ℂ => y ∘ υ).subset
    fun b h => h.1.elim fun y e => ⟨y, u (e ▸ k y) h.2, e.symm⟩).countable
  exact ((exists_bounded_analytic_order (σ → ℂ) (τ → ℂ) R b (coordinate_dimension_le r) (coordinate_dimension_le z.1) _ (special_linear_family_bound b z.2.2 p1) () (x ∘ f) (x ∘ υ) ⟨⟨x, rfl⟩, k x⟩).2 c).1

theorem homogeneous_system_of_integral_extension (exists_bounded_analytic_order : K.power_series_valuation_extension_principle) : etale_solution_specialization_lift := fun _ _ _ _ _ g R _ b r _ _ _ z e x => 
  arithmetic_projector_mono_1 (R := A 2 R) (R' := A 4 R) (finite_fiber_of_ring_hom_restriction exists_bounded_analytic_order b ((Fintype.card_fin _).trans_le r) z e x (exi_113 g _)) (AckermannBounds_1.valuation_bound_mono_3 (k := 2) (l := 4) (by omega) R)
end PolynomialMethods.ArithmeticPolynomial_4.ValuedFieldExtension
