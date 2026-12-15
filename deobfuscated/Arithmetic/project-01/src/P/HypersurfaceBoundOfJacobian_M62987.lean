import P.FieldRangeLeOfRatiosGenerate_M86899
import P.FinrankAdjoinLeCardOfGaloisLabels_M52101

set_option autoImplicit false
namespace UniformPoints_1.AlgebraicSpecialization
open MvPolynomial Set

theorem hypersurface_bound_of_jacobian {k L ι : Type} [Field k] [IsAlgClosed k] [Field L] [Fintype ι] (ψ : k →+* L) (y : ι → k) (n : ℕ) (t : L) (H : SmoothHypersurfaces_1.EffectiveForm_1.NaturalScalarFamilyCondition n (ψ ∘ y) t) : t ∈ ψ.range := by
  obtain ⟨a, a0, v, h⟩ := H
  choose P _ e using v
  obtain rfl : (fun i => ψ (aeval y (P i))) = a := funext fun i => (aeval_option_map_of_fixed ψ y (P i)).trans (e i)
  exact coordinate_derivative_of_simple_root ψ (a := fun i => aeval y (P i)) (fun z => a0 (funext fun i => (congrArg ψ (congrFun z i)).trans (map_zero ψ))) h

theorem exists_finite_coefficients_of_mem_adjoin (grw : UniformPoints_1.eventual_polynomial_data_of_algebraicity) : UniformPoints_1.eventual_chain_matrix_conditions_after_map := by
  intro k K _ _ _ _ _ φ ι _ y ψ
  clear_value ψ
  have al := hypersurface_bound_of_jacobian ψ y
  refine ⟨al, fun σ _ => ⟨fun n P ⟨a, h, e⟩ => ?_, fun e he Q => ?_⟩⟩
  · choose b hb using fun w => RingHom.mem_range.1 (al n _ (h w))
    obtain rfl : (fun w => ψ (b w)) = a := funext hb
    exact ⟨_, finrank_adjoin_le_card_of_galois_labels b, e.trans (exists_map_of_cone_preserving ψ b).symm⟩
  · have m : MapsTo ψ (range y ∪ range e) (range (ψ ∘ y) ∪ range (ψ ∘ e)) := fun x hx =>
      Or.imp (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) hx
    filter_upwards [Filter.eventually_ge_atTop Q.totalDegree, (Filter.eventually_all_finset Q.support.powerset).2 fun T _ =>
      ((grw ℂ ι (ψ ∘ y) (ψ (∑ α ∈ T, Q.coeff α))).2 (ψ ∘ e)).2 (trdeg_of_independent_coordinate_polynomials ψ m (he.isAlgebraic _))] with n d h
    obtain ⟨a, a1, a2⟩ := rep Q d
    refine ⟨fun w => ψ (a w), fun w => ?_, (congrArg (map ψ) a2).trans (exists_map_of_cone_preserving ψ a)⟩
    obtain ⟨T, t, u⟩ := a1 w
    exact (congrArg (fun x => SmoothHypersurfaces_1.EffectiveForm_1.NaturalScalarFamilyCondition n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ x)) u).mpr (h T t)
end UniformPoints_1.AlgebraicSpecialization
