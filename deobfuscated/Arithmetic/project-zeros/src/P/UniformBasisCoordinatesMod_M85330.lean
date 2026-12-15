module
public import P.ExistsResidueSpecialization_M80458
public import P.ZmodPairMapApply_M29121
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_basis_coordinates_mod (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
    (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (h : siegel_uniformization_1 fun ω => (Ê ω, H ω)) :
    siegel_uniformization_1 (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) E.top (E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H ω)) ∧
      ∀ ω, E.w.conjugate_integer_family 1 (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) E.top
          (E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H ω)) ω =
        E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 H ω := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hm : E.P ^ r * E.slice_count r = E.top := by
    simp only [BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.top, ← pow_add, Nat.add_sub_cancel' hr]
  have hrep : ∀ ω j, (E.w.is_transcendence_basis_sum_elim 1).repr (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (H ω)) j =
      (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ℤ) := by
    intro ω j
    rw [map_add, Finsupp.add_apply, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, repr_lift_apply, repr_lift_apply]
    push_cast
    simp [nsmul_eq_mul]
  have hlo_102 : ∀ ω, basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) E.top (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (H ω)) =
      FiniteResidueRings.coordinate_extension_equiv (E.P ^ r) (E.slice_count r) E.top hm (Ê ω, H ω) := by
    intro ω
    funext j
    rw [FiniteResidueRings.zmod_pair_map_apply]
    simp only [basis_coordinates_mod, hrep ω j, Int.cast_natCast]
  refine ⟨?_, fun ω => ?_⟩
  · have hU := FiniteMeasureModels.siegel_uniformization_comp_equiv h (FiniteResidueRings.coordinate_extension_equiv (E.P ^ r) (E.slice_count r) E.top hm)
    convert hU using 1
    funext ω
    exact hlo_102 ω
  · show exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) E.top (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (Ê ω) +
        ((E.P ^ r : ℕ) : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (H ω))) =
      exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (H ω)
    apply (E.w.is_transcendence_basis_sum_elim 1).repr.injective
    ext j
    rw [repr_lift_apply]
    simp only [basis_coordinates_mod]
    rw [hrep ω j, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := ZMod.val_lt (Ê ω j)
    have h2 := ZMod.val_lt (H ω j)
    rw [← hm]
    calc (Ê ω j).val + E.P ^ r * (H ω j).val < E.P ^ r + E.P ^ r * (H ω j).val := Nat.add_lt_add_right h1 _
      _ = E.P ^ r * ((H ω j).val + 1) := by ring
      _ ≤ E.P ^ r * E.slice_count r := Nat.mul_le_mul_left _ h2

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4

end
