module
public import P.NumberFieldScalarExtension_M03944
public import P.IndependentDescentMono_M39298

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NumberField
namespace com_125.Field
open Ari_102

theorem Ext.exists_extension_with_degree (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : DenseRationalPlaceSystem) (deg : SubspaceDegree A)
    (exists_bihomogeneous_coordinates : deg.UniformBoxBounds 2000) (exact : prime_component_map_sup A) (frob : dense_rational_place_system_condition A) (input : galois_compatibility) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, chart_linear_comp_eq_transition, hwe, hwx, hd, aev_102, h_loc_10644⟩ := input L A ω
  refine ⟨
    { D := Fin (Module.finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      exists_bihomogeneous_coordinates := exists_bihomogeneous_coordinates
      exact := exact
      frob := frob
      W := chart_linear_comp_eq_transition.W
      dense := fun κ _ S ε hε => hd S ε hε
      e := chart_linear_comp_eq_transition.e
      e_inj := chart_linear_comp_eq_transition.e_inj
      rank_map_eq_card_mul := chart_linear_comp_eq_transition.rank_map_eq_card_mul
      e_map := chart_linear_comp_eq_transition.e_map
      matrix_subspace_compatibility := chart_linear_comp_eq_transition.matrix_subspace_compatibility
      exists_preimage_of_test_bounds := chart_linear_comp_eq_transition.exists_preimage_of_test_bounds
      eqv_mul_vec := chart_linear_comp_eq_transition.eqv_mul_vec
      ext := chart_linear_comp_eq_transition.ext
      ext_of_sum_coordinates := chart_linear_comp_eq_transition.ext_of_sum_coordinates
      step_eq_ext := chart_linear_comp_eq_transition.step_eq_ext
      generated_sublattice_restrict_scalars := fun S hS => hwe S hS
      generated_sublattice_ext := fun U hU => hwx U hU
      exists_independent_descent := fun σ κ _ S => by
        letI := Classical.decEq κ
        exact (chart_linear_comp_eq_transition.automorphism_subspace_transport σ S).choose
      integer_ring_compatibility := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        exact (chart_linear_comp_eq_transition.automorphism_subspace_transport σ S).choose_spec
      scalar := by
        intro ℓ κ _ _ S a ha
        exact aev_102 ℓ S a ha
      specialize_action := by
        intro P hP ι g κ _ _ S
        exact (h_loc_10644 P hP ι).1 g S
      scalar_extension_subspace_comparison := by
        intro P hP ι κ κ' _ _ _ _ S S'
        exact (h_loc_10644 P hP ι).2.1 S S'
      relation_bound_map_int_matrix := by
        intro P hP ι κ κ' _ _ _ _ t S
        exact (h_loc_10644 P hP ι).2.2.1 t S
      prime_set_condition := by
        intro P hP ι U
        exact (h_loc_10644 P hP ι).2.2.2 U }, rfl, HEq.rfl⟩

end com_125.Field
