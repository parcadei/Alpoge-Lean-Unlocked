import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.ExistsBoundedCounterexampleCondition_M60024

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem coordinate_data_zero {β : Type} [Fintype β] {V : β → augmented_index_sum} {w : β → ℝ} {I : Finset prime_measure_index}
    (h : DisjointConjugateSupports V w I) : CharZeroCoordinateData V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, weighted_family_self])⟩

theorem finite_compatibility : core_finiteness := by
  intro logarithmic_bound_data finite_family_eq measure_independence_eq A d n ι _ _ K dep τ h_loc_15005 h_loc_8965
  obtain ⟨finite_measure_spec, finite_measure_condition_holds_1, -, -, -, -, -, finite_measure_condition_holds, finite_set_condition_holds, -⟩ := logarithmic_bound_data.var
  have exists_bihomogeneous_coordinates := finite_family_eq K dep τ h_loc_15005.num h_loc_8965
  have exists_finite_level_representatives := measure_independence_eq K h_loc_15005.num (FiniteRelationWitnesses K dep)
  obtain ⟨h_arg_7383, I₁, -, h_le_924⟩ := finite_measure_condition_holds (∅ : Finset prime_measure_index) (hom_100 K dep ∘ Sum.inl)
  obtain ⟨h_arg_10352, I₂, hdisj, h_le_7201⟩ := finite_measure_condition_holds I₁ (hom_100 K dep ∘ Sum.inr)
  have h_loc_3692 := finite_set_condition_holds h_arg_7383 (hom_100 K dep ∘ Sum.inl) 0 0 h_arg_10352 (fun _ _ => 0) (hom_100 K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ h_le_7201 hdisj (by intro b x y h; rfl) h_le_924.1 (coordinate_data_zero h_le_924)
    (fun _ => le_rfl) (by simp [thi_100])
  have h_loc_16461 : CharZeroCoordinateData (Sum.elim h_arg_7383 h_arg_10352) (hom_100 K dep) 0 := by
    convert h_loc_3692 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have h_loc_23306 : CharZeroCoordinateData (Sum.elim h_arg_7383 h_arg_10352 ∘ Sum.inl) (hom_100 K dep ∘ Sum.inl) 0 :=
    finite_measure_spec _ _ _ h_loc_16461 ⟨Sum.inl, Sum.inl_injective⟩
  have h_loc_996 : CharZeroCoordinateData (Sum.elim h_arg_7383 h_arg_10352 ∘ exists_valuation_adapted_coordinates K dep τ) (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) 0 :=
    finite_measure_spec _ _ _ h_loc_16461 ⟨exists_valuation_adapted_coordinates K dep τ, exists_bihomogeneous_coordinates.zero_one_two_injective⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h_loc_15005.exists_uniform_conjugation_bound (Sum.elim h_arg_7383 h_arg_10352 ∘ Sum.inl) (hom_100 K dep ∘ Sum.inl) (coordinate_local_weight K dep τ)
    (fun x => ⟨(exists_bihomogeneous_coordinates.size (.inl x)).1, finite_measure_condition_holds_1 _ _ _ h_loc_23306 x⟩) exists_bihomogeneous_coordinates.card.2.1 exists_bihomogeneous_coordinates.sum.1
  obtain ⟨yp, h_loc_4630, hyp, -⟩ := h_loc_15005.exists_uniform_conjugation_bound (Sum.elim h_arg_7383 h_arg_10352) (hom_100 K dep) (relation_witness_weight K dep τ)
    (fun x => ⟨(exists_bihomogeneous_coordinates.size x).1, finite_measure_condition_holds_1 _ _ _ h_loc_16461 x⟩) exists_bihomogeneous_coordinates.card.1 exists_bihomogeneous_coordinates.sum.2.1
  choose Θ hΘ using fun ω => h_loc_15005.exists_uniform_conjugation_bound (Sum.elim h_arg_7383 h_arg_10352 ∘ exists_valuation_adapted_coordinates K dep τ) (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ)
    (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) (fun x => ⟨(exists_bihomogeneous_coordinates.size _).1, finite_measure_condition_holds_1 _ _ _ h_loc_996 x⟩) exists_bihomogeneous_coordinates.card.2.2 (exists_bihomogeneous_coordinates.sum.2.2 ω)
  have ha0 : ∀ x : FiniteRelationWitnesses K dep × Fin n, x.1 ∉ Set.range Sum.inl → exists_polynomial_circuit_coefficients K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim h_arg_7383 h_arg_10352
    y₀ := y₀
    yp := yp
    Θ := Θ
    disjoint_span_image_1 := hdisj
    left_depends_on_primes := fun x => h_le_924.1 x
    depends_on_right := fun x => h_le_7201.1 x
    finite_index_condition_3 := h_loc_16461
    adapted_coordinate_data := h_loc_996
    left_representation := hy₀
    representation_data := exists_finite_level_representatives.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    local_section_value_2 := ⟨h_loc_4630, hyp⟩
    lie_representation_data := fun ω => (hΘ ω).2.1
    lie_representation := fun ω => exists_finite_level_representatives.ext (exists_valuation_adapted_coordinates K dep τ) _ _ _ _ _ _ _ exists_bihomogeneous_coordinates.zero_one_two_injective (exists_bihomogeneous_coordinates.adapted_coordinate_eq ω).1
      (exists_bihomogeneous_coordinates.adapted_coordinate_eq ω).2 (hΘ ω).2.1 }⟩

end w_arith.E.RationalUltrascale
