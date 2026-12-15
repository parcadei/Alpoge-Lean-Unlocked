import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512
import P.ExistsBoundedCounterexampleCondition_M60024

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum CharZeroCoordinateData DisjointConjugateSupports)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem coordinate_data_zero {β : Type} [Fintype β] {V : β → augmented_index_sum} {w : β → ℝ} {I : Finset prime_measure_index}
    (h : DisjointConjugateSupports V w I) : CharZeroCoordinateData V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, weighted_family_self])⟩

private theorem disjoint_support_dependence_bound {α β : Type} [Fintype α] [Fintype β] {U : α → augmented_index_sum} {V : β → augmented_index_sum} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset prime_measure_index} (hU : CharZeroCoordinateData U u 0) (matrix_relation_complexity_bound : ∀ a, DependsOn (U a) (I : Set prime_measure_index)) (hV : DisjointConjugateSupports V v I')
    (disjoint_span_image_1 : Disjoint I I') : CharZeroCoordinateData (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, finite_set_condition_holds, -⟩ := w_arith.E.residue_measure_theorem
  simpa using finite_set_condition_holds U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV disjoint_span_image_1 (fun _ _ _ _ => rfl) matrix_relation_complexity_bound hU
    (fun _ => le_rfl) (by simp [Ari_102.PrimeLocalAnalysis.thi_100])

theorem finite_compatibility : core_finiteness := by
  intro finite_family_eq finite_index_spec_1 natural_number_bound_2 weighted_product_bound_2 A n ι _ _ K dep τ h_loc_15005 h_loc_8965
  obtain ⟨finite_measure_spec, -, -, -, -, -, -, finite_measure_condition_holds, -⟩ := w_arith.E.residue_measure_theorem
  have exists_bihomogeneous_coordinates := finite_family_eq K dep τ h_loc_15005.num h_loc_8965
  obtain ⟨witt_lift_binary_variable_weight, I₀, -, h_le_3214⟩ := finite_measure_condition_holds (∅ : Finset prime_measure_index) (K.image_kernel_factorizations (hom_100 K dep τ))
  obtain ⟨h_arg_7383, I₁, d₁, h_le_924⟩ := finite_measure_condition_holds I₀ fun x : prime_place_data K dep => K.image_kernel_factorizations (hom_100 K dep τ) (.inl x, ∅)
  obtain ⟨h_arg_10352, I₂, d₂, h_le_7201⟩ := finite_measure_condition_holds (I₀ ∪ I₁) fun x : NormalizedWeightCoordinates dep => K.image_kernel_factorizations (hom_100 K dep τ) (.inr x, ∅)
  have left : ∀ {V : augmented_index_sum} {I : Finset prime_measure_index} (J : Finset prime_measure_index), DependsOn V (I : Set prime_measure_index) →
      DependsOn V ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : augmented_index_sum} (I : Finset prime_measure_index) {J : Finset prime_measure_index}, DependsOn V (J : Set prime_measure_index) →
      DependsOn V ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_loc_3692 := disjoint_support_dependence_bound (disjoint_support_dependence_bound (coordinate_data_zero h_le_3214) h_le_3214.1 h_le_924 d₁)
    (Sum.rec (fun l => left I₁ (h_le_3214.1 l)) fun x => right I₀ (h_le_924.1 x)) h_le_7201 d₂
  let e : FiniteRelationWitnesses K dep × K.C → (FiniteRelationWitnesses K dep × K.C ⊕ prime_place_data K dep) ⊕ NormalizedWeightCoordinates dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = Sum.elim (Sum.elim witt_lift_binary_variable_weight h_arg_7383) h_arg_10352 ∘ e := ⟨_, rfl⟩
  have h_loc_16461 : CharZeroCoordinateData Z (K.image_kernel_factorizations (hom_100 K dep τ)) 0 := by
    convert finite_measure_spec _ _ _ h_loc_3692 ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have weighted_characteristic_integral : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set prime_measure_index) := fun x c hc => by simpa [int_109, e, hc] using h_le_3214.1 (x, c)
  have lift_radius : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set prime_measure_index) := fun x => by simpa [int_109, e] using h_le_924.1 x
  have integral_exponent_matrix : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set prime_measure_index) := fun x => by simpa [int_109, e] using h_le_7201.1 x
  have h_loc_23306 : CharZeroCoordinateData (Z ∘ Prod.map Sum.inl id) (K.image_kernel_factorizations (hom_100 K dep τ ∘ Sum.inl)) 0 :=
    finite_measure_spec _ _ _ h_loc_16461 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_loc_996 : CharZeroCoordinateData (Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) (K.image_kernel_factorizations (hom_100 K dep τ ∘ exists_valuation_adapted_coordinates K dep τ)) 0 :=
    finite_measure_spec _ _ _ h_loc_16461 ⟨Prod.map (exists_valuation_adapted_coordinates K dep τ) id, exists_bihomogeneous_coordinates.zero_one_two_injective.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := finite_index_spec_1 K h_loc_15005 (Z ∘ Prod.map Sum.inl id) (hom_100 K dep τ ∘ Sum.inl) (coordinate_local_weight K dep τ)
    h_loc_23306 (fun x => (exists_bihomogeneous_coordinates.size (.inl x)).1) exists_bihomogeneous_coordinates.card.2.1 exists_bihomogeneous_coordinates.sum.1
  obtain ⟨yp, h_loc_4630, hyp, -⟩ := finite_index_spec_1 K h_loc_15005 Z (hom_100 K dep τ) (relation_witness_weight K dep τ) h_loc_16461
    (fun x => (exists_bihomogeneous_coordinates.size x).1) exists_bihomogeneous_coordinates.card.1 exists_bihomogeneous_coordinates.sum.2.1
  have h_loc_9773 : ∀ α : NormalizedWeightCoordinates dep, K.Pol_100 (exponent_vector_bound.int α) ((hom_100 K dep τ ∘ exists_valuation_adapted_coordinates K dep τ) α) := fun α => by
    rw [← exists_bihomogeneous_coordinates.kind.2 α]
    exact (exists_bihomogeneous_coordinates.size _).1
  choose Θ hΘ using fun ω => finite_index_spec_1 K h_loc_15005 (Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) (hom_100 K dep τ ∘ exists_valuation_adapted_coordinates K dep τ)
    (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) h_loc_996 h_loc_9773 exists_bihomogeneous_coordinates.card.2.2 (exists_bihomogeneous_coordinates.sum.2.2 ω)
  have ha0 : ∀ x : FiniteRelationWitnesses K dep × Fin n, x.1 ∉ Set.range Sum.inl → exists_polynomial_circuit_coefficients K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_loc_15600 : K.LieRepresentationData Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) y₀ (K.eval_append_rename_right 60) 100 1 :=
    natural_number_bound_2 K h_loc_15005.num Sum.inl Z _ _ _ _ _ _ h_loc_16461.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, the_104, hU⟩ := weighted_product_bound_2 K h_loc_15005.num Z (hom_100 K dep τ) I₀ (I₁ ∪ I₂) (exists_polynomial_circuit_coefficients K dep τ) y₀ h_loc_16461 exists_bihomogeneous_coordinates.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) weighted_characteristic_integral
    (Sum.rec (fun x => left I₂ (lift_radius x)) fun x => right I₁ (integral_exponent_matrix x)) h_loc_15600
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjoint_span_image_1 := d₂
    left_depends_on_primes := fun x c => if hc : c = ∅ then hc ▸ right I₀ (lift_radius x) else left I₁ (weighted_characteristic_integral _ c hc)
    depends_on_right := integral_exponent_matrix
    side := ⟨Finset.subset_union_left, weighted_characteristic_integral, the_104⟩
    finite_index_condition_3 := h_loc_16461
    adapted_coordinate_data := h_loc_996
    left_representation := hy₀
    representation_data := h_loc_15600
    local_section_value_2 := ⟨h_loc_4630, hyp⟩
    lie_representation_data := fun ω => (hΘ ω).2.1
    lie_representation := fun ω => natural_number_bound_2 K h_loc_15005.num (exists_valuation_adapted_coordinates K dep τ) Z _ _ _ _ _ _ h_loc_16461.1 exists_bihomogeneous_coordinates.zero_one_two_injective
      exists_bihomogeneous_coordinates.kind.2 (exists_bihomogeneous_coordinates.adapted_coordinate_eq ω).1 (exists_bihomogeneous_coordinates.adapted_coordinate_eq ω).2 (hΘ ω).2.1
    weighted_product_bound_2 := hU }⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
