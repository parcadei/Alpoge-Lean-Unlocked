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

private theorem prime_parameter_le_kernel_factor {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.prime_parameter_2 ≤ z α) (l : σ × K.C) : K.prime_parameter_2 ≤ K.image_kernel_factorizations z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ subset_parameter K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.bounded_complexity_polynomial_locus.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem finite_compatibility : core_finiteness := by
  intro finite_family_eq finite_index_spec_1 natural_number_bound_2 weighted_product_bound_2 A n ι _ _ K dep τ h_loc_15005 h_loc_8965
  obtain ⟨finite_measure_spec, -, -, -, -, -, -, finite_measure_condition_holds, finite_set_condition_holds, -⟩ := w_arith.E.residue_measure_theorem
  have exists_bihomogeneous_coordinates := finite_family_eq K dep τ h_loc_15005.num h_loc_8965
  obtain ⟨h_arg_7383, I₁, -, h_le_924⟩ := finite_measure_condition_holds (∅ : Finset prime_measure_index) (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inl))
  obtain ⟨h_arg_10352, I₂, hdisj, h_le_7201⟩ := finite_measure_condition_holds I₁ (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inr))
  have h_loc_3692 := finite_set_condition_holds h_arg_7383 (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inl)) 0 0 h_arg_10352 (fun _ _ => 0)
    (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ h_le_7201 hdisj (by intro b x y h; rfl) h_le_924.1
    (coordinate_data_zero h_le_924) (fun _ => le_rfl) (by simp [Ari_102.PrimeLocalAnalysis.thi_100])
  set Z : FiniteRelationWitnesses K dep × K.C → augmented_index_sum := Sum.elim h_arg_7383 h_arg_10352 ∘ Equiv.sumProdDistrib _ _ _ with int_109
  have h_loc_16461 : CharZeroCoordinateData Z (K.image_kernel_factorizations (hom_100 K dep)) 0 := by
    have := finite_measure_spec _ _ _ h_loc_3692 (Equiv.sumProdDistrib (prime_place_data K dep) (NormalizedWeightCoordinates dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [int_109]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have h_loc_23306 : CharZeroCoordinateData (Z ∘ Prod.map Sum.inl id) (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inl)) 0 :=
    finite_measure_spec _ _ _ h_loc_16461 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_loc_996 : CharZeroCoordinateData (Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) (K.image_kernel_factorizations (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ)) 0 :=
    finite_measure_spec _ _ _ h_loc_16461 ⟨Prod.map (exists_valuation_adapted_coordinates K dep τ) id, exists_bihomogeneous_coordinates.zero_one_two_injective.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := finite_index_spec_1 K h_loc_15005 (Z ∘ Prod.map Sum.inl id) (hom_100 K dep ∘ Sum.inl) (coordinate_local_weight K dep τ)
    h_loc_23306 (fun x => (exists_bihomogeneous_coordinates.size (.inl x)).1) exists_bihomogeneous_coordinates.card.2.1 exists_bihomogeneous_coordinates.sum.1
  obtain ⟨yp, h_loc_4630, hyp, -⟩ := finite_index_spec_1 K h_loc_15005 Z (hom_100 K dep) (relation_witness_weight K dep τ) h_loc_16461
    (fun x => (exists_bihomogeneous_coordinates.size x).1) exists_bihomogeneous_coordinates.card.1 exists_bihomogeneous_coordinates.sum.2.1
  have h_loc_9773 : ∀ α : NormalizedWeightCoordinates dep, K.Pol_100 (exponent_vector_bound.int α) ((hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) α) := fun α => by
    rw [← exists_bihomogeneous_coordinates.kind.2 α]
    exact (exists_bihomogeneous_coordinates.size _).1
  choose Θ hΘ using fun ω => finite_index_spec_1 K h_loc_15005 (Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ)
    (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) h_loc_996 h_loc_9773 exists_bihomogeneous_coordinates.card.2.2 (exists_bihomogeneous_coordinates.sum.2.2 ω)
  have ha0 : ∀ x : FiniteRelationWitnesses K dep × Fin n, x.1 ∉ Set.range Sum.inl → exists_polynomial_circuit_coefficients K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_loc_15600 : K.LieRepresentationData Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) y₀ (K.eval_append_rename_right 60) 100 1 :=
    natural_number_bound_2 K h_loc_15005.num Sum.inl Z _ _ _ _ _ _ h_loc_16461.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (FiniteRelationWitnesses K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ exists_bihomogeneous_coordinates.card.1
  obtain ⟨U, h, hU⟩ := weighted_product_bound_2 K h_loc_15005.num Z (K.image_kernel_factorizations (hom_100 K dep)) (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) y₀ h_loc_16461
    (prime_parameter_le_kernel_factor h_loc_15005.num fun x => (exists_bihomogeneous_coordinates.size x).2) hcard h_loc_15600
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjoint_span_image_1 := hdisj
    left_depends_on_primes := fun x c => h_le_924.1 (x, c)
    depends_on_right := fun x c => h_le_7201.1 (x, c)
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
