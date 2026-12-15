module
public import P.Closed_M69270
public import P.TangentMinorCrossIdentity_M76276
public import P.ExistsCoordinateDerivationBasis_M30698
public import P.ExistsInterpolationBasis_M79541
public import P.ExistsDerivationOnTranscendenceBasis_M29458
public import P.ExistsIndependentSubfamilySameKernel_M24510
public import P.ExistsNonsingularColumnSelection_M39219
public import P.TangentMinorIdentity_M35479
public import P.GramFormBasisExpansion_M76945


@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

theorem homogeneous_matrix_relation (h_loc_23403 : dedekind_number_field_condition_5) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {deg : h_arg_4678 → ℕ}
    (h_le_1549 : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : HomogeneousMatrixFamily ρ) (hω : ω.Closed_1) (Z : PointedFieldExtension k r)
    (h_loc_1613 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.tangent_minor_cross_identity ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.tangent_minor_cross_identity ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.tangent_minor_cross_identity ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.tangent_minor_cross_identity ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.tangent_minor_cross_identity ω I₀ I) = 0) →
        (∀ i j, Z.gram_form_eq_quadratic_of_sum ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.gram_form_eq_quadratic_of_sum ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, h_lt_762, h_loc_3417⟩ := exists_coordinate_derivation_basis_1 Z.D (Z.differential_component ω) I₀ hI₀
  have prime_measure_eq_3 : ∀ i p, Z.gram_form_eq_quadratic_of_sum ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have log_height_rat_cast_le_1 : ∀ I, Z.tangent_minor_cross_identity ω I₀ I = (Matrix.of fun i p => Z.gram_form_eq_quadratic_of_sum ω (I i) (δ p)).det := h_lt_762
  have com_102 : ∀ a p, Z.gram_form_eq_quadratic_of_sum ω a (δ p) = Z.tangent_minor_cross_identity ω I₀ (Function.update I₀ p a) :=
    fun a p => (h_loc_3417 a p).trans (log_height_rat_cast_le_1 _).symm
  set N := derivation_coordinate_span (fun p => δ p) fun matrix_relation_of_mem : Fin ω.g × Fin Z.n => Z.gram_form_eq_quadratic_of_sum ω matrix_relation_of_mem.1 (δ matrix_relation_of_mem.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h matrix_relation_of_mem => h matrix_relation_of_mem.1 matrix_relation_of_mem.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (PointedFieldExtension.closed_form_derivation_basis_identity h_le_1549 hω h_loc_1613 δ prime_measure_eq_3 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v wed_100 u hu
    rw [hmem] at wed_100 hu ⊢
    exact h_loc_23403 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.gram_form_eq_quadratic_of_sum ω t (δ q)) hcomm
      (fun t p q => PointedFieldExtension.homogeneous_relation_derivation_condition h_le_1549 hω h_loc_1613 δ prime_measure_eq_3 t p q) v u wed_100 hu
  obtain ⟨m, e, σ, heN, h_loc_19121, hlo_136, h_loc_5765⟩ := exists_adapted_derivation_family (fun p => δ p) N hN
  have h_loc_12334 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.gram_form_eq_quadratic_of_sum ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => hlo_136 u ((hmem u).2 hu)
  have hfin := PointedFieldExtension.tangent_minor_identity δ log_height_rat_cast_le_1 com_102 e σ (fun s => (hmem _).1 (heN s)) h_loc_19121 h_loc_12334
  obtain ⟨c, R, h_arg_9065, h_arg_12252⟩ :=
    exists_independent_subfamily_same_kernel fun I => derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ I)
  have exists_det_difference_representation : (⨅ i, LinearMap.ker (derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, derivation_pairing_apply] at hX ⊢
    · exact h_arg_12252 X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := exists_nonsingular_column_selection Z.D
    (fun i => derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ (R i))) h_arg_9065 (by rw [exists_det_difference_representation, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => h_arg_12252 X hX I, fun P V hV h_loc_4065 => ?_⟩
  ·
    refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine is_algebraic_of_derivations_vanish _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (derivation_eval_linear_map (Z.tangent_minor_cross_identity ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (PointedFieldExtension.kills_field_iff_kills_minors I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact PointedFieldExtension.homogeneous_polynomial_derivation_condition h_le_1549 hω h_loc_1613 δ prime_measure_eq_3 e σ h_loc_12334
      (fun u hu => h_loc_5765 u ((hmem u).2 hu)) P V
      (fun j => (PointedFieldExtension.tangent_minor_update δ log_height_rat_cast_le_1 com_102 (V j)).1 (hV j)) h_loc_4065

end Corollaries_1.GeneratedCotangent_1
