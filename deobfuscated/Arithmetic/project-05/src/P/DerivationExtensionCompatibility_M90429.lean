module
public import P.FgAdjoinAndIsTranscendenceBasis_M85583

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.core_hypothesis_2
open MvPolynomial

private theorem integral_monomials_base_change_1 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous_1 ρ) {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws)
    (commuting_matrix_polynomial_relation : ω.IntegralSubsetMonomials) {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_loc_18639 : Fin (r + 1)} {x : Fin (r + 1) → K}
    {h_arg_10390 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.projective_chart_condition_1 h_arg_10390 η)
    (h_loc_7175 : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.value_1 a h_arg_10390 η D =
        ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → K) (Q : G.FieldValuedPoint K), 0 < n ∧ ω.projective_chart_condition_1 o' y ∧ Q.BaseChangeCompatibility y ∧
      (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value_1 a o' y D = n • ∑ a, lam i a • ω.value_1 a h_loc_18639 x D) ∧
      ∀ D : Derivation E K K, (∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 x D = 0) → ∀ l, D (y l) = 0 := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.projective_chart_condition_1 h_arg_10390 η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := lie_subalgebra_valuation_condition.aeval_alg_hom_apply (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hη₁.2.2
    ⟨h_arg_10390, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := subfield_derivation_condition.exists_point_of_finite_extension hρ G (C := K) (P₁ : G.FieldValuedPoint K₁)
  obtain ⟨o', intermediate_field_data_2, hlo_123, h_ne_zero_775⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ (Q : ω.FieldValuedPoint K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ h_loc_21611 h_arg_11234 using hτ
  have hconj := fun σ D => lie_subalgebra_valuation_condition.coordinate_chart_change ω lam h_loc_7175 (τ σ) (h_loc_21611 σ) D
  have h_loc_10457 : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).BaseChangeCompatibility fun l => τ σ (η l) := fun σ => by
    have h := G.base_change_compatibility_map hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => h_arg_11234 σ l
    rwa [e] at h
  have h_loc_84 : ∀ σ : K₁ →ₐ[K] L, ω.projective_chart_condition_1 h_arg_10390 fun l => τ σ (η l) := fun σ =>
    subfield_derivation_condition.projective_chart_map (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have complex_function_pairing : ∀ (lie_word_valuation_family : Derivation E L L) a, ω.value_1 a o' (fun l => algebraMap K L (intermediate_field_data_2 l)) lie_word_valuation_family =
      ∑ σ : K₁ →ₐ[K] L, ω.value_1 a h_arg_10390 (fun l => τ σ (η l)) lie_word_valuation_family := by
    intro lie_word_valuation_family a
    have h1 := G.sum_assignment_terms hρ a (lie_word_valuation_family.restrictScalars k) (G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k K L) h_ne_zero_775)
      (subfield_derivation_condition.projective_chart_map _ hlo_123)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.sum_assignment_terms hρ a (lie_word_valuation_family.restrictScalars k) (h_loc_10457 σ) (h_loc_84 σ)
  have hsum : ∀ (lie_word_valuation_family : Derivation E L L) i, ∑ a, lam i a • ω.value_1 a o' (fun l => algebraMap K L (intermediate_field_data_2 l)) lie_word_valuation_family =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) lie_word_valuation_family := by
    intro lie_word_valuation_family i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.value_1 a h_arg_10390 (fun l => τ σ (η l)) lie_word_valuation_family := by
          simp only [complex_function_pairing, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) lie_word_valuation_family :=
          Finset.sum_congr rfl fun σ _ => (hconj σ lie_word_valuation_family).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', intermediate_field_data_2, Q, Fintype.card_pos, hlo_123, h_ne_zero_775, fun D i => ?_, fun D hD l => ?_⟩
  · obtain ⟨lie_word_valuation_family, hDL⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    rw [lie_subalgebra_valuation_condition.scalar_tower_linear_forms ω lam o' intermediate_field_data_2 D lie_word_valuation_family hDL i, hsum lie_word_valuation_family i, map_nsmul,
      lie_subalgebra_valuation_condition.scalar_tower_linear_forms ω lam h_loc_18639 x D lie_word_valuation_family hDL i]
  · obtain ⟨lie_word_valuation_family, hDL⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := E) (C := K) (K := L) D
    have hvx : ∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) lie_word_valuation_family = 0 := fun i => by
      rw [← lie_subalgebra_valuation_condition.scalar_tower_linear_forms ω lam h_loc_18639 x D lie_word_valuation_family hDL i, hD i, map_zero]
    have com_102 : ∀ a, ω.value_1 a o' intermediate_field_data_2 D = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← subfield_derivation_condition.homogeneous_coeff_scalar_tower ω a o' intermediate_field_data_2 D lie_word_valuation_family hDL, complex_function_pairing lie_word_valuation_family a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ lie_word_valuation_family).2 hvx l, mul_zero]
    exact commuting_matrix_polynomial_relation K o' intermediate_field_data_2 hlo_123 (D.restrictScalars k) com_102 l

variable (S : SmoothHomogeneousPresentation)

private theorem derivation_extension_compatibility {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (D : Derivation S.E L L) {P : S.G.FieldValuedPoint L} {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (h : P.BaseChangeCompatibility x)
    (ho : S.ω.projective_chart_condition_1 o x) (a : Fin S.ω.g) : S.point_derivation_coordinate D P a = S.ω.value_1 a o x D :=
  S.G.sum_assignment_terms S.homogeneous a _ h ho

variable {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem exists_polynomial_for_separable_fibers (SL : LieSubalgebraReduction) (Y : S.G.FieldValuedPoint K) (hY : S.projective_polynomial_condition Y) (h_loc_7458 : S.ThetaRelationEmbedding Y Y) (Z : S.G.FieldValuedPoint K₀)
    (int_109 : S.projective_polynomial_condition Z) :
    ∃ (n : ℕ) (Ψ : S.G.FieldValuedPoint K₀), n ≠ 0 ∧ S.ThetaRelationEmbedding Y (Ψ - n • Z) ∧
      ∃ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → K₀), Ψ.BaseChangeCompatibility y ∧ y b = 1 ∧
        ∀ D : Derivation S.E K₀ K₀, satisfies_differential_equation S Y D Z → ∀ l, D (y l) = 0 := by
  classical
  obtain ⟨m, p, e, lam, -, hlo_136, exists_det_difference_representation⟩ := S.exists_span_description_at_point Y
  have h_loc_18134 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := exists_det_difference_representation S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have h_le_1258 : ∀ v : Fin S.ω.g → S.E, (∃ D, S.point_derivation_coordinate D Y = fun a => algebraMap S.E K (v a)) →
      ∀ i, ∑ a, lam i a * v a = 0 := fun v wed_100 => (h_loc_18134 v).2 ((hlo_136 v).1 wed_100)
  obtain ⟨h_loc_11509, β, hβ, h_loc_8393⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous (Y : S.ω.FieldValuedPoint K)
  obtain ⟨o, ξ, hξ, h_loc_16558, hadj⟩ := int_109
  obtain ⟨q, hq, exists_bounded_automorphy_factor_1⟩ := SL S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.E K K₀ m p e lam
    (fun t ht => (h_loc_18134 t).1 ht) h_loc_11509 β hβ
    (fun D i => by
      have h := h_loc_7458 (lam i) (fun v wed_100 => h_le_1258 v wed_100 i) D
      simpa only [derivation_extension_compatibility S D h_loc_8393 hβ] using h)
    (fun j => by
      obtain ⟨D, hD⟩ := (hlo_136 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
      exact ⟨D, fun a => (derivation_extension_compatibility S D h_loc_8393 hβ a).symm.trans (congrFun hD a)⟩)
    o ξ hξ hadj
  have exi_115 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval (fun l => algebraMap K₀ (AlgebraicClosure K₀) (ξ l)) q' =
        algebraMap K₀ (AlgebraicClosure K₀) (aeval ξ q') := fun q' =>
    lie_subalgebra_valuation_condition.aeval_alg_hom_apply (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) ξ q'
  obtain ⟨h_arg_10390, η, hη, -, h_loc_7175⟩ := exists_bounded_automorphy_factor_1 (AlgebraicClosure K₀) (fun l => algebraMap K₀ _ (ξ l))
    (fun q' h => by rw [exi_115, h, map_zero]) (by rw [exi_115]; exact (map_ne_zero _).2 hq)
  obtain ⟨n, o', y, Q, hn, hy, h_ne_zero_775, hsum, h_loc_5765⟩ := integral_monomials_base_change_1 S.homogeneous S.G S.spanning lam hη h_loc_7175
  refine ⟨n, Q, hn.ne', fun h_loc_24045 h_lt_96 D => ?_, o', y, h_ne_zero_775, hy.2.1, fun D hD l => h_loc_5765 D (fun i => ?_) l⟩
  · have hw : ∀ a, S.point_derivation_coordinate D (Q - n • Z) a = S.ω.value_1 a o' y D - n • S.ω.value_1 a o ξ D := fun a => by
      show S.G.gram_form_eq_quadratic_of_sum S.homogeneous a _ (Q - n • Z) = _
      rw [map_sub, map_nsmul]
      exact congrArg₂ (· - ·) (derivation_extension_compatibility S D h_ne_zero_775 hy a) (congrArg _ (derivation_extension_compatibility S D h_loc_16558 hξ a))
    have h_loc_11146 : ∀ i, ∑ a, lam i a • S.point_derivation_coordinate D (Q - n • Z) a = 0 := fun i => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hw a, smul_sub, smul_comm (lam i a) n], Finset.sum_sub_distrib,
        ← Finset.smul_sum, hsum D i, sub_self]
    have h_loc_22753 := (exists_det_difference_representation K₀ _).1 h_loc_11146
    generalize S.point_derivation_coordinate D (Q - n • Z) = w₀ at h_loc_22753 ⊢
    induction h_loc_22753 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have h := h_lt_96 (e j) ((hlo_136 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
    | zero => simp
    | add w w' _ _ h h' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, h, h', add_zero]
    | smul c w _ h => simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, h, smul_zero]
  · have h := hD (lam i) (fun v wed_100 => h_le_1258 v wed_100 i)
    simpa only [derivation_extension_compatibility S D h_loc_16558 hξ] using h

end Corollaries_1.LogCotangent_1.core_hypothesis_2
