module
public import P.LieSubalgebraReduction_M77372
public import P.HomogeneousCoeffScalarTower_M70189
public import P.ExistsValuationSubringComap_M50592

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.lie_subalgebra_valuation_condition
open Module MvPolynomial

def conjugate_derivation_3 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L) :
    Derivation E L L where
  toFun x := τ.symm (D (τ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [D.map_smul, map_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (D (τ (x * y))) = x * τ.symm (D (τ y)) + y * τ.symm (D (τ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem conjugate_derivation_apply_1 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (x : L) : conjugate_derivation_3 τ D x = τ.symm (D (τ x)) := rfl

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_alg_hom_apply {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem derivation_equiv_coordinate_identity (ω : HomogeneousCoefficientSystem ρ) {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (o : Fin (r + 1)) (z : Fin (r + 1) → L) (i : Fin p) :
    ∑ a, lam i a • ω.value_1 a o (fun l => τ (z l)) D = τ (∑ a, lam i a • ω.value_1 a o z (conjugate_derivation_3 τ D)) := by
  simp only [map_sum, map_smul, HomogeneousCoefficientSystem.value_1, map_mul, conjugate_derivation_apply_1, AlgEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (· * D (τ (z l))) (aeval_alg_hom_apply ((τ : L →ₐ[E] L).restrictScalars k) z (ω.c a o l))

theorem coordinate_chart_change (ω : HomogeneousCoefficientSystem ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [Algebra K L] [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_loc_18639 o' : Fin (r + 1)}
    {x : Fin (r + 1) → K} {η : Fin (r + 1) → L}
    (hη : ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.value_1 a o' η D =
        ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (η l) = 0))
    (τ : L ≃ₐ[E] L) (hτ : ∀ z, τ (algebraMap K L z) = algebraMap K L z) (D : Derivation E L L) :
    (∀ i, ∑ a, lam i a • ω.value_1 a o' (fun l => τ (η l)) D =
        ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (τ (η l)) = 0) := by
  have hx : ∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) D =
      τ (∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) (conjugate_derivation_3 τ D)) := fun i => by
    have := derivation_equiv_coordinate_identity ω lam τ D h_loc_18639 (fun l => algebraMap K L (x l)) i
    simp only [hτ] at this
    exact this
  obtain ⟨h1, h2⟩ := hη (conjugate_derivation_3 τ D)
  refine ⟨fun i => ?_, fun h l => ?_⟩
  · rw [derivation_equiv_coordinate_identity ω lam τ D o' η i, h1 i, hx i]
  · have h0 : ∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) (conjugate_derivation_3 τ D) = 0 := fun i => by
      have := hx i
      rw [h i] at this
      exact (map_eq_zero_iff _ τ.injective).1 this.symm
    have := h2 h0 l
    rw [conjugate_derivation_apply_1, map_eq_zero_iff _ τ.symm.injective] at this
    exact this

theorem scalar_tower_linear_forms (ω : HomogeneousCoefficientSystem ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra E K] [Algebra E L] [Algebra K L] [IsScalarTower k K L] [IsScalarTower E K L] {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → K) (D : K → K) (D' : L → L)
    (h : ∀ f, D' (algebraMap K L f) = algebraMap K L (D f)) (i : Fin p) :
    algebraMap K L (∑ a, lam i a • ω.value_1 a o z D) = ∑ a, lam i a • ω.value_1 a o (fun l => algebraMap K L (z l)) D' := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E K L,
    subfield_derivation_condition.homogeneous_coeff_scalar_tower ω _ o z D D' h]

theorem projective_addition_scalar_extension [CharZero k] (hρ : Homogeneous_1 ρ) {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws)
    (commuting_matrix_polynomial_relation : ω.IntegralSubsetMonomials) (hIS : exists_valuation_subgroup)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    [IsScalarTower k C K]
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_loc_18639 : Fin (r + 1)} {x : Fin (r + 1) → K}
    (hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_1 a h_loc_18639 x v = 0) (c : K)
    {h_arg_10390 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.projective_chart_condition_1 h_arg_10390 η)
    (h_mem_780 : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ c, algebraMap E (AlgebraicClosure K) c ∈ O) →
      (∀ l, algebraMap K (AlgebraicClosure K) (x l) ∈ O) → (algebraMap K (AlgebraicClosure K) c)⁻¹ ∈ O →
        ∀ l, η l ∈ O)
    (h_loc_7175 : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.value_1 a h_arg_10390 η D =
        ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.projective_chart_condition_1 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value_1 a o' y D') = n • ∑ a, lam i a • ω.value_1 a h_loc_18639 x D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x l ∈ O) → c⁻¹ ∈ O →
        IntegralAt_1 ω.Λ O fun l => algebraMap C K (y l) := by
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
    have e := aeval_alg_hom_apply (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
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
  have hconj := fun σ D => coordinate_chart_change ω lam h_loc_7175 (τ σ) (h_loc_21611 σ) D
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
  have h_loc_14410 : ∀ l, intermediate_field_data_2 l ∈ (algebraMap C K).range := by
    intro l
    refine hC _ fun v => ?_
    obtain ⟨matrix_entries_linear, h_loc_6697⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := E) (C := K) (K := L) (v.restrictScalars E)
    have hvx : ∀ i, ∑ a, lam i a • ω.value_1 a h_loc_18639 (fun l => algebraMap K L (x l)) matrix_entries_linear = 0 := fun i => by
      rw [← scalar_tower_linear_forms ω lam h_loc_18639 x v matrix_entries_linear h_loc_6697 i, hxv v i, map_zero]
    have com_102 : ∀ a, ω.value_1 a o' intermediate_field_data_2 v = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← subfield_derivation_condition.homogeneous_coeff_scalar_tower ω a o' intermediate_field_data_2 v matrix_entries_linear h_loc_6697, complex_function_pairing matrix_entries_linear a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ matrix_entries_linear).2 hvx l, mul_zero]
    exact commuting_matrix_polynomial_relation K o' intermediate_field_data_2 hlo_123 (v.restrictScalars k) com_102 l
  choose y hy using h_loc_14410
  have h_loc_7969 : (fun l => algebraMap C K (y l)) = intermediate_field_data_2 := funext hy
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', y, Fintype.card_pos, ⟨hlo_123.1, ?_, fun i => ?_⟩, ?_, ?_⟩
  · exact (algebraMap C K).injective (by rw [map_one, hy]; exact hlo_123.2.1)
  · have e := aeval_alg_hom_apply (IsScalarTower.toAlgHom k C K) y (ρ i)
    refine (map_eq_zero_iff (algebraMap C K) (algebraMap C K).injective).1 (e.symm.trans ?_)
    exact (congrArg (fun z => aeval z (ρ i)) h_loc_7969).trans (hlo_123.2.2 i)
  · intro D D' h_loc_17824 i
    obtain ⟨lie_word_valuation_family, hDL⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    have e1 : algebraMap C K (∑ a, lam i a • ω.value_1 a o' y D') =
        ∑ a, lam i a • ω.value_1 a o' (fun l => algebraMap C K (y l)) D :=
      scalar_tower_linear_forms ω lam o' y D' D h_loc_17824 i
    rw [e1, h_loc_7969, scalar_tower_linear_forms ω lam o' intermediate_field_data_2 D lie_word_valuation_family hDL i, hsum lie_word_valuation_family i, map_nsmul,
      scalar_tower_linear_forms ω lam h_loc_18639 x D lie_word_valuation_family hDL i]
  · intro O hE h_loc_13692 hc
    obtain ⟨O', h_loc_12522⟩ := exists_valuation_subring_comap_1 (L := L) O
    have hmem : ∀ z : K, z ∈ O → algebraMap K L z ∈ O' := fun z hz => by
      rw [← h_loc_12522] at hz
      exact ValuationSubring.mem_comap.1 hz
    obtain ⟨T, hT⟩ := hIS k r ι ρ hρ ω G
    obtain ⟨H, hH⟩ := hT L O' fun t _ => by
      rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k E K]
      exact hmem _ (hE _)
    have h_loc_2 : ∀ σ : K₁ →ₐ[K] L, G.map hρ (σ.restrictScalars k) P₁ ∈ H := by
      intro σ
      refine (hH _ _ (h_loc_10457 σ)).2 ⟨h_arg_10390, hη.1, ?_, fun l => ?_⟩
      · rw [(h_loc_84 σ).2.1]; exact one_ne_zero
      · rw [(h_loc_84 σ).2.1, div_one]
        have := h_mem_780 (O'.comap ((τ σ : L →ₐ[E] L) : L →+* L)) (fun c => ?_) (fun l => ?_) ?_ l
        · exact ValuationSubring.mem_comap.1 this
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap E L c) ∈ O'
          rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply E K L]
          exact hmem _ (hE c)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L (x l)) ∈ O'
          rw [h_loc_21611]
          exact hmem _ (h_loc_13692 l)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L c)⁻¹ ∈ O'
          rw [map_inv₀, h_loc_21611, ← map_inv₀]
          exact hmem _ hc
    have h_loc_11784 : G.map hρ (IsScalarTower.toAlgHom k K L) Q ∈ H := by
      rw [hQ]
      exact H.sum_mem fun σ _ => h_loc_2 σ
    obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbl⟩ := (hH _ _ (G.base_change_compatibility_map hρ _ h_ne_zero_775)).1 h_loc_11784
    rw [h_loc_7969]
    refine ⟨b, hb, fun h => analytic_polynomial_condition_of_special_linear (by simp [h]), fun l => ?_⟩
    have := hbl l
    rw [← h_loc_12522, ValuationSubring.mem_comap, map_div₀]
    exact this

end Corollaries_1.LogCotangent_1.lie_subalgebra_valuation_condition
