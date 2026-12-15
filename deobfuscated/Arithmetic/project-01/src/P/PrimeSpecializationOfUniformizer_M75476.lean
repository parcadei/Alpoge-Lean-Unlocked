import P.ReductionAndAtlasHypotheses_M18148
import P.PrimeSpecializationOfUniformizer_M44824
import P.AlgebraicIndependentOfAdjoinEqTop_M49785
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.LocalCoordinates Matrix

namespace ProjectiveVarieties_1

namespace IntegralValuationExtension

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {τ₀ : Fin p → E} {τ : Fin p → L}
    (hτ : ∀ a, f (τ₀ a) = τ a) {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ₀ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * (Mᵀ.map f)ᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, valuation_extension_algebra_map, funext hτ, sum_bilinear_columns_mul_transpose, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem prime_specialization_of_uniformizer (o : ReductionAndAtlasHypotheses) (co : valuation_lift_condition) {r n n' d a₀ b₀ p : ℕ} (E L J : Type) [Field E] [Field L] [Algebra Alg_100 E] [Algebra Alg_100 L]
    [Algebra E L] [IsScalarTower Alg_100 E L] [Finite J] (τ : Fin p → L) (F : matrix_coordinate_polynomial r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : matrix_coordinate_polynomial r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField Alg_100 E).FG) (ha : 0 < a₀) (hb : 0 < b₀) (hp : 0 < p) (definable_formula_forall_of_reindex : AlgebraicIndependent Alg_100 τ)
    (cont_diff_at_smul_fderiv_apply : cone_transform_condition n' d a₀ b₀ F) (germ_rigidity_of_local_constancy : ∀ (D : Derivation Alg_100 L L) Y, derive_matrix_polynomial D F = transform_matrix_polynomial Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation Alg_100 L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over Alg_100 O →
      (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
        (∀ (D : Derivation Alg_100 L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
          ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O) ∧
      ∀ j, iterated_derivative_bound (n - (n' + 1)) d O (matrix_action_on_polynomial (h j).val F) → ∃ (α : Fin p → RelationTerm r n →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
        M' * Mᵀ = 1 ∧ (∀ (D : Derivation Alg_100 L L) b, ∑ a, M b a * D (τ a) = D ((matrix_action_on_polynomial (h j).val F).coeff (α b))) ∧
          ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O := by
  have adjoin_bound_of_polynomial_relation := o.smooth_hypersurface_condition_1
  have exists_subst_hom_preserving_constant := o.matrix_action_on_polynomial
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Alg_100 E).injective
  obtain ⟨e⟩ := o.valuation_integrality_4 r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (adjoin_bound_of_polynomial_relation Alg_100 L).2.2 E
  have kill : ∀ D : Derivation Alg_100 E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have h_loc_18305 : AlgebraicIndependent Alg_100 τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom Alg_100 E L) (by
    have : (IsScalarTower.toAlgHom Alg_100 E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis Alg_100 τ₀ := is_transcendence_basis_of_algebraic h_loc_18305 fun y => ((adjoin_bound_of_polynomial_relation Alg_100 E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (adjoin_bound_of_polynomial_relation Alg_100 E).2.1 p τ₀ h_loc_18305
  have h_loc_22397 : cone_transform_condition n' d a₀ b₀ F₀ := ((o.finite_field_condition_2 r n n' d a₀ b₀ E F₀).2 L (algebraMap E L)).1 (by rwa [hF])
  have mp := fun P : matrix_coordinate_polynomial r n E => (exists_subst_hom_preserving_constant r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : matrix_coordinate_polynomial r n E), matrix_polynomial_degree_bound d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (coefficient_eval_hom (map (algebraMap E L) P) (e.φ l)) = 1) → iterated_derivative_bound (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_valuation_eq_one O _ _ hl
  have h_loc_18503 : ∀ (D : Derivation Alg_100 E E) Y, derive_matrix_polynomial D F₀ = transform_matrix_polynomial Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : derive_matrix_polynomial D' F = map (algebraMap E L) (derive_matrix_polynomial D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((exists_subst_hom_preserving_constant r n L F).2.2.2.2.2.2.2.2.2 Alg_100 D').1, coeff_map, ((exists_subst_hom_preserving_constant r n E F₀).2.2.2.2.2.2.2.2.2 Alg_100 D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, germ_rigidity_of_local_constancy D' _ e1 a, map_zero]
  obtain ⟨m, π, hs, H⟩ := co r n n' d a₀ b₀ p E τ₀ δ F₀ ha hb ⟨fg, tb, hδ⟩ h_loc_22397 h_loc_18503 J h₀ hp
  refine ⟨m, algebraMap E L ∘ π, fun z => hs (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  have h_loc_11990 : Over Alg_100 (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, M', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, H2⟩ := H _ h_loc_11990
  refine ⟨⟨fun b => algebraMap E L (z b), _, _, (push _ O hτ map_zeta_ratio_inv_action determinant_product_equations_of_fintype).1, fun D b => ?_, (push _ O hτ map_zeta_ratio_inv_action determinant_product_equations_of_fintype).2⟩, fun j hj => ?_⟩
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (matrix_action_on_polynomial (h₀ j).val F₀) = matrix_action_on_polynomial (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((exists_subst_hom_preserving_constant r n L F).2.2.2.1 d cont_diff_at_smul_fderiv_apply.multiadditive_extension).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, M', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := H2 j (down O _ (((exists_subst_hom_preserving_constant r n E F₀).2.2.2.1 d h_loc_22397.multiadditive_extension).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, _, _, (push _ O hτ map_zeta_ratio_inv_action determinant_product_equations_of_fintype).1, fun D b => ?_, (push _ O hτ map_zeta_ratio_inv_action determinant_product_equations_of_fintype).2⟩
    rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, hτ]

end IntegralValuationExtension

theorem matrix_valuation_of_matrix_estimate : ReductionAndAtlasHypotheses → valuation_lift_condition → valuation_compatibility_condition := by
  intro o co r n n' d a₀ b₀ p L J _ _ _ _ τ F h ha hb hp definable_formula_forall_of_reindex cont_diff_at_smul_fderiv_apply germ_rigidity_of_local_constancy gen
  obtain ⟨_⟩ := IntegralValuationExtension.exists_map_of_aeval_eq_zero_iff L
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := lie_normalizer_reduction_2.exists_common_field_of_definition (k := Alg_100) τ F h
  obtain ⟨m, π, h_loc_21154, H⟩ := IntegralValuationExtension.prime_specialization_of_uniformizer o co E L J τ F h τ₀ F₀ h₀ hτ hF hh fg ha hb hp (IntegralValuationExtension.algebraic_independent_of_adjoin_eq_top Alg_100 definable_formula_forall_of_reindex) cont_diff_at_smul_fderiv_apply
    (fun D Y e a => by
      obtain ⟨D', q⟩ := IntegralValuationExtension.exists_prime_le_of_derivative_det_not_mem Alg_100 D
      exact (q _).symm.trans (germ_rigidity_of_local_constancy D' Y (Eq.trans (by simp only [derive_matrix_polynomial, q]) e) a)) fun D hD y => by
      obtain ⟨D', q⟩ := IntegralValuationExtension.exists_prime_le_of_derivative_det_not_mem Alg_100 D
      obtain ⟨g1, g2⟩ := gen D' fun a => (q _).trans (hD a)
      refine kill D hD (fun α => ?_) (fun j i i' => (q _).symm.trans (g2 j i i')) y
      rw [← q, ← ((o.matrix_action_on_polynomial r n L F).2.2.2.2.2.2.2.2.2 ℚ D').1, g1]
      simp
  refine ⟨m, π, h_loc_21154, fun O hO => ?_⟩
  obtain ⟨⟨z, M, M', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩, H2⟩ := H O (IntegralValuationExtension.exists_level_compatible_map Alg_100 hO)
  refine ⟨⟨z, M, M', map_zeta_ratio_inv_action, fun D b => ?_, unit_equation_ratio_height_le⟩, fun j hj => ?_⟩
  · obtain ⟨D', q⟩ := IntegralValuationExtension.up Alg_100 o.smooth_hypersurface_condition_1 D
    simpa only [q] using determinant_product_equations_of_fintype D' b
  · obtain ⟨α, M, M', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := H2 j hj
    refine ⟨α, M, M', map_zeta_ratio_inv_action, fun D b => ?_, unit_equation_ratio_height_le⟩
    obtain ⟨D', q⟩ := IntegralValuationExtension.up Alg_100 o.smooth_hypersurface_condition_1 D
    simpa only [q] using determinant_product_equations_of_fintype D' b

end ProjectiveVarieties_1
