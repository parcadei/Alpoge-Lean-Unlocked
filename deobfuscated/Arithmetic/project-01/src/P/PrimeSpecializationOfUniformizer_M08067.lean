import P.ExistsBoundedDegreeMap_M97223
import P.ValuationAevalEqOneOfTranscendental_M62189
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces_1

namespace LocalCoordinates

theorem valuation_extension_algebra_map {p : ℕ} {E L : Type} [Field E] [Field L] (f : E →+* L) (τ : Fin p → E) (i : Fin (p + 1)) :
    f (tendsto_of_flat_valuation_transfer τ i) = tendsto_of_flat_valuation_transfer (fun a => f (τ a)) i := by
  refine Fin.cases ?_ (fun a => ?_) i
  · exact map_one f
  · rfl

theorem prime_specialization_of_uniformizer (eval_product_coeff_relation : arithmetic_action_intermediate_valuation) (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (gi : valuation_restriction_condition_88) (adjoin_bound_of_polynomial_relation : valuation_comparison_condition_8) (co : Core) (n d p : ℕ) (k E L J : Type)
    [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Finite J] (τ : Fin p → L) (F : MvPolynomial (Fin n) L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : MvPolynomial (Fin n) E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField k E).FG) (hd : 3 ≤ d) (hp : 0 < p) (definable_formula_forall_of_reindex : AlgebraicIndependent k τ)
    (ho : F.IsHomogeneous d) (cont_diff_at_smul_fderiv_apply : IsSmoothForm_1 F)
    (germ_rigidity_of_local_constancy : ∀ (D : Derivation k L L) Y, derive_coefficients D F = arithmeticAction_1 Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, iterated_derivative_bound O (subst (h j).val F) → ∃ (α : Fin p → finite_family_count_condition n) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((subst (h j).val F).coeff (α b)) := by
  haveI : CharZero k := (algebraMap k ℂ).charZero
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have has_matrix_derivative_at_ratio : d ≠ 0 := by omega
  obtain ⟨e⟩ := eval_product_coeff_relation n d
  obtain ⟨ext, rep⟩ := (adjoin_bound_of_polynomial_relation k L).2.2 E
  have kill : ∀ D : Derivation k E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have h_loc_18305 : AlgebraicIndependent k τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E L) (by
    have : (IsScalarTower.toAlgHom k E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis k τ₀ := is_transcendence_basis_of_algebraic h_loc_18305 fun y => ((adjoin_bound_of_polynomial_relation k E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (adjoin_bound_of_polynomial_relation k E).2.1 p τ₀ h_loc_18305
  have h_loc_21922 : F₀.IsHomogeneous d := IsHomogeneous.of_map inj (by rwa [hF])
  have mp := fun P : MvPolynomial (Fin n) E => (exists_subst_hom_preserving_constant n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : MvPolynomial (Fin n) E), Over k O → P.IsHomogeneous d →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (val (map (algebraMap E L) P) (e.φ l)) = 1) → iterated_derivative_bound (O.comap (algebraMap E L)) P := by
    intro O P hO hP h1 ⟨l, hl⟩
    refine (gi n d e E _ P hP (valuation_nat_cast_eq_one_of_base_mem_1 (k := k) _ (fun a => ?_) has_matrix_derivative_at_ratio)).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hO a
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_valuation_eq_one O _ _ hl
  have h_loc_22397 : IsSmoothForm_1 F₀ := by
    have h_le_6417 : (d : L) ≠ 0 := by
      rw [← map_natCast (algebraMap k L)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 has_matrix_derivative_at_ratio)
    obtain ⟨l, hl⟩ := e.ne L F h_le_6417 ho cont_diff_at_smul_fderiv_apply
    obtain ⟨G, hG, hs⟩ := down ⊤ F₀ (fun _ => ValuationSubring.mem_top _) h_loc_21922 (fun _ => ValuationSubring.mem_top _)
      ⟨l, by
        rw [hF]
        exact (val_100 ⊤ _).2 ⟨hl, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩⟩
    rw [← hG]
    exact ((exists_subst_hom_preserving_constant n _ G).2.2.2.2.2.1 E _).2.2.2.2 hs
  have h_loc_18503 : ∀ (D : Derivation k E E) Y, derive_coefficients D F₀ = arithmeticAction_1 Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : derive_coefficients D' F = map (algebraMap E L) (derive_coefficients D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((exists_subst_hom_preserving_constant n L F).2.2.2.2.2.2.2.2.2 k D').1, coeff_map, ((exists_subst_hom_preserving_constant n E F₀).2.2.2.2.2.2.2.2.2 k D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, germ_rigidity_of_local_constancy D' _ e1 a, map_zero]
  obtain ⟨m, s, hm, hs, H⟩ := co n d p k E J τ₀ δ F₀ h₀ hd hp fg tb hδ h_loc_21922 h_loc_22397 h_loc_18503
  refine ⟨m, algebraMap E L s, hm, (map_ne_zero _).2 hs, fun O hO i => ?_⟩
  have h_loc_11990 : Over k (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, hz⟩, H2⟩ := H _ h_loc_11990 i
  have e1 : algebraMap E L (s * tendsto_of_flat_valuation_transfer τ₀ i) = algebraMap E L s * tendsto_of_flat_valuation_transfer τ i := by
    rw [map_mul, valuation_extension_algebra_map, funext hτ]
  refine ⟨⟨fun b => algebraMap E L (z b), (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a (z b) / z b), ?_,
    fun D b => ?_⟩, fun j hj => ?_⟩
  · rw [← e1, ← RingHom.map_det]
    exact valuation_map_le_pow O _ _ _ _ hz
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (subst (h₀ j).val F₀) = subst (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (gi n d e L O _ ((exists_subst_hom_preserving_constant n L F).2.2.1 (h j).val d ho) (valuation_nat_cast_eq_one_of_base_mem_1 (k := k) _ hO has_matrix_derivative_at_ratio)).1 hj
    rw [← e2] at g1
    obtain ⟨α, hα⟩ := H2 j (down O _ hO ((exists_subst_hom_preserving_constant n E F₀).2.2.1 (h₀ j).val d h_loc_21922) g1.1 g1.2)
    refine ⟨α, (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a ((subst (h₀ j).val F₀).coeff (α b))), ?_,
      fun D b => ?_⟩
    · rw [← e1, ← RingHom.map_det]
      exact valuation_map_le_pow O _ _ _ _ hα
    · rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hτ]

end LocalCoordinates

theorem valuation_matrix_of_comparison : arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → valuation_comparison_condition_8 → Core → matrix_action_coefficient_derivation_formula := by
  intro eval_product_coeff_relation exists_subst_hom_preserving_constant gi adjoin_bound_of_polynomial_relation co n d p k L J _ _ _ _ _ τ F h hd hp definable_formula_forall_of_reindex ho cont_diff_at_smul_fderiv_apply germ_rigidity_of_local_constancy gen
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := LocalCoordinates.exists_common_field_of_definition (k := k) τ F h
  refine LocalCoordinates.prime_specialization_of_uniformizer eval_product_coeff_relation exists_subst_hom_preserving_constant gi adjoin_bound_of_polynomial_relation co n d p k E L J τ F h τ₀ F₀ h₀ hτ hF hh fg hd hp definable_formula_forall_of_reindex ho cont_diff_at_smul_fderiv_apply germ_rigidity_of_local_constancy fun D hD y => ?_
  refine kill D hD (fun α => ?_) (gen D hD).2 y
  rw [← ((exists_subst_hom_preserving_constant n L F).2.2.2.2.2.2.2.2.2 k D).1, (gen D hD).1]
  simp

end SmoothHypersurfaces_1
