module
public import P.MatrixMeasureMulLe_M70751

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped NNReal ENNReal
open Module IntermediateField

attribute [local irreducible] archimedean_height weighted_local_height

variable {E F : Type} [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] {g : ℕ}

private theorem gram_form_eq_of_map_eq (h : gram_sum_zero_base_change) (j : E →ₐ[base_field] F) {φ ψ : E} {x T : Fin g → E} (b : Dua_100 base_field T)
    (e : gram_form_eq_quadratic_of_sum base_field (j φ) (j ∘ x) = gram_form_eq_quadratic_of_sum base_field (j ψ) (j ∘ T)) : gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field ψ T := by
  have := (h base_field E base_field F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).2
    (Algebra.IsAlgebraic.of_finite base_field base_field) ⟨T, b⟩ (by simpa [gram_form_eq_quadratic_of_sum, add_neg_eq_zero] using e)
  simpa [gram_form_eq_quadratic_of_sum, add_neg_eq_zero] using this

private theorem finite_dimensional_of_dual_tangent [Algebra E F] [IsScalarTower base_field E F] {x : Fin g → E}
    (h : Dua_100 base_field (algebraMap E F ∘ x)) : FiniteDimensional E F := by
  let j := IsScalarTower.toAlgHom base_field E F
  have le : adjoin base_field (Set.range (algebraMap E F ∘ x)) ≤ j.fieldRange :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := h.2
  let _ := (inclusion le).toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := adjoin base_field (Set.range (algebraMap E F ∘ x))) (S := j.fieldRange)
    (A := F) fun _ => rfl
  have : FiniteDimensional j.fieldRange F := .right (adjoin base_field (Set.range (algebraMap E F ∘ x))) _ _
  exact Module.Finite.of_equiv_equiv (A₁ := j.fieldRange) (B₁ := F) (AlgEquiv.ofInjectiveField j).symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun y => congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply y))

private theorem dual_tangent_height_embedding (hA : dual_tangent_base_change) (j : E →ₐ[base_field] F) {y : Fin g → E} (hy : Dua_100 base_field (j ∘ y)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ φ (x : Fin g → E), Dua_100 base_field x → φ ≠ 0 → Dua_100 base_field (j ∘ x) ∧
      ∀ σ : base_field →+* ℂ, archimedean_height σ (j φ) (j ∘ x) = n * archimedean_height σ φ x := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := base_field) (S := E) (A := F) fun c => (j.commutes c).symm
  have := finite_dimensional_of_dual_tangent (E := E) (F := F) hy
  exact ⟨finrank E F, finrank_pos.ne', fun φ x => hA E F g φ x this⟩

private theorem dual_tangent_descends (j : E →ₐ[base_field] F) {y : Fin g → E} (h : Dua_100 base_field (j ∘ y)) : Dua_100 base_field y := by
  refine ⟨.of_comp j h.1, ?_⟩
  have := h.2
  have e : (adjoin base_field (Set.range y)).map j = adjoin base_field (Set.range (j ∘ y)) := by
    rw [adjoin_map, Set.range_comp]
  let k := ((adjoin base_field (Set.range y)).equivMap j).trans (equivOfEq e)
  let _ := ((j : E →+* F).comp (algebraMap (adjoin base_field (Set.range y)) E)).toAlgebra
  have : FiniteDimensional (adjoin base_field (Set.range y)) F := Module.Finite.of_equiv_equiv k.symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun z => congrArg Subtype.val (k.apply_symm_apply z))
  exact .of_injective (⟨(j : E →+* F), fun _ => rfl⟩ : E →ₐ[adjoin base_field (Set.range y)] F).toLinearMap j.injective

public theorem field_reduction_criterion : core_condition_aleph := by
  intro hB hM _ hA hC E F _ _ _ _ a j g φ₀ x₀ ⟨⟨b₀, z₀, r₀⟩, c₀, h⟩
  have b₂ : Dua_100 base_field (j ∘ a ∘ x₀) := ((hB base_field E g x₀).2.2 b₀).2.1 _
    ((b₀.1.map' a.injective).map' j.injective)
  have b₁ := dual_tangent_descends j b₂
  obtain ⟨n, n₀, hn⟩ := dual_tangent_height_embedding hA j b₂
  obtain ⟨k, k₀, hk⟩ := dual_tangent_height_embedding hA a b₁
  have up : ∀ {m : ℕ} {t : ℝ≥0∞}, m ≠ 0 → 0 < t ∧ t < ⊤ → 0 < m * t ∧ m * t < ⊤ := fun m₀ ht =>
    ⟨ENNReal.mul_pos (Nat.cast_ne_zero.2 m₀) ht.1.ne', ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ht.2⟩
  have reg : ∀ {φ} {x : Fin g → F}, plane_parametrization_condition φ x → plane_parametrization_condition (j φ) (j ∘ x) := fun ⟨b, z, r⟩ =>
    ⟨(hn _ _ b z).1, by simpa using z, fun σ => by rw [(hn _ _ b z).2]; exact up n₀ (r σ)⟩
  have r₁ : plane_parametrization_condition (a φ₀) (a ∘ x₀) :=
    ⟨b₁, by simpa using z₀, fun σ => by rw [(hk _ _ b₀ z₀).2]; exact up k₀ (r₀ σ)⟩
  obtain ⟨d, hd⟩ := (h _ _).1 (reg r₁)
  have scale (c : base_field) : gram_form_eq_quadratic_of_sum base_field (j (algebraMap base_field F c * a φ₀)) (j ∘ a ∘ x₀) =
      gram_form_eq_quadratic_of_sum base_field (algebraMap base_field E (c * d) * φ₀) x₀ := by
    simp only [gram_form_eq_quadratic_of_sum, map_mul, mul_smul, j.commutes] at hd ⊢
    rw [hd]
  refine ⟨r₁, hC.1 E F a g φ₀ x₀ _ _ 1 c₀ (by rw [map_one, one_mul]), fun φ x => ⟨fun r => ?_, fun c b z e σ => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (h _ _).1 (reg r)
    have d₀ : d ≠ 0 := fun q => (reg r₁).2.1 ((((hB base_field E g _).2.2 b₂).1 _).unique rfl (by rw [hd, q]; simp [gram_form_eq_quadratic_of_sum]))
    exact ⟨c / d, gram_form_eq_of_map_eq hM j b₁ (by rw [scale, div_mul_cancel₀ _ d₀, hc])⟩
  · have e₁ := (h _ _).2 _ (hn _ _ b z).1 (by simpa using z) ((hM.eq j e).trans (scale c)) σ
    have e₂ := (h _ _).2 _ b₂ (reg r₁).2.1 hd σ
    rw [(hn _ _ b₁ r₁.2.1).2] at e₂
    rw [(hn _ _ b z).2, map_mul, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc, ← e₂, mul_left_comm] at e₁
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 n₀) (ENNReal.natCast_ne_top n)).1 e₁

end w_arith.AbelianHeights_1.Dual
