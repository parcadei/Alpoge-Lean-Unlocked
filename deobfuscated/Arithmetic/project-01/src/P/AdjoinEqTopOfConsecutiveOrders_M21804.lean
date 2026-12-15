module
public import P.WittCoordinateRelations_M53833

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual

namespace fraction_generator_specialization_condition

variable {F Φ Ω : Type} [Field F] [Algebra base_field F] [Field Φ] [Algebra base_field Φ] [Field Ω] [Algebra base_field Ω] {g : ℕ}

theorem homogenize_mul_1 {K : Type} [Field K] [Algebra base_field K] {n : ℕ} (u ψ : K) (y : Fin n → K) :
    gram_form_eq_quadratic_of_sum base_field (u * ψ) y = u • gram_form_eq_quadratic_of_sum base_field ψ y :=
  mul_smul _ _ _

theorem gram_form_ne_zero_of_algebraic_independent (hB : intermediate_valuation_restriction) {K : Type} [Field K] [Algebra base_field K] {n : ℕ} {ψ : K} {y : Fin n → K}
    (hy : AlgebraicIndependent base_field y) (hψ : ψ ≠ 0) : gram_form_eq_quadratic_of_sum base_field ψ y ≠ 0 := by
  rw [← mul_one ψ, homogenize_mul_1]
  exact smul_ne_zero hψ ((hB base_field K n y).2.1.1 hy)

theorem base_change_of_compatible_maps (hM : gram_sum_zero_base_change) (l : Φ →ₐ[base_field] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ}
    (h : gram_form_eq_quadratic_of_sum base_field ψ₁ y₁ = gram_form_eq_quadratic_of_sum base_field ψ₂ y₂) : gram_form_eq_quadratic_of_sum base_field (l ψ₁) (l ∘ y₁) = gram_form_eq_quadratic_of_sum base_field (l ψ₂) (l ∘ y₂) := by
  have h0 : ∑ j, gram_form_eq_quadratic_of_sum base_field ((![ψ₁, -ψ₂] : Fin 2 → Φ) j) ((![y₁, y₂] : Fin 2 → Fin n → Φ) j) = 0 := by
    rw [Fin.sum_univ_two]
    change gram_form_eq_quadratic_of_sum base_field ψ₁ y₁ + gram_form_eq_quadratic_of_sum base_field (-ψ₂) y₂ = 0
    rw [h]
    unfold gram_form_eq_quadratic_of_sum
    rw [neg_smul, add_neg_cancel]
  have := (hM base_field Φ base_field Ω (RingHom.id base_field) (l : Φ →+* Ω) n 2 ![ψ₁, -ψ₂] ![y₁, y₂]
    (RingHom.ext fun c => by simp)).1 h0
  rw [Fin.sum_univ_two] at this
  change gram_form_eq_quadratic_of_sum base_field (l ψ₁) (l ∘ y₁) + gram_form_eq_quadratic_of_sum base_field (l (-ψ₂)) (l ∘ y₂) = 0 at this
  unfold gram_form_eq_quadratic_of_sum at this ⊢
  rwa [map_neg, neg_smul, add_neg_eq_zero] at this

theorem gram_form_scalar_extension_1 (hM : gram_sum_zero_base_change) (l : Φ →ₐ[base_field] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ} (c : base_field)
    (h : gram_form_eq_quadratic_of_sum base_field ψ₁ y₁ = gram_form_eq_quadratic_of_sum base_field (algebraMap base_field Φ c * ψ₂) y₂) :
    gram_form_eq_quadratic_of_sum base_field (l ψ₁) (l ∘ y₁) = algebraMap base_field Ω c • gram_form_eq_quadratic_of_sum base_field (l ψ₂) (l ∘ y₂) := by
  rw [base_change_of_compatible_maps hM l h, map_mul, AlgHom.commutes, homogenize_mul_1]

theorem map_paired_form (l : Φ →ₐ[base_field] Ω) (a b : F →ₐ[base_field] Φ) (φ : F) (x : Fin g → F) :
    paired_differential_wedge (l.comp a) (l.comp b) φ x = gram_form_eq_quadratic_of_sum base_field (l (a φ * b φ)) (l ∘ Fin.append (a ∘ x) (b ∘ x)) := by
  have e : l ∘ Fin.append (a ∘ x) (b ∘ x) = Fin.append ((l.comp a) ∘ x) ((l.comp b) ∘ x) := by
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n
    · simp only [Function.comp_apply, Fin.append_left]; rfl
    · simp only [Function.comp_apply, Fin.append_right]; rfl
  rw [e, map_mul]
  rfl

def unit_torsion_equiv (g : ℕ) : Fin (g + g) ≃ Bool × Fin g :=
  finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm

theorem torsion_equiv_append_comp (a b : F →ₐ[base_field] Φ) (u v : Fin g → F) :
    (fun n => (cond (unit_torsion_equiv g n).1 b a) (cond (unit_torsion_equiv g n).1 v u (unit_torsion_equiv g n).2)) =
      Fin.append (a ∘ u) (b ∘ v) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [unit_torsion_equiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [unit_torsion_equiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem paired_coordinates_eq_append (a b : F →ₐ[base_field] Φ) (x : Fin g → F) :
    (fun n => (cond (unit_torsion_equiv g n).1 b a) (x (unit_torsion_equiv g n).2)) = Fin.append (a ∘ x) (b ∘ x) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [unit_torsion_equiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [unit_torsion_equiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem compatible_field_embeddings_comp {a : F →ₐ[base_field] Φ} {b : F →ₐ[base_field] Φ} (ι : F →ₐ[base_field] F) (h : compatible_field_embeddings a b) :
    compatible_field_embeddings (a.comp ι) b := fun n y hy =>
  h n (ι ∘ y) (hy.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))

theorem linear_independent_of_algebraic_independent {a b : F →ₐ[base_field] Φ} (h : compatible_field_embeddings a b) {n : ℕ} {y : Fin n → F}
    (hy : LinearIndependent base_field y) :
    LinearIndependent (IntermediateField.adjoin base_field (Set.range b)) (a ∘ y) := by
  letI := (b : F →+* Φ).toAlgebra
  have h' := h n y hy
  rw [Fintype.linearIndependent_iff] at h' ⊢
  intro c hc i
  have hle : IntermediateField.adjoin base_field (Set.range b) ≤ b.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
  choose f hf using fun j => AlgHom.mem_fieldRange.1 (hle (c j).2)
  have eq_zero_of_rat_mul_integral := h' f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf] using hc)
  have hi := congrArg b (eq_zero_of_rat_mul_integral i)
  rw [map_zero, hf i] at hi
  exact Subtype.ext hi

theorem theta_differentiability_estimate (hPL : valuation_extension_hypothesis_4) {a b : F →ₐ[base_field] Φ} (h : independent_embeddings a b) :
    independent_embedding_ranges (E := fun _ : Bool => F) fun j => cond j b a := by
  have hd : compatible_field_embeddings a b := (((hPL F F).2 Φ a b).2.1.1 h).1
  have hd' : compatible_field_embeddings b a := ((hPL F F).2 Φ a b).1 hd
  intro j n y hy
  dsimp only
  cases j
  · have e : (⋃ (j' : Bool) (_ : j' ≠ false), Set.range ⇑(cond j' b a)) = Set.range b := by ext; simp
    rw [e]
    exact linear_independent_of_algebraic_independent hd hy
  · have e : (⋃ (j' : Bool) (_ : j' ≠ true), Set.range ⇑(cond j' b a)) = Set.range a := by ext; simp
    rw [e]
    exact linear_independent_of_algebraic_independent hd' hy

theorem adjoin_eq_top_of_consecutive_orders (hPL : valuation_extension_hypothesis_4) {a b : F →ₐ[base_field] Φ} (h : independent_embeddings a b) :
    IntermediateField.adjoin base_field (⋃ j : Bool, Set.range ⇑(cond j b a)) = ⊤ := by
  have e : (⋃ j : Bool, Set.range ⇑(cond j b a)) = Set.range a ∪ Set.range b := by
    ext; simp [Bool.exists_bool]
  rw [e]
  exact (((hPL F F).2 Φ a b).2.1.1 h).2

theorem plane_parametrization_mul (hb : number_field_point_condition) (ha : archimedean_height_product_formula) (hPL : valuation_extension_hypothesis_4) {a b : F →ₐ[base_field] Φ}
    (h : independent_embeddings a b) {φ : F} {x : Fin g → F} (hr : plane_parametrization_condition φ x) :
    plane_parametrization_condition (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x)) := by
  obtain ⟨hx, hφ, hσ⟩ := hr
  have hB : Dua_100 base_field (fun n => (cond (unit_torsion_equiv g n).1 b a) (x (unit_torsion_equiv g n).2)) :=
    hb Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (unit_torsion_equiv g) (fun _ => φ) (fun _ => x)
      (theta_differentiability_estimate hPL h) (adjoin_eq_top_of_consecutive_orders hPL h) (fun _ => hx) (fun _ => hφ)
  have hA : ∀ σ : base_field →+* ℂ, (∀ _ : Bool, archimedean_height σ φ x < ⊤) →
      archimedean_height σ (∏ j : Bool, (cond j b a) φ) (fun n => (cond (unit_torsion_equiv g n).1 b a) (x (unit_torsion_equiv g n).2)) =
        ∏ _j : Bool, archimedean_height σ φ x :=
    ha Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (unit_torsion_equiv g) (fun _ => φ) (fun _ => x)
      (theta_differentiability_estimate hPL h) (adjoin_eq_top_of_consecutive_orders hPL h) (fun _ => hx) (fun _ => hφ)
  rw [paired_coordinates_eq_append] at hB hA
  have e : a φ * b φ = ∏ j : Bool, (cond j b a) φ := by simp [Fintype.prod_bool, mul_comm]
  refine ⟨hB, mul_ne_zero ((map_ne_zero a).2 hφ) ((map_ne_zero b).2 hφ), fun σ => ?_⟩
  rw [e, hA σ fun _ => (hσ σ).2, Fintype.prod_bool]
  exact ⟨ENNReal.mul_pos (hσ σ).1.ne' (hσ σ).1.ne', ENNReal.mul_lt_top (hσ σ).2 (hσ σ).2⟩

theorem paired_differential_wedge_comp (h_loc_4848 : product_evaluation_congr) {φ : F} {x : Fin g → F} (hx : Dua_100 base_field x) (hφ : φ ≠ 0)
    {ι : F →ₐ[base_field] F} {k : F} (hk : gram_form_eq_quadratic_of_sum base_field (ι φ) (ι ∘ x) = gram_form_eq_quadratic_of_sum base_field k x) (α β : F →ₐ[base_field] Φ) :
    paired_differential_wedge α (β.comp ι) φ x = β (k / φ) • paired_differential_wedge α β φ x := by
  have hP : gram_form_eq_quadratic_of_sum base_field (∏ j : Bool, (cond j β α) (cond j k φ))
      (fun n => (cond (unit_torsion_equiv g n).1 β α) (x (unit_torsion_equiv g n).2)) =
      gram_form_eq_quadratic_of_sum base_field (∏ j : Bool, (cond j β α) (cond j (ι φ) φ))
        (fun n => (cond (unit_torsion_equiv g n).1 β α) (cond (unit_torsion_equiv g n).1 (ι ∘ x) x (unit_torsion_equiv g n).2)) :=
    h_loc_4848 Bool (fun _ => F) Φ (fun j => cond j β α) g (g + g) (unit_torsion_equiv g) (fun j => cond j k φ)
      (fun j => cond j (ι φ) φ) (fun _ => x) (fun j => cond j (ι ∘ x) x) (fun _ => hx)
      (fun j => by cases j; exacts [rfl, hk.symm])
  rw [paired_coordinates_eq_append, torsion_equiv_append_comp] at hP
  simp only [Fintype.prod_bool, cond_true, cond_false] at hP
  have hβ : β k = β (k / φ) * β φ := by rw [← map_mul, div_mul_cancel₀ k hφ]
  change gram_form_eq_quadratic_of_sum base_field (α φ * β (ι φ)) (Fin.append (α ∘ x) (β ∘ (ι ∘ x))) = _
  rw [mul_comm, ← hP, hβ, paired_differential_wedge, ← homogenize_mul_1]
  congr 1
  ring

end fraction_generator_specialization_condition

open fraction_generator_specialization_condition in
public theorem linear_independence_ring_criterion : witt_coordinate_ring_condition := by
  intro hF hPL hT F _ _ G s g φ x Φ _ _ i₁ i₂ φ' x' hr height_bound_prod hS
  have hx : Dua_100 base_field x := hr.1
  have hφ : φ ≠ 0 := hr.2.1
  have hB := hF.dual_intermediate_valuation_restriction
  have hM := hF.dual_valued_subfield_condition
  obtain ⟨τ, -, hμ, h_arg_13182⟩ := hT F G s g x F Φ i₁ i₂ (AlgHom.id base_field F) hx height_bound_prod
  rw [AlgHom.comp_id] at h_arg_13182
  generalize (τ : Φ →ₐ[base_field] Φ).comp i₁ = μ at hμ h_arg_13182
  have R₁ := plane_parametrization_mul hF.dual_integrality_1 hF.dual_finite_measure hPL height_bound_prod hr
  have R₂ := plane_parametrization_mul hF.dual_integrality_1 hF.dual_finite_measure hPL hμ hr
  obtain ⟨c₁, hc₁⟩ := (hS.2.2 _ _).1 R₁
  obtain ⟨c₂, hc₂⟩ := (hS.2.2 _ _).1 R₂
  have P₁ : gram_form_eq_quadratic_of_sum base_field (i₁ φ * i₂ φ) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) ≠ 0 := gram_form_ne_zero_of_algebraic_independent hB R₁.1.1 R₁.2.1
  have h_ne_zero_390 : c₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, ← zero_mul (0 : Φ), homogenize_mul_1 (0 : Φ), zero_smul] at hc₁
    exact P₁ hc₁
  have h_loc_13184 : gram_form_eq_quadratic_of_sum base_field (μ φ * i₂ φ) (Fin.append (μ ∘ x) (i₂ ∘ x)) =
      gram_form_eq_quadratic_of_sum base_field (algebraMap base_field Φ (c₂ / c₁) * (i₁ φ * i₂ φ)) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) := by
    rw [hc₂, homogenize_mul_1 (algebraMap base_field Φ c₂), homogenize_mul_1 (algebraMap base_field Φ (c₂ / c₁)), hc₁,
      homogenize_mul_1 (algebraMap base_field Φ c₁), smul_smul, ← map_mul, div_mul_cancel₀ c₂ h_ne_zero_390]
  have carry : ∀ {Ω : Type} [Field Ω] [Algebra base_field Ω] (a b c : F →ₐ[base_field] Ω), compatible_field_embeddings a b →
      G.pt c = G.pt a + G.pt b → paired_differential_wedge c b φ x = algebraMap base_field Ω (c₂ / c₁) • paired_differential_wedge a b φ x := by
    intro Ω _ _ a b c hd hc
    obtain ⟨l, rfl, rfl⟩ := ((hPL F F).2 Ω a b).2.2 Φ i₁ i₂ height_bound_prod hd
    have nonvanishing_on_closed_ball_of_frequently : c = l.comp μ := G.injective _ _ (by
      rw [hc, ← G.map_pt l i₁, ← G.map_pt l i₂, ← G.map_pt l μ, h_arg_13182, map_add])
    subst nonvanishing_on_closed_ball_of_frequently
    rw [map_paired_form l μ i₂ φ x, map_paired_form l i₁ i₂ φ x]
    exact gram_form_scalar_extension_1 hM l _ h_loc_13184
  obtain ⟨ι, hι⟩ := G.neg
  obtain ⟨k, hk, -⟩ := ((hB base_field F g x).2.2 hx).1 (gram_form_eq_quadratic_of_sum base_field (ι φ) (ι ∘ x))
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    rw [← zero_mul (0 : F), homogenize_mul_1 (0 : F), zero_smul] at hk
    exact gram_form_ne_zero_of_algebraic_independent hB (hx.1.map' (ι : F →+* F).injective) ((map_ne_zero ι).2 hφ) hk
  have h_loc_511 : compatible_field_embeddings μ i₂ := (((hPL F F).2 Φ μ i₂).2.1.1 hμ).1
  have hd' : compatible_field_embeddings μ (i₂.comp ι) :=
    ((hPL F F).2 Φ (i₂.comp ι) μ).1 (compatible_field_embeddings_comp ι (((hPL F F).2 Φ μ i₂).1 h_loc_511))
  have h_loc_14615 : G.pt i₁ = G.pt μ + G.pt (i₂.comp ι) := by
    rw [h_arg_13182, ← G.map_pt i₂ ι, hι, map_neg, G.map_pt i₂ (AlgHom.id base_field F), AlgHom.comp_id, add_neg_cancel_right]
  have K := carry μ (i₂.comp ι) i₁ hd' h_loc_14615
  rw [paired_differential_wedge_comp hF.dual_finite_matrix_property hx hφ hk i₁ i₂, paired_differential_wedge_comp hF.dual_finite_matrix_property hx hφ hk μ i₂]
    at K
  have key₁ : paired_differential_wedge μ i₂ φ x = algebraMap base_field Φ (c₂ / c₁) • paired_differential_wedge i₁ i₂ φ x :=
    h_loc_13184.trans (homogenize_mul_1 _ _ _)
  rw [key₁, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at K
  have hu : i₂ (k / φ) ≠ 0 := (map_ne_zero i₂).2 (div_ne_zero matrix_comparison_of_local_data hφ)
  have hε : c₂ / c₁ * (c₂ / c₁) = 1 := by
    have h0 := (smul_eq_zero.1 K).resolve_right P₁
    have h1 : i₂ (k / φ) * (1 - algebraMap base_field Φ (c₂ / c₁ * (c₂ / c₁))) = 0 := by
      rw [map_mul, ← h0]; ring
    have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu)
    exact (algebraMap base_field Φ).injective (by rw [← h2, map_one])
  refine ⟨hx, hφ, ?_⟩
  intro Ω _ _ a b c hab hc
  show paired_differential_wedge c b φ x = paired_differential_wedge a b φ x ∨ paired_differential_wedge c b φ x = -paired_differential_wedge a b φ x
  rw [carry a b c (((hPL F F).2 Ω a b).2.1.1 hab).1 hc]
  rcases mul_self_eq_one_iff.1 hε with h | h
  · left; rw [h, map_one, one_smul]
  · right; rw [h, map_neg, map_one, neg_one_smul]

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
