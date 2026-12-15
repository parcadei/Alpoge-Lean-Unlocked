module
public import P.TwistedDerivative_M05115
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open Fintype (card)

namespace twisted_derivative_valuation_bounds

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bombieri_lang_height_conjecture_1.effective_form_bound_mono h hb, he⟩

theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  simp only [FieldValuedPoint.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem val_100 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  simp only [FieldValuedPoint.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [FieldValuedPoint.val, ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem map_inv_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, place_val_zero])
  have h1 : z.val a * z.val a⁻¹ = 1 := by rw [← residue_congr_mul z ha hi, mul_inv_cancel₀ ha0, val_100]
  exact eq_inv_of_mul_eq_one_right h1

end twisted_derivative_valuation_bounds

open twisted_derivative_valuation_bounds in
theorem number_field_absolute_value_bound_18 : archimedean_bound_of_global_valuation := by
  intro h_loc_9701 G hG _ h_arg_5218 h_exists_166 E g s γ _ c D τ₀ hc hs hD h_loc_6163 F _ z w hz hz₀
  have h_le_7478 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have hτ : card E.τ ≤ G g := hc.1.trans h_le_7478
  let S : Set E.K := {f | f ∈ gen c ∧ Alg_102 (G g) E.y f}
  have hfin : S.Finite := (h_arg_5218 E (G g) hτ).1.subset fun f hf => hf.2
  have : Fintype S := hfin.fintype
  have hle : G^[4] (G g) ≤ G^[12] g := by
    rw [← Function.iterate_succ_apply]
    exact hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have hmem : ∀ σ : Fin s → E.K, (∀ a, Alg_102 (G g) E.y (σ a)) →
      der_108 D σ ∈ z.A ∧ (der_108 D σ)⁻¹ ∈ z.A := by
    intro σ hσ
    have h := h_exists_166 E (G g) s D σ hτ (hs.trans h_le_7478) (fun a i => alg_111 h_le_7478 (hD a i)) hσ
    exact ⟨hz _ (alg_111 hle h.1), hz _ (alg_111 hle h.2)⟩
  let j : (Fin s → S) → F := fun σ => z.val (der_108 D (Subtype.val ∘ σ))
  let τ₁ : Fin s → S := fun a => ⟨τ₀ a, h_loc_6163 a⟩
  have hj : j ≠ 0 := fun h => hz₀ (congrFun h τ₁)
  obtain ⟨σ, h_le_6533, hσ⟩ := h_loc_9701 F S w s (fun f => z.val f.1) j hj
  refine ⟨Subtype.val ∘ σ, fun a => (σ a).2, fun h => h_le_6533 ?_, h_le_6533, ?_⟩
  · change z.val (der_108 D (Subtype.val ∘ σ)) = 0
    rw [h, place_val_zero]
  intro b f hf pairing_sub_left
  let f₁ : S := ⟨f, hf, pairing_sub_left⟩
  have h_loc_12675 : Function.update (Subtype.val ∘ σ) b f = Subtype.val ∘ Function.update σ b f₁ :=
    (Function.comp_update Subtype.val σ b f₁).symm
  have hm₁ := hmem (Subtype.val ∘ Function.update σ b f₁) fun a => (Function.update σ b f₁ a).2.2
  have hm₀ := hmem (Subtype.val ∘ σ) fun a => (σ a).2.2
  have com_102 : z.val (twisted_derivative D (Subtype.val ∘ σ) b f) = j (Function.update σ b f₁) * (j σ)⁻¹ := by
    rw [twisted_derivative, h_loc_12675, div_eq_mul_inv, residue_congr_mul z hm₁.1 hm₀.2, map_inv_of_mem z hm₀.1 hm₀.2 h_le_6533]
  have hpos : 0 < w (j σ) := w.pos h_le_6533
  rw [com_102, map_mul, map_inv₀, ← div_eq_mul_inv]
  exact ⟨(div_le_one hpos).2 (hσ b f₁).1, fun h1 h2 => (div_lt_one hpos).2 ((hσ b f₁).2 h1 h2)⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
