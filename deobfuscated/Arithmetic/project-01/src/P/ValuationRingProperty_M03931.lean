module
public import P.WittCoordinateRelations_M53833

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal

public theorem valuation_ring_property : ring_hypothesis_1 := by
  intro K hP hR _ hne_107 hE hC hT hM hW hS hG F _ _ G s g φ x ν m η t inv fin m₀ hν fix hη
  have exists_chart_for_parameter_fiber : ∀ {v : Valuation F ℝ≥0} {t}, top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t → valuation_extension_compatible_1 s g v := fun h =>
    ((K.stable_lift_of_double_jump F s _ g).2 _ _ h).1.imp fun _ h => h.elim fun _ h => h.1
  have uniq : ∀ {v : Valuation F ℝ≥0} {t t'}, top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t → top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t' →
      t ≤ t' := fun h ⟨_, T, ψ, hT, e, e'⟩ => e' ▸ ((K.stable_lift_of_double_jump F s _ g).2 _ _ h).2 T ψ hT.mem e
  refine iSup₂_le fun v' t' => iSup_le fun h' => ENNReal.coe_le_coe.2 ?_
  obtain ⟨𝒞, N, c₁, c₂, norm, ⟨z, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, max⟩, closed⟩ := hM F G s g φ x η v' inv fin (exists_chart_for_parameter_fiber hη) (exists_chart_for_parameter_fiber h')
  have symm : ∀ {Φ : Type} [Field Φ] [Algebra base_field Φ] {a b : F →ₐ[base_field] Φ}, independent_embeddings a b → independent_embeddings b a := fun h => by
    obtain ⟨d, e⟩ := ((hP F F).2 _ _ _).2.1.1 h
    exact ((hP F F).2 _ _ _).2.1.2 ⟨((hP F F).2 _ _ _).1 d, by rwa [Set.union_comm]⟩
  have conv : G.triple_map_condition fun _ _ _ a b c => ∀ w, LocallyScaledValuation s w → IndependentTriple s w a b → map_of_equiv_add_smul w a ∈ 𝒞 → map_of_equiv_add_smul w b ∈ 𝒞 →
      N (map_of_equiv_add_smul w a) ≤ N (map_of_equiv_add_smul w c) ∧ (IndependentTriple s w c b ↔ N (map_of_equiv_add_smul w c) = N (map_of_equiv_add_smul w a)) := by
    intro Φ _ _ a b c p e w hw f ha hb
    obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Φ a b (AlgHom.id _ _) inv.1 p
    rw [G.injective _ c (e'.trans e.symm)] at p'
    obtain ⟨t₃, n₃, h₃⟩ := hC F Φ a b c s w g φ x _ _ p p' inv.1 inv.2.1 (inv.2.2 Φ a b c p e) hw f (norm _ ha) (norm _ hb)
    have n := norm _ (closed Φ a b c p e w hw f ha hb)
    rwa [le_antisymm (uniq n₃ n) (uniq n n₃)] at h₃
  have swap : G.triple_map_condition fun _ _ _ a b c => ∀ w, LocallyScaledValuation s w → IndependentTriple s w a b → map_of_equiv_add_smul w a ∈ 𝒞 → map_of_equiv_add_smul w b = z →
      N z ≤ N (map_of_equiv_add_smul w c) ∧ IndependentTriple s w c a := by
    intro Φ _ _ a b c p e w hw f ha hb
    have := conv Φ b a c (symm p) (e.trans (add_comm _ _)) w hw (‹independent_triple_embedding_compatibility› F F Φ a b s w ((hR Φ s w).1 hw) f).1
      (hb ▸ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) ha
    rw [hb] at this
    exact ⟨this.1, this.2.2 (le_antisymm (max _ (closed Φ a b c p e w hw f ha (hb ▸ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero))) this.1)⟩
  obtain ⟨Φ, _, _, a, b, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨c, e, -⟩ := G.add a b (((hP F F).2 _ _ _).2.1.1 p).1
  obtain ⟨w, weak, weight_add, exists_diagonalizing_matrix, f⟩ := hE F F Φ a b s g η z p (exists_chart_for_parameter_fiber hη) ((hR F s z).1 (norm z prime_dvd_of_deriv_eq_zero_of_residue_eq_zero).1)
  have hw : LocallyScaledValuation s w := (hne_107 F F Φ a b s w weak g p (weight_add ▸ exists_chart_for_parameter_fiber hη) f).2 (exists_diagonalizing_matrix ▸ (norm z prime_dvd_of_deriv_eq_zero_of_residue_eq_zero).1)
  have cc := closed Φ a b c p e w hw f (weight_add ▸ c₁) (exists_diagonalizing_matrix ▸ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero)
  have free : IndependentTriple s w c b := by
    by_contra no
    obtain ⟨Ω, _, _, w₀, l, l', h_arg_5716, e₁, e₂, antilinear_part_eq, mab_100, y, hy⟩ :=
      hW F Φ a b c s w g p weak f (weight_add ▸ exists_chart_for_parameter_fiber hη) (exists_chart_for_parameter_fiber (norm _ cc)) no
    have al : ∀ (k : Φ →ₐ[base_field] Ω) (d : F →ₐ[base_field] Φ), map_of_equiv_add_smul w₀ k = w → map_of_equiv_add_smul w₀ (k.comp d) = map_of_equiv_add_smul w d :=
      fun k d h => h ▸ rfl
    have small := hS F G s g Ω w₀ (l.comp c) (l'.comp c) z h_arg_5716 ((al _ _ e₂).trans (al _ _ e₁).symm)
      (al _ c e₁ ▸ exists_chart_for_parameter_fiber (norm _ cc)) (exists_chart_for_parameter_fiber (norm z prime_dvd_of_deriv_eq_zero_of_residue_eq_zero)) (fun y h => mab_100 y (e₁ ▸ h)) fun Ψ _ _ a' b' c' p' e' u hu f' ha hb =>
        have coeff_add_2 : map_of_equiv_add_smul u a' ∈ 𝒞 := by rwa [ha, al _ c e₁]
        ⟨(swap Ψ a' b' c' p' e' u hu f' coeff_add_2 hb).2, exists_chart_for_parameter_fiber (norm _ (closed Ψ a' b' c' p' e' u hu f' coeff_add_2 (hb ▸ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero)))⟩
    rw [← G.map_pt, ← G.map_pt, e, map_add, map_add, G.map_pt, G.map_pt, G.map_pt, G.map_pt, antilinear_part_eq,
      add_sub_add_right_eq_sub] at small
    exact hG F G s g Ω w₀ (l.comp a) (l'.comp a) ν m η m₀ hν fix (exists_chart_for_parameter_fiber hη) ((al _ _ e₁).trans weight_add)
      ((al _ _ e₂).trans weight_add) small y hy
  have eq := (conv Φ a b c p e w hw f (weight_add ▸ c₁) (exists_diagonalizing_matrix ▸ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero)).2.1 free
  rw [weight_add] at eq
  exact (uniq h' (norm _ c₂)).trans ((max _ c₂).trans (((swap Φ a b c p e w hw f (weight_add ▸ c₁) exists_diagonalizing_matrix).1.trans eq.le).trans
    (uniq (norm _ c₁) hη)))

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
