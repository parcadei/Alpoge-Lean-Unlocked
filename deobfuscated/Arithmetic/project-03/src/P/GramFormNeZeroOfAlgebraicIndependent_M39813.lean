module
public import P.WittCoordinateRelations_M53833
import P.ExistsBoundAfterMatrixMap_M19511

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal

variable {F Ω : Type} [Field F] [Field Ω] [Algebra base_field F] [Algebra base_field Ω] {g : ℕ}

namespace independent_triple_valuation_descent_condition

theorem gram_form_eq_smul_one {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    gram_form_eq_quadratic_of_sum L ψ T = ψ • gram_form_eq_quadratic_of_sum L 1 T := by
  simp [gram_form_eq_quadratic_of_sum, smul_smul]

theorem gram_form_neg {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    gram_form_eq_quadratic_of_sum L (-ψ) T = -gram_form_eq_quadratic_of_sum L ψ T := by
  simp [gram_form_eq_quadratic_of_sum, neg_smul]

theorem valuation_compatible_of_locally_scaled {s : AbsoluteValueExtensionPoint} {w : Valuation Ω ℝ≥0} (h : LocallyScaledValuation s w) : valuation_compatible s w := by
  classical
  refine ⟨h.const, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨K, π, h₁, -, -, -, h₅⟩ := h.level {y}
  obtain ⟨n, hn⟩ := h₅ y (h₁ (by simp)) hy
  exact ⟨π ^ n, by rw [hn, map_zpow₀]⟩

theorem gram_form_ne_zero_of_algebraic_independent (hB : intermediate_valuation_restriction) {K : Type} [Field K] [Algebra base_field K] {n : ℕ} {ψ : K} {T : Fin n → K}
    (hT : AlgebraicIndependent base_field T) (hψ : ψ ≠ 0) : gram_form_eq_quadratic_of_sum base_field ψ T ≠ 0 := by
  rw [gram_form_eq_smul_one]
  exact smul_ne_zero hψ ((hB base_field K n T).2.1.1 hT)

theorem valuation_bound_of_gram_eq (hB : intermediate_valuation_restriction) {n : ℕ} {w : Valuation Ω ℝ≥0} {U V : Fin n → Ω} (hU : IntegralDifferentialBasis w U)
    (hV : ∀ i, w (V i) ≤ 1) {α β : Ω} (h : gram_form_eq_quadratic_of_sum base_field α V = gram_form_eq_quadratic_of_sum base_field β U ∨ gram_form_eq_quadratic_of_sum base_field α V = -gram_form_eq_quadratic_of_sum base_field β U)
    (hβ : β ≠ 0) (hw : w α = w β) : IntegralDifferentialBasis w V := by
  classical
  choose M hM₁ hM using fun i => hU.span (V i) (hV i)
  let A : Matrix (Fin n) (Fin n) Ω := M
  have dif_105 : ∀ φ : Ω, gram_form_eq_quadratic_of_sum base_field φ V = gram_form_eq_quadratic_of_sum base_field (φ * A.det) U := fun φ => (hB base_field Ω n U).1 φ V A fun i => hM i
  have uniq : ∀ ψ ψ' : Ω, gram_form_eq_quadratic_of_sum base_field ψ U = gram_form_eq_quadratic_of_sum base_field ψ' U → ψ = ψ' := fun ψ ψ' e => by
    obtain ⟨y, -, hy⟩ := ((hB base_field Ω n U).2.2 hU.basis).1 (gram_form_eq_quadratic_of_sum base_field ψ U)
    exact (hy ψ rfl).trans (hy ψ' e).symm
  have com_102 : w (α * A.det) = w β := by
    rcases h with h | h
    · rw [uniq _ _ ((dif_105 α).symm.trans h)]
    · rw [uniq _ _ (((dif_105 α).symm.trans h).trans (gram_form_neg β U).symm), Valuation.map_neg]
  have hα : w α ≠ 0 := by rw [hw]; exact (Valuation.ne_zero_iff w).2 hβ
  have h_le_7156 : w A.det = 1 := by
    apply mul_left_cancel₀ hα
    rw [mul_one, ← map_mul, com_102, hw]
  have h_ne_zero_1236 : A.det ≠ 0 := fun h₀ => by simp [h₀] at h_le_7156
  have hadj : ∀ i j, w (A.adjugate i j) ≤ 1 := by
    intro i j
    let A' : Matrix (Fin n) (Fin n) w.integer := fun i j => ⟨A i j, hM₁ i j⟩
    have hA : A = w.integer.subtype.mapMatrix A' := by ext i j; rfl
    rw [hA, ← RingHom.map_adjugate]
    exact (A'.adjugate i j).2
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) Ω, N = A.det⁻¹ • A.adjugate := ⟨_, rfl⟩
  have h_mem_1609 : N * A = 1 := by
    rw [hN, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h_ne_zero_1236, one_smul]
  have hN₁ : ∀ i j, w (N i j) ≤ 1 := fun i j => by
    rw [hN, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, h_le_7156, inv_one, one_mul]
    exact hadj i j
  have h_loc_16229 : ∀ j, KaehlerDifferential.D base_field Ω (U j) = ∑ k, N j k • KaehlerDifferential.D base_field Ω (V k) := by
    intro j
    simp_rw [hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ l, ∑ k, N j k * M k l = (N * A) j l := fun l => (Matrix.mul_apply ..).symm
    simp_rw [hc, h_mem_1609]
    simp [Matrix.one_apply]
  refine ⟨?_, hV, fun f hf => ?_⟩
  · refine ((hB base_field Ω n U).2.2 hU.basis).2.1 V ((hB base_field Ω n V).2.1.2 ?_)
    rw [dif_105 1, one_mul, gram_form_eq_smul_one]
    exact smul_ne_zero h_ne_zero_1236 ((hB base_field Ω n U).2.1.1 hU.basis.1)
  · obtain ⟨a, ha₁, ha⟩ := hU.span f hf
    refine ⟨fun k => ∑ j, a j * N j k, fun k => w.map_sum_le fun j _ => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha₁ j) (hN₁ j k)
    · rw [ha]
      simp_rw [h_loc_16229, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]

end independent_triple_valuation_descent_condition

public theorem paired_differential_wedge_formula (hP : product_evaluation_congr) (a b : F →ₐ[base_field] Ω) {φ ψ ψ' : F} {x T T' : Fin g → F}
    (hx : Dua_100 base_field x) (h : gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field ψ T) (h' : gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field ψ' T') :
    paired_differential_wedge a b φ x = gram_form_eq_quadratic_of_sum base_field (a ψ * b ψ') (Fin.append (a ∘ T) (b ∘ T')) := by
  let i : Bool → (F →ₐ[base_field] Ω) := fun j => bif j then b else a
  let e : Fin (g + g) ≃ Bool × Fin g := finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm
  have key := hP Bool (fun _ => F) Ω i g (g + g) e (fun _ => φ) (fun j => bif j then ψ' else ψ) (fun _ => x)
    (fun j => bif j then T' else T) (fun _ => hx) (fun j => by cases j <;> assumption)
  have vec : ∀ y y' : Fin g → F, (fun n => i (e n).1 ((bif (e n).1 then y' else y) (e n).2)) =
      Fin.append (a ∘ y) (b ∘ y') := by
    intro y y'
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n <;>
      simp only [e, i, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Fin.append_left, Fin.append_right] <;> simp
  calc paired_differential_wedge a b φ x = gram_form_eq_quadratic_of_sum base_field (∏ j : Bool, i j φ) fun n => i (e n).1 (x (e n).2) := by
        unfold paired_differential_wedge
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · simpa using (vec x x).symm
    _ = gram_form_eq_quadratic_of_sum base_field (∏ j : Bool, i j (bif j then ψ' else ψ)) fun n => i (e n).1 ((bif (e n).1 then T' else T) (e n).2) :=
        key
    _ = _ := by
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · exact vec T T'

public theorem matrix_valuation_ring_property : ring_condition := by
  intro K h_mem_1663 F Φ _ _ _ _ a b c s w g φ x t₁ t₂ hab hcb hx hφ h_loc_25190 hw hme_109 h₁ h₂
  have weak := independent_triple_valuation_descent_condition.valuation_compatible_of_locally_scaled hw
  obtain ⟨⟨T₁, ψ₁, c₁, e₁, v₁⟩, -⟩ := (K.stable_lift_of_double_jump F s (map_of_equiv_add_smul w a) g).2 _ _ h₁
  obtain ⟨⟨T₂, ψ₂, c₂, e₂, v₂⟩, -⟩ := (K.stable_lift_of_double_jump F s (map_of_equiv_add_smul w b) g).2 _ _ h₂
  subst v₁ v₂
  have triple_frame_value : IntegralDifferentialBasis w (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    (h_mem_1663 F F Φ a b s w weak g g T₁ T₂ hab hw c₁ c₂).1 hme_109
  have h_loc_404 : LocallyScaledValuation s (map_of_equiv_add_smul w c) := hw.exi_108 c
  obtain ⟨T₃, c₃⟩ : ∃ T₃ : Fin g → F, IntegralValuationFrame s (map_of_equiv_add_smul w c) T₃ := by
    letI : Algebra F Φ := (c : F →+* Φ).toAlgebra
    haveI : IsScalarTower base_field F Φ := IsScalarTower.of_algebraMap_eq fun r => (c.commutes r).symm
    obtain ⟨T', hT', hG⟩ := K.dual_intermediate_valuation_2 F Φ s w g (g + g) x _ hx triple_frame_value.basis (K.dual_valuation_property_1 Φ s w _ _ hw triple_frame_value)
    exact (K.stable_lift_of_double_jump F s (map_of_equiv_add_smul w c) g).1 T' h_loc_404 hT' hG
  obtain ⟨h_arg_8814, e₃, -⟩ := ((K.dual_intermediate_valuation_restriction base_field F g T₃).2.2 c₃.frame.basis).1 (gram_form_eq_quadratic_of_sum base_field φ x)
  refine ⟨map_of_equiv_add_smul w c h_arg_8814, ⟨h_loc_404, T₃, h_arg_8814, c₃.frame, e₃, rfl⟩, ?_⟩
  have monomial_unit : paired_differential_wedge a b φ x = gram_form_eq_quadratic_of_sum base_field (a ψ₁ * b ψ₂) (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    paired_differential_wedge_formula K.dual_finite_matrix_property a b hx e₁ e₂
  have coordinate_condition_comp : paired_differential_wedge c b φ x = gram_form_eq_quadratic_of_sum base_field (c h_arg_8814 * b ψ₂) (Fin.append (c ∘ T₃) (b ∘ T₂)) :=
    paired_differential_wedge_formula K.dual_finite_matrix_property c b hx e₃ e₂
  have integral : ∀ {d : F →ₐ[base_field] Φ} {T : Fin g → F}, IntegralDifferentialBasis (map_of_equiv_add_smul w d) T →
      ∀ i, w (Fin.append (d ∘ T) (b ∘ T₂) i) ≤ 1 := fun hT i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hT.mem k
    · rw [Fin.append_right]; exact c₂.frame.mem k
  have h_ne_zero_1185 : gram_form_eq_quadratic_of_sum base_field φ x ≠ 0 := independent_triple_valuation_descent_condition.gram_form_ne_zero_of_algebraic_independent K.dual_intermediate_valuation_restriction hx.1 hφ
  have hψ₁ : ψ₁ ≠ 0 := by rintro rfl; exact h_ne_zero_1185 (by rw [e₁]; simp [gram_form_eq_quadratic_of_sum])
  have hψ₂ : ψ₂ ≠ 0 := by rintro rfl; exact h_ne_zero_1185 (by rw [e₂]; simp [gram_form_eq_quadratic_of_sum])
  have pos₂ : 0 < w (b ψ₂) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ((map_ne_zero b).2 hψ₂))
  have h_loc_24314 := fun ω t => (K.stable_lift_of_double_jump Φ s w (g + g)).2 ω t
  have le₁ : w (a ψ₁ * b ψ₂) ≤ w (c h_arg_8814 * b ψ₂) := by
    have number_field_pair_height : top_form_bound s w (paired_differential_wedge a b φ x) (w (a ψ₁ * b ψ₂)) := ⟨hw, _, _, triple_frame_value, monomial_unit, rfl⟩
    rcases h_loc_25190 with h | h
    · exact (h_loc_24314 _ _ number_field_pair_height).2 _ _ (integral c₃.frame) (by rw [← h, coordinate_condition_comp])
    · have := (h_loc_24314 _ _ number_field_pair_height).2 _ (-(c h_arg_8814 * b ψ₂)) (integral c₃.frame)
        (by rw [independent_triple_valuation_descent_condition.gram_form_neg, ← coordinate_condition_comp, h, neg_neg])
      rwa [Valuation.map_neg] at this
  rw [map_mul, map_mul] at le₁
  have h_le_4901 : map_of_equiv_add_smul w a ψ₁ ≤ map_of_equiv_add_smul w c h_arg_8814 := le_of_mul_le_mul_right le₁ pos₂
  refine ⟨h_le_4901, fun hf => le_antisymm ?_ h_le_4901, fun heq => ?_⟩
  · have h_loc_11018 := (h_mem_1663 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).1 hf
    have h_ne_212 : top_form_bound s w (paired_differential_wedge c b φ x) (w (c h_arg_8814 * b ψ₂)) := ⟨hw, _, _, h_loc_11018, coordinate_condition_comp, rfl⟩
    have le₂ : w (c h_arg_8814 * b ψ₂) ≤ w (a ψ₁ * b ψ₂) := by
      rcases h_loc_25190 with h | h
      · exact (h_loc_24314 _ _ h_ne_212).2 _ _ (integral c₁.frame) (by rw [h, monomial_unit])
      · have := (h_loc_24314 _ _ h_ne_212).2 _ (-(a ψ₁ * b ψ₂)) (integral c₁.frame) (by rw [h, monomial_unit, independent_triple_valuation_descent_condition.gram_form_neg])
        rwa [Valuation.map_neg] at this
    rw [map_mul, map_mul] at le₂
    exact le_of_mul_le_mul_right le₂ pos₂
  · refine (h_mem_1663 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).2 (independent_triple_valuation_descent_condition.valuation_bound_of_gram_eq K.dual_intermediate_valuation_restriction triple_frame_value
      (integral c₃.frame) (by rw [← monomial_unit, ← coordinate_condition_comp]; exact h_loc_25190)
      (mul_ne_zero ((map_ne_zero a).2 hψ₁) ((map_ne_zero b).2 hψ₂)) ?_)
    rw [map_mul, map_mul]
    exact congrArg (· * w (b ψ₂)) heq

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
