import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace intermediate_field_matrix_1

variable {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]

theorem exists_power_series_eval_hom (hD : CosetPolynomialFamily) (p m : ℕ) (τ : Fin p → K)
    (hτ : AlgebraicIndependent L τ) :
    ∃ ev : PluriForm_1 L K p m →ₗ[K] K, ∀ f, ev (exists_joint_modular_model L m τ f) = f := by
  obtain ⟨D, hD1⟩ := (hD L K p).1 τ hτ
  obtain ⟨ev, exi_115⟩ := (hD L K p).2.2 m D
  refine ⟨ev, fun f => ?_⟩
  have h1 : row_100 D τ = 1 := by
    have : (Matrix.of fun a i => D a (τ i)) = 1 := by
      ext a i
      simp [hD1, Matrix.one_apply]
    simp [row_100, this]
  simp [exists_joint_modular_model, map_smul, exi_115, h1]

theorem modular_model_inj (hD : CosetPolynomialFamily) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f g : K} : exists_joint_modular_model L m τ f = exists_joint_modular_model L m τ g ↔ f = g := by
  obtain ⟨ev, exi_115⟩ := exists_power_series_eval_hom hD p m τ hτ
  exact ⟨fun h => by simpa [exi_115] using congrArg ev h, fun h => h ▸ rfl⟩

theorem model_ne_zero_iff (hD : CosetPolynomialFamily) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f : K} : exists_joint_modular_model L m τ f ≠ 0 ↔ f ≠ 0 := by
  have h0 : (0 : PluriForm_1 L K p m) = exists_joint_modular_model L m τ 0 := by simp [exists_joint_modular_model]
  rw [h0, Ne, Ne, modular_model_inj hD hτ]

omit [CharZero L] in
theorem modular_model_smul {p m : ℕ} (τ : Fin p → K) (g f : K) :
    g • exists_joint_modular_model L m τ f = exists_joint_modular_model L m τ (g * f) := by
  simp [exists_joint_modular_model, smul_smul]

end intermediate_field_matrix_1

open intermediate_field_matrix_1 in
theorem intermediate_field_matrix_1 : field_height_condition_3 := by
  intro hD L K _ _ _ _ E p m τ f hτ
  have h_loc_21611 : AlgebraicIndependent L fun a => (τ a : K) :=
    hτ.map' (f := E.val) Subtype.val_injective
  constructor
  · rintro ⟨h0, g, hg, hgi⟩
    have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := (model_ne_zero_iff hD hτ).1 h0
    have hrel : ∀ i, f i.succ = g i * f 0 := fun i => by
      rw [← modular_model_inj hD hτ (m := m), ← modular_model_smul]; exact hgi i
    refine ⟨(model_ne_zero_iff hD h_loc_21611).2 (by simpa using eq_zero_of_rat_mul_integral), fun i => (g i : K),
      hg.map' (f := E.val) Subtype.val_injective, fun i => ?_⟩
    rw [modular_model_smul, modular_model_inj hD h_loc_21611, hrel i]
    simp
  · rintro ⟨h0, g, hg, hgi⟩
    have eq_zero_of_rat_mul_integral : (f 0 : K) ≠ 0 := (model_ne_zero_iff hD h_loc_21611).1 h0
    have h_loc_6604 : f 0 ≠ 0 := fun h => eq_zero_of_rat_mul_integral (by simp [h])
    have hrel : ∀ i, (f i.succ : K) = g i * f 0 := fun i => by
      rw [← modular_model_inj hD h_loc_21611 (m := m), ← modular_model_smul]; exact hgi i
    have hg' : (fun i => ((f i.succ / f 0 : E) : K)) = g := by
      funext i
      simp [hrel i, eq_zero_of_rat_mul_integral]
    refine ⟨(model_ne_zero_iff hD hτ).2 h_loc_6604, fun i => f i.succ / f 0, ?_, fun i => ?_⟩
    · apply AlgebraicIndependent.of_comp E.val
      have hc : (E.val ∘ fun i => f i.succ / f 0) = g := hg'
      rw [hc]; exact hg
    · rw [modular_model_smul, modular_model_inj hD hτ, div_mul_cancel₀ _ h_loc_6604]

end w_arith.ValuedFieldExtensions_1
