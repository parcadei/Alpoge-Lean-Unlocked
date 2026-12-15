module
public import P.NumberFieldDifferentialCondition_M52630

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

private theorem evaluation_field_eq_bot {M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 0 M) L →ₐ[L] F)
    (h0 : ρ (X (standard_derivation_conditions hM)) ≠ 0) : evaluation_field hM ρ = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [evaluation_field, IntermediateField.adjoin_le_iff]
  rintro _ ⟨c, rfl⟩
  change ρ (X c) / ρ (X (standard_derivation_conditions hM)) ∈ ((⊥ : IntermediateField L F) : Set F)
  rw [Subsingleton.elim c (standard_derivation_conditions hM), div_self h0]
  exact one_mem _

private theorem evaluation_algebra_map_surjective {M : ℕ} (hM : 0 < M) {L : Type}
    [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 0 M) L →ₐ[L] F) (h0 : ρ (X (standard_derivation_conditions hM)) ≠ 0) :
    Function.Surjective (algebraMap L (evaluation_field hM ρ)) := by
  intro k
  have hk : (k : F) ∈ (⊥ : IntermediateField L F) :=
    evaluation_field_eq_bot hM ρ h0 ▸ k.2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hk
  exact ⟨a, Subtype.ext ha⟩

private def affine_model_of_surjective_algebra_map {L K : Type} [Field L] [Field K] [Algebra L K]
    (h : Function.Surjective (algebraMap L K)) : AffineFunctionFieldModel L K 0 where
  ring := ⊤
  algebra_map_compatibility := by
    have htop : (⊤ : Subalgebra L K) = ⊥ :=
      eq_bot_iff.mpr fun x _ => Algebra.mem_bot.mpr (h x)
    rw [htop]
    exact Subalgebra.fg_bot
  isFractionRing := by
    have : FaithfulSMul (⊤ : Subalgebra L K) K :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    exact IsFractionRing.of_field _ _ fun z => ⟨⟨z, Algebra.mem_top⟩, 1, by simp⟩
  coord := Fin.elim0
  isTranscendenceBasis := by
    have : Algebra.IsAlgebraic L K := ⟨fun x => by
      obtain ⟨a, rfl⟩ := h x
      exact isAlgebraic_algebraMap a⟩
    refine ⟨algebraicIndependent_empty_type, fun s hs _ => ?_⟩
    have hempty := hs.isEmpty_of_isAlgebraic
    rw [Set.range_eq_empty, Set.isEmpty_coe_sort.mp hempty]
  coeff := 1
  coeff_ne_zero := one_ne_zero

private theorem archimedean_contribution_eq_one {L K : Type} [Field L] [Field K] [Algebra L K]
    (h : Function.Surjective (algebraMap L K)) (s : L →+* ℂ) :
    (affine_model_of_surjective_algebra_map h).archimedean_contribution s = 1 := by
  set m := affine_model_of_surjective_algebra_map h
  have hsurj : Function.Surjective (algebraMap L m.ring) := fun y => by
    obtain ⟨a, ha⟩ := h y.1
    exact ⟨a, Subtype.ext ha⟩
  have hinj : Function.Injective (algebraMap L m.ring) := fun a b hab =>
    (algebraMap L K).injective (congrArg Subtype.val hab)
  let e : L ≃+* m.ring := RingEquiv.ofBijective (algebraMap L m.ring) ⟨hinj, hsurj⟩
  have bounded_field_representation_one : ∀ z : Fin 0 → ℂ,
      ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
        (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 = 1 := by
    intro z
    let φ₀ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      ⟨s.comp e.symm.toRingHom, RingHom.ext fun a => congrArg s (e.symm_apply_apply a),
        fun j => j.elim0⟩
    have huniq : ∀ φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧
        ∀ j, φ (m.coord j) = z j}, φ = φ₀ := fun φ =>
      Subtype.ext <| RingHom.ext fun x => by
        obtain ⟨a, rfl⟩ := hsurj x
        exact (RingHom.congr_fun φ.2.1 a).trans (RingHom.congr_fun φ₀.2.1 a).symm
    rw [tsum_eq_single φ₀ fun φ hφ => (hφ (huniq φ)).elim]
    change (‖φ₀.1 1‖₊ : ENNReal) ^ 2 = 1
    simp
  simp only [AffineFunctionFieldModel.archimedean_contribution, bounded_field_representation_one, lintegral_const, one_mul]
  rw [volume_pi, Measure.pi_univ]
  simp

theorem evaluation_field_bound : differential_height_condition := by
  intro M hM L _ F _ _ ρ h0
  refine ⟨affine_model_of_surjective_algebra_map (evaluation_algebra_map_surjective hM ρ h0), fun s => ?_⟩
  rw [archimedean_contribution_eq_one]
  exact ⟨one_pos, ENNReal.one_lt_top⟩

end w_arith.AbelianHeights_1
