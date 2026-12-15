import Statements.DedekindConjecture
import P.DedekindExtensionConditionHolds_M72031

set_option autoImplicit false

namespace DedekindConjectureProofE

section
open NumberField IntermediateField

theorem dedekind_zeta_eq_of_ring_equiv {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (e : A ≃+* B) (s : ℂ) :
    dedekindZeta A s = dedekindZeta B s := by
  let f : 𝓞 A ≃+* 𝓞 B := RingOfIntegers.mapRingEquiv e
  have hn : ∀ I : Ideal (𝓞 A), Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = Ideal.absNorm I := fun I => by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv I _ f rfl).toEquiv).symm
  let E : Ideal (𝓞 A) ≃ Ideal (𝓞 B) :=
    { toFun := fun I => I.map (f : 𝓞 A →+* 𝓞 B)
      invFun := fun J => J.comap (f : 𝓞 A →+* 𝓞 B)
      left_inv := fun I => Ideal.comap_map_of_bijective (f : 𝓞 A →+* 𝓞 B) f.bijective
      right_inv := fun J => Ideal.map_comap_of_surjective (f : 𝓞 A →+* 𝓞 B) f.surjective J }
  have hc : ∀ n : ℕ, Nat.card {I : Ideal (𝓞 A) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 B) // Ideal.absNorm J = n} := fun n =>
    Nat.card_congr (Equiv.subtypeEquiv E fun I => by
      change _ ↔ Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = n
      rw [hn])
  unfold dedekindZeta
  simp only [hc]

theorem dedekind_zeta_compositum_identity
    (H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K M : IntermediateField ℚ L),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  intro K M _ _ _ _
  let N : IntermediateField ℚ (AlgebraicClosure ℚ) := normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : FiniteDimensional ℚ ↥(K ⊔ M) := NumberField.to_finiteDimensional
  haveI : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : NumberField N := ⟨⟩
  haveI : Normal ℚ N := normalClosure.normal ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : IsGalois ℚ N := ⟨⟩
  have hN : K ⊔ M ≤ N := le_normalClosure _
  have hK : K ≤ N := le_sup_left.trans hN
  have hM : M ≤ N := le_sup_right.trans hN
  obtain ⟨g, hg, h⟩ := H N (restrict hK) (restrict hM)
  refine ⟨g, hg, fun s hs => ?_⟩
  have hs1 : lift (restrict hK ⊔ restrict hM) = K ⊔ M := by rw [lift_sup, lift_restrict, lift_restrict]
  have det_eq_weight_two_minor : lift (restrict hK ⊓ restrict hM) = K ⊓ M := by rw [lift_inf, lift_restrict, lift_restrict]
  rw [dedekind_zeta_eq_of_ring_equiv (restrict_algEquiv hK).toRingEquiv s, dedekind_zeta_eq_of_ring_equiv (restrict_algEquiv hM).toRingEquiv s,
    ← dedekind_zeta_eq_of_ring_equiv ((liftAlgEquiv _).trans (equivOfEq hs1)).toRingEquiv s,
    ← dedekind_zeta_eq_of_ring_equiv ((liftAlgEquiv _).trans (equivOfEq det_eq_weight_two_minor)).toRingEquiv s]
  exact h s hs

theorem dedekind_zeta_compositum_identity_1
    (H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K M : Subfield L),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  refine dedekind_zeta_compositum_identity fun L _ _ _ K M => ?_
  obtain ⟨g, hg, h⟩ := H L K.toSubfield M.toSubfield
  refine ⟨g, hg, fun s hs => ?_⟩
  have e := h s hs
  rw [← dedekind_zeta_eq_of_ring_equiv (RingEquiv.subfieldCongr (sup_toSubfield K M)) s,
    ← dedekind_zeta_eq_of_ring_equiv (RingEquiv.subfieldCongr (inf_toSubfield K M)) s] at e
  exact e

theorem exists_entire_zeta_quotient
    (H : ∀ (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)]
      [NumberField ↥(K ⊓ M)],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  intro K M _ _ _ _
  let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let eK := (K.equivMap φ).toRingEquiv
  let leibniz_defect_le_1 := (M.equivMap φ).toRingEquiv
  let logarithmic_error_bound_1 := (((K ⊔ M).equivMap φ).trans (equivOfEq (IntermediateField.map_sup K M φ))).toRingEquiv
  let even_height_reindex := (((K ⊓ M).equivMap φ).trans (equivOfEq (IntermediateField.map_inf K M φ))).toRingEquiv
  haveI := NumberField.of_ringEquiv _ _ eK
  haveI := NumberField.of_ringEquiv _ _ leibniz_defect_le_1
  haveI := NumberField.of_ringEquiv _ _ logarithmic_error_bound_1
  haveI := NumberField.of_ringEquiv _ _ even_height_reindex
  obtain ⟨g, hg, h⟩ := H (K.map φ) (M.map φ)
  refine ⟨g, hg, fun s hs => ?_⟩
  rw [dedekind_zeta_eq_of_ring_equiv eK s, dedekind_zeta_eq_of_ring_equiv leibniz_defect_le_1 s, dedekind_zeta_eq_of_ring_equiv logarithmic_error_bound_1 s, dedekind_zeta_eq_of_ring_equiv even_height_reindex s]
  exact h s hs

end

theorem statement_proved_2 : DedekindConjecture.Compositum := by
  first
  | (refine dedekind_zeta_compositum_identity fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_extension_condition_holds_6 L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine dedekind_zeta_compositum_identity fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_extension_condition_holds_6 ℚ L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine dedekind_zeta_compositum_identity fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_extension_condition_holds_6 L ℚ K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine dedekind_zeta_compositum_identity fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_extension_condition_holds_6 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine dedekind_zeta_compositum_identity_1 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_extension_condition_holds_6 L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine dedekind_zeta_compositum_identity_1 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_extension_condition_holds_6 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine exists_entire_zeta_quotient fun K M _ _ _ _ => ?_
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_extension_condition_holds_6 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact ExtendedRiemannHypothesis_1.BasicData_1.dedekind_extension_condition_holds_6

end DedekindConjectureProofE
