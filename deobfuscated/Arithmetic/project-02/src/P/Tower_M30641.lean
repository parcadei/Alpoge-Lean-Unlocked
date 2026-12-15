import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace number_field_abs_val_condition

variable {E : Type} [Field E] [NumberField E] [Algebra E base_field]

theorem infinite_place_extension_injective (T : Ext E) : Function.Injective T.inf := by
  intro v w h
  apply InfinitePlace.ext
  intro a
  rw [← T.inf_eq v a, ← T.inf_eq w a, h]

theorem finite_place_extension_injective (T : Ext E) : Function.Injective T.fin := by
  intro v w h
  apply Subtype.ext
  apply AbsoluteValue.ext
  intro a
  have h1 := T.exists_finite_homogeneous_equations v a
  have h2 := T.exists_finite_homogeneous_equations w a
  rw [h] at h1
  exact h1.symm.trans h2

theorem infinite_extension_ne_finite_extension (T : Ext E) (v : InfinitePlace E) (w : FinitePlace E) : T.inf v ≠ T.fin w := by
  intro h
  have h1 := T.inf_eq v ((2 : ℕ) : E)
  have h2 := T.exists_finite_homogeneous_equations w ((2 : ℕ) : E)
  rw [h, h2, InfinitePlace.map_natCast] at h1
  have hna : IsNonarchimedean (fun x : E => w x) := fun a b => FinitePlace.add_le w a b
  have h3 : w ((2 : ℕ) : E) ≤ 1 :=
    hna.apply_natCast_le_one (n := 2) (by simp) (map_one w)
  rw [h1] at h3
  norm_num at h3

theorem tower_1 : IsScalarTower ℚ E base_field :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem base_field_is_algebraic : Algebra.IsAlgebraic E base_field := by
  have := tower_1 (E := E)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) E

end number_field_abs_val_condition

open number_field_abs_val_condition in
theorem number_field_abs_val_condition : absolute_height_comparison := by
  intro E _ _ _
  have := tower_1 (E := E)
  have := base_field_is_algebraic (E := E)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T φ ψ
    refine ⟨fun u => if h : ∃ v, T.inf v = u then φ h.choose
      else if h' : ∃ v, T.fin v = u then ψ h'.choose else 0, ?_, ?_⟩
    · intro v
      have h : ∃ w, T.inf w = T.inf v := ⟨v, rfl⟩
      simp only [dif_pos h]
      rw [infinite_place_extension_injective T h.choose_spec]
    · intro v
      have hn : ¬ ∃ w, T.inf w = T.fin v := fun ⟨w, hw⟩ => infinite_extension_ne_finite_extension T w v hw
      have h : ∃ w, T.fin w = T.fin v := ⟨v, rfl⟩
      simp only [dif_neg hn, dif_pos h]
      rw [finite_place_extension_injective T h.choose_spec]
  · intro Z
    have : IsAlgClosure E base_field := ⟨inferInstance, inferInstance⟩
    let L := IntermediateField.adjoin E (Z : Set base_field)
    have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral)
    have : NumberField L := NumberField.of_module_finite E L
    refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rintro a ⟨c, rfl⟩
      exact ⟨algebraMap E L c, (IsScalarTower.algebraMap_apply E L base_field c).symm⟩
    · intro a ha
      exact ⟨⟨a, IntermediateField.subset_adjoin E _ ha⟩, rfl⟩
  · intro a ha
    have : IsAlgClosure E base_field := ⟨inferInstance, inferInstance⟩
    have hfix := InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField E base_field)
    rw [IntermediateField.fixingSubgroup_bot] at hfix
    have hmem : a ∈ IntermediateField.fixedField (⊤ : Subgroup (base_field ≃ₐ[E] base_field)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun γ _ => ha γ
    rw [hfix, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc⟩
  · unfold algebraic_dependence_over_tower
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero E
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  · intro n hn
    have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpos : ∀ v : FinitePlace E, 0 < v n := fun v => FinitePlace.pos_iff.mpr hn'
    have pairing_sub_left := FinitePlace.hasFiniteMulSupport hn'
    constructor
    · apply Set.Finite.subset pairing_sub_left
      intro v wed_100
      simp only [Function.mem_support, Function.mem_mulSupport] at wed_100 ⊢
      intro h1
      apply wed_100
      rw [h1, Real.log_one]
    · rw [← Real.log_finprod hpos, FinitePlace.prod_eq_inv_abs_norm hn']
      have hnorm : Algebra.norm ℚ (n : E) = (n : ℚ) ^ finrank ℚ E := by
        rw [show (n : E) = algebraMap ℚ E n by simp, Algebra.norm_algebraMap]
      rw [hnorm]
      push_cast
      rw [Real.log_inv, abs_of_nonneg (by positivity), Real.log_pow]

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
