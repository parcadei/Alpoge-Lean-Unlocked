import P.InvariantSiegelFamily_M72022
import P.SublatticeShiftAndTailConditions_M25132
import P.ExistsAdjoinCoeffsOfValuationCover_M91646
set_option autoImplicit false

namespace ValuedFieldExtensions_3.Pol_101
open ValuedFieldExtensions_6 E291425 IntermediateField Filter ENNReal

noncomputable section

theorem derivation_eq_zero_of_algebraic_1 {L : Type} [Field L] [CharZero L] (d : Derivation ℚ L L) {a : L} (ha : IsAlgebraic ℚ a) :
    d a = 0 := by
  have hi := ha.isIntegral
  have h := d.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero] at h
  have hs : (minpoly ℚ a).Separable := (minpoly.irreducible hi).separable
  exact (smul_eq_zero.1 h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ a))

def derivation_over_algebraic_base {L : Type} [Field L] [CharZero L] [Algebra base_field L]
    (hq : ∀ c : base_field, IsAlgebraic ℚ (algebraMap base_field L c)) (d : Derivation ℚ L L) : Derivation base_field L L :=
  Derivation.mk' ⟨⟨d, fun x y => d.map_add x y⟩, fun c x => by
    show d (c • x) = c • d x
    rw [Algebra.smul_def, d.leibniz, derivation_eq_zero_of_algebraic_1 d (hq c), smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]⟩
    fun a b => d.leibniz a b

theorem exists_arithmetic_subfield (σ : RationalUltrascale) : ∃ R : Subfield σ.Q, ∀ a, a ∈ R ↔ ArithmeticProjectorData a := by
  refine ⟨{ carrier := {a | ArithmeticProjectorData a}
            mul_mem' := fun {a b} (ha : ArithmeticProjectorData a) (hb : ArithmeticProjectorData b) => show ArithmeticProjectorData (a * b) by
              filter_upwards [ha, hb, σ.submodule_limit_model_mul a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p * q, by rw [h, hp, hq, Rat.cast_mul]⟩
            one_mem' := show ArithmeticProjectorData (1 : σ.Q) by
              filter_upwards [σ.exists_submodule_limit_model_1] with i h
              exact ⟨1, by rw [h, Rat.cast_one]⟩
            add_mem' := fun {a b} (ha : ArithmeticProjectorData a) (hb : ArithmeticProjectorData b) => show ArithmeticProjectorData (a + b) by
              filter_upwards [ha, hb, σ.submodule_limit_model_add a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p + q, by rw [h, hp, hq, Rat.cast_add]⟩
            zero_mem' := show ArithmeticProjectorData (0 : σ.Q) by
              filter_upwards [σ.zero_section_action] with i h
              exact ⟨0, by rw [h, Rat.cast_zero]⟩
            neg_mem' := fun {a} (ha : ArithmeticProjectorData a) => show ArithmeticProjectorData (-a) by
              filter_upwards [ha, σ.eventually_rep_eq (f := -σ.rep a) (by rw [Germ.coe_neg, RationalUltrascale.coe_rep])] with i ⟨p, hp⟩ h
              exact ⟨-p, by rw [h, Pi.neg_apply, hp, Rat.cast_neg]⟩
            inv_mem' := fun a (ha : ArithmeticProjectorData a) => show ArithmeticProjectorData a⁻¹ by
              filter_upwards [ha, σ.submodule_limit_model_inv_1 a] with i ⟨p, hp⟩ h
              exact ⟨p⁻¹, by rw [h, hp, Rat.cast_inv]⟩ }, fun _ => Iff.rfl⟩

theorem extension_submodule_holds : extension_submodule_1 := by
  intro σ T hT L _ _ _ e n D y U hc hy hU
  letI : Algebra base_field L := (IsAlgClosed.lift : base_field →ₐ[ℚ] L).toRingHom.toAlgebra
  have hq : ∀ c : base_field, IsAlgebraic ℚ (algebraMap base_field L c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic c).algHom (IsAlgClosed.lift : base_field →ₐ[ℚ] L)
  let D' : Fin n → Derivation base_field L L := fun a => derivation_over_algebraic_base hq (D a)
  let u' : U → Fin n → L := fun β => β.1
  have hy' : ∀ a b, D' a (y b) = if a = b then 1 else 0 := hc.dual
  have hu : ∀ β, eval_coordinate_pair D' (u' β) ≠ 0 := fun β => (hU β.1 β.2).1
  have alg : ∀ β i, IsAlgebraic (adjoin base_field (Set.range y)) (u' β i) := fun β i => by
    have h1 := hc.tb.isAlgebraic_field.isAlgebraic (u' β i)
    have hle : (adjoin ℚ (Set.range y)).toSubalgebra ≤ ((adjoin base_field (Set.range y)).restrictScalars ℚ).toSubalgebra :=
      fun x hx => (adjoin_le_iff.2 (subset_adjoin base_field (Set.range y)) :
        adjoin ℚ (Set.range y) ≤ (adjoin base_field (Set.range y)).restrictScalars ℚ) hx
    exact IsAlgebraic.tower_top_of_subalgebra_le hle h1
  obtain ⟨R, hR⟩ := exists_arithmetic_subfield σ
  let z : w_arith.V.FieldValuedPoint L σ.Q := ⟨⊤, e.comp (Subring.subtype ⊤)⟩
  have mixed_monomial_coordinate : ∀ g : L, z.val g = e g := fun g => dif_pos trivial
  have hp2 : ∀ s, σ.recursive_weight_bound ![1, e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)] ≠ ⊤ := by
    rintro (b | p)
    · exact (hT _ (hy b)).2
    · exact (hT _ ((hU p.1.1 p.1.2).2 p.2)).2
  have hp1 : ∀ o, e (augmented_coordinates_3 y u' o) ∈ R := by
    rintro (_ | b | p)
    · show e 1 ∈ R
      rw [map_one]; exact R.one_mem
    · exact (hR _).2 (hT _ (hy b)).1
    · exact (hR _).2 (hT _ ((hU p.1.1 p.1.2).2 p.2)).1
  have nonvanishing_on_closed_ball_of_frequently : Subfield.closure (Set.range (augmented_coordinates_3 y u')) ≤ R.comap e :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => hp1 o)
  let K0 : translated_modular_norm := translated_modular_norm.gen (fun _ : Fin 0 => (0 : base_field))
  have adj_101 : AlgebraicCoordinates_1.SublatticeShiftAndTailConditions σ (fun _ => K0) := fun C => by
    have := σ.filter_weight_le_of_eventually_le (f := fun _ : σ.I => (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) *
        (1 + Real.log |(NumberField.discr K0.F : ℝ)|)) (g := fun _ => 0) (p := 1) (q := 0)
      (C := (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr K0.F : ℝ)|))
      zero_le_one le_rfl (.of_forall fun _ => le_of_eq (by ring))
    rw [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
    exact this
  have eva_108 : σ.recursive_weight_bound (fun o => z.val (augmented_coordinates_3 y u' o)) ≠ ⊤ := by
    have e1 : (fun o => z.val (augmented_coordinates_3 y u' o)) =
        fun o : Option _ => o.elim 1 (fun s => e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)) := by
      funext o
      rw [mixed_monomial_coordinate]
      rcases o with _ | s
      · exact map_one e
      · rfl
    rw [e1]
    exact σ.recursive_weight_ne_top_of_pair _ hp2
  have key : σ.valuation_family_bound (fun β : U => z.val (eval_coordinate_pair D' (u' β))) (fun β i => z.val (u' β i)) 0 :=
    σ.valuation_condition_of_arbitrarily_small eva_108 fun ε hε => by
      obtain ⟨G, hG, h⟩ := AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3.dual_coordinate_evaluation AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3.finite_number_field_estimate D' y hy' u' hu alg ε hε
      exact h σ z (fun _ => K0) adj_101 (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
        have h_loc_23712 : e g ∈ R := nonvanishing_on_closed_ball_of_frequently (hG g hg)
        rw [mixed_monomial_coordinate]
        exact ((hR _).1 h_loc_23712).mono fun i ⟨q, hq⟩ => hq ▸ SubfieldClass.ratCast_mem K0.F q)
  have grading_compatibility_of_conjugation : σ.valuation_family_bound (fun β : U => e (eval_coordinate_pair D' (u' β))) (fun β i => e (u' β i)) 0 := by
    simpa only [mixed_monomial_coordinate] using key
  exact grading_compatibility_of_conjugation

end

end ValuedFieldExtensions_3.Pol_101
