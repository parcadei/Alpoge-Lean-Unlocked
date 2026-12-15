import P.NumberFieldCoordinateConditions_M09847
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

namespace NumberFieldExtension_3

variable {K : Type} [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (hC : Bou_101) (Q : Place_1 base_field K)

def derivation_frame_base_change : Subalgebra base_field K where
  carrier := {a | Q.finrank_le_sum_local_contributions 0 a}
  mul_mem' ha hb := by simpa using Q.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ha hb
  add_mem' ha hb := hC.to_add_valuation_1 base_field K Q 0 _ _ ha hb
  algebraMap_mem' c := Q.constant_regular_at_place hC.field_algebra_condition c

def hom : derivation_frame_base_change hC Q →ₐ[base_field] base_field where
  toFun a := Q.val a
  map_one' := by simpa using Q.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 1
  map_mul' a b := Q.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 a.2 b.2
  map_zero' := by simpa using Q.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 0
  map_add' a b := Q.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 a.2 b.2
  commutes' c := Q.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 c

end NumberFieldExtension_3

open IntermediateField in
theorem extension_absolute_value_bound : absolute_height_upper_bound := by
  intro hC T hN K _ _ _ X s b hb w φ hφ Q hQ hn
  obtain ⟨ht, hf, -⟩ := T.relation_of_nonmembership base_field K X s b hb
  have hK : X.K Q = 0 := by_contra fun h => hn (hb.exists_integral_tuple_nonvanishing Q hQ h)
  have h0 : Q.finrank_le_sum_local_contributions 0 φ := by simpa [hK] using (hC.algebraic_extension_condition_1 base_field K _ φ).1 hφ Q
  refine ⟨h0, ?_⟩
  have : CharZero base_field⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap base_field _).injective
  obtain ⟨e, e0, e1, e2⟩ := hN base_field⟮X.x⟯ K (φ * exists_real_invertible_intertwiner X b ^ w)
  have t := fun i => (T.extend_atlas_at_index base_field K X s b hb w φ hφ i).1
  simp only [frame_function_condition] at t
  have c : ∀ q : base_field[X], algebraMap base_field⟮X.x⟯ K (aeval (AdjoinSimple.gen base_field X.x) q) = aeval X.x q := fun q => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have inj : ∀ q q' : base_field[X], aeval (AdjoinSimple.gen base_field X.x) q = aeval (AdjoinSimple.gen base_field X.x) q' → q = q' :=
    fun q q' h => transcendental_iff_injective.1 ht (by rw [← c, ← c, h])
  have ex : ∀ j, e j ∈ (aeval (AdjoinSimple.gen base_field X.x) : base_field[X] →ₐ[base_field] _).range := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · exact e0 ▸ one_mem _
      have : e j = (j : base_field)⁻¹ • (j * e j) := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul base_field, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hj.ne'),
          one_smul]
      rw [this, e1]
      exact Subalgebra.smul_mem _ (neg_mem (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) ⟨_, t _⟩)) _
  simp only [AlgHom.mem_range] at ex
  choose p hp using ex
  refine ⟨fun j => (p j).eval (Q.val X.x), ?_, fun j => ?_, ?_⟩
  · simp [inj (p 0) 1 (by rw [hp, e0, map_one])]
  · simpa [eval_finset_sum] using congrArg (eval (Q.val X.x)) (inj (j * p j)
      (-∑ i ∈ Finset.range j, p i * trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (j - i))) (by
        simp only [map_mul, map_neg, map_sum, map_natCast, hp, t, e1]))
  · let x : NumberFieldExtension_3.derivation_frame_base_change hC Q := ⟨X.x, hQ⟩
    let y : NumberFieldExtension_3.derivation_frame_base_change hC Q := ⟨φ, h0⟩
    have : ∑ j ∈ Finset.range (finrank_adjoin_le_card_of_galois_labels X + 1), aeval x (p j) * (y * (∏ i, (x - algebraMap base_field _ (b i))) ^ w) ^
        (finrank_adjoin_le_card_of_galois_labels X - j) = 0 := by
      refine Subtype.ext (Eq.trans ?_ e2)
      change (NumberFieldExtension_3.derivation_frame_base_change hC Q).val _ = _
      simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, ← hp,
        Algebra.smul_def, c]
      rfl
    have := congrArg (NumberFieldExtension_3.hom hC Q) this
    simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, map_zero,
      coe_aeval_eq_eval] at this
    exact this

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
