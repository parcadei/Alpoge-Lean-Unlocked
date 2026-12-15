module

public import P.SmallRangeSequence_M22798
public import P.CardCoordinateExtension_M32419
public import P.UniformizationRowSum_M31066

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.NumberFieldIntegration_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem endpoint_modulus_estimate_1 (w : FlatUltrafilterModel L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' q₂ : ℕ} [NeZero q]
    [NeZero q'] [NeZero q₂] (hq₂ : q₂ ≤ q) (X : characteristic_locus → mem_of_coordinate_extension w.D q') (h_loc_24608 : κ → characteristic_locus → mem_of_coordinate_extension w.D q)
    (h_arg_13168 : κ → characteristic_locus → mem_of_coordinate_extension w.D q₂) (hU' : siegel_uniformization_1 (exi_114 X fun o k => h_arg_13168 k o)) :
    thi_100 (fun o => (fun k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) ≠
             fun k j => (((w.galois_translate 1 (h_arg_13168 k) (fun o' => -w.conjugate_integer_family 1 X o') o j).val : ℕ) : ZMod q)) ≤
      thi_100 (fun o => ∃ k j, ((h_arg_13168 k o j).val : ℕ) ≠ (h_loc_24608 k o j).val) +
        Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
  classical
  have hrep : ∀ (t : mem_of_coordinate_extension w.D q') (j : w.D), (w.is_transcendence_basis_sum_elim 1).repr (-exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) t) j = -((t j).val : ℤ) := by
    intro t j
    rw [map_neg, Finsupp.neg_apply, w.coordinate_apply]
  refine (ResidueSums.measure_le_add_of_cover (B := fun o => ∃ k j, ((h_arg_13168 k o j).val : ℕ) ≠ (h_loc_24608 k o j).val)
    (C := fun o => ∃ x ∈ (Finset.univ : Finset (κ × w.D)), (h_arg_13168 x.1 o x.2).val < (X o x.2).val) ?_).trans ?_
  · intro o h1 h2 h
    apply h
    funext k j
    have e1 : (h_arg_13168 k o j).val = (h_loc_24608 k o j).val := by
      by_contra eva_108
      exact h1 ⟨k, j, eva_108⟩
    have e2 : (X o j).val ≤ (h_arg_13168 k o j).val := by
      by_contra hlt
      exact h2 ⟨(k, j), Finset.mem_univ _, lt_of_not_ge hlt⟩
    simp only [FlatUltrafilterModel.galois_translate, FlatUltrafilterModel.conjugate_integer_family, translate_coordinates, basis_coordinates_mod, Pi.add_apply, hrep]
    have hy : h_arg_13168 k o j = (((h_arg_13168 k o j).val : ℕ) : ZMod q₂) := (ZMod.natCast_zmod_val _).symm
    have hx : h_loc_24608 k o j = (((h_arg_13168 k o j).val : ℕ) : ZMod q) := by
      rw [e1, ZMod.natCast_zmod_val]
    have h3 : h_arg_13168 k o j + (((-((X o j).val : ℤ)) : ℤ) : ZMod q₂) =
        (((h_arg_13168 k o j).val - (X o j).val : ℕ) : ZMod q₂) := by
      rw [Nat.cast_sub e2]
      conv_lhs => rw [hy]
      push_cast
      ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)), hx,
      Nat.cast_sub e2]
    push_cast
    ring
  · gcongr
    refine (ResidueFinset_1.finite_union_le_sum _ _).trans ?_
    have hp := uniform_pair_iff.1 hU'
    have h_loc_18213 : ∀ x : κ × w.D, thi_100 (fun o => (h_arg_13168 x.1 o x.2).val < (X o x.2).val) ≤ (q' : ℝ) / q₂ := by
      intro x
      have hE : siegel_uniformization_1 fun o => h_arg_13168 x.1 o x.2 :=
        ResidueFinset_1.uniformization_row_sum (((joint_iff_marginals_and_independence (E := fun k o => h_arg_13168 k o)).1 hp.2.1).1 x.1) x.2
      have hI : Indep (fun o => h_arg_13168 x.1 o x.2) (fun o => X o x.2) :=
        hp.2.2.symm.mono (fun o o' e => by simp only at e; rw [show h_arg_13168 x.1 o = h_arg_13168 x.1 o' from congrFun e x.1])
          (fun o o' e => by rw [e])
      have hb := ResidueSums.uniform_probability_le_of_card (E := fun o => h_arg_13168 x.1 o x.2) (Z := fun o => X o x.2) hE hI
        (fun (u : ZMod q') (v : ZMod q₂) => v.val < u.val) (m := q') (fun o => by
          have hsub : (Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card ≤
              (Finset.range (X o x.2).val).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun v wed_100 => ?_) (fun v _ v' _ e => ZMod.val_injective _ e)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at wed_100
            simpa using wed_100
          rw [Finset.card_range] at hsub
          have h4 : ((Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card : ℝ) ≤ q' := by
            exact_mod_cast hsub.trans (ZMod.val_lt _).le
          convert h4)
      rwa [ZMod.card] at hb
    calc ∑ x ∈ (Finset.univ : Finset (κ × w.D)), thi_100 (fun o => (h_arg_13168 x.1 o x.2).val < (X o x.2).val)
        ≤ ∑ _x ∈ (Finset.univ : Finset (κ × w.D)), (q' : ℝ) / q₂ := Finset.sum_le_sum fun x _ => h_loc_18213 x
      _ = Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.NumberFieldIntegration_5
