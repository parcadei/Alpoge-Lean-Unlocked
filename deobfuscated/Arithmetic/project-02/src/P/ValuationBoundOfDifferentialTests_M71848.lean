import P.AffineRatioCoverBounds_M31453
import P.UniformBoundOfProjectiveGenerators_M63420
import P.ExistsValuationAdaptedCoordinates_M56700

noncomputable section
namespace w_arith.UniformTestBounds
open PolynomialArithmetic

theorem valuation_bound_of_differential_tests (_h : DifferentialTestBounds) : valuation_subring_finite_subcover := by
  intro K _
  refine ⟨fun R Ω _ _ ψ => ?_, exists_finite_valuation_cover⟩
  let Γ : Subring (K × Ω) := (RingHom.prod R.subtype ψ).range
  have hΓ : graph_subring_condition Γ := by
    rintro b ⟨r, hr⟩
    have h1 : (r : K) = 0 := congrArg Prod.fst hr
    have h2 : ψ r = b := congrArg Prod.snd hr
    rw [← h2, show r = 0 from Subtype.ext h1, map_zero]
  obtain ⟨M, h_arg_2112, hM, hmax⟩ := exists_nonzero_sup_valuation Γ hΓ
  have hE := prime_quotient_substitution_condition hM hmax
  let W : ValuationSubring K :=
    { prime_quotient_substitution_relations M with
      mem_or_inv_mem' := fun x => by
        rcases eq_or_ne x 0 with rfl | x0
        · exact .inl (prime_quotient_substitution_relations M).zero_mem
        · exact val hE x0 }
  have h_loc_13004 : R ≤ W.toSubring := fun a ha => period_mem_substitution_relations (h_arg_2112 ⟨⟨a, ha⟩, rfl⟩)
  let ψ' : W →+* Ω :=
    { toFun := fun a => fif_100 hM ⟨a.1, a.2⟩
      map_one' := (fif_100 hM).map_one
      map_mul' := fun a b => (fif_100 hM).map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := (fif_100 hM).map_zero
      map_add' := fun a b => (fif_100 hM).map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  refine ⟨W, h_loc_13004, ψ', fun a => period_map_apply_of_mem hM (h_arg_2112 ⟨a, rfl⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra c
    have v1 : W.valuation (a : K) = 1 := le_antisymm (W.valuation_le_one a) (not_lt.1 c)
    have u := ((W.valuation_eq_one_iff a).2 v1).map ψ'
    rw [h, isUnit_zero_iff] at u
    exact zero_ne_one u
  · by_contra c
    have m := PolynomialArithmetic.exists_column_choice_for_det_product hE (s := ⟨a.1, a.2⟩) c
    have u : IsUnit a := IsUnit.of_mul_eq_one (b := ⟨_, m⟩) (Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_image_ne_zero_1 c)))
    rw [W.valuation_eq_one_iff] at u
    exact (ne_of_lt h) u

end w_arith.UniformTestBounds
