module
public import P.DedekindDifferentIdealCondition_M96168
public import P.ExistsFilteredSectionPair_M23781
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField

namespace dedekind_different_of_local_conditions

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem inv_not_mem_of_valuation_lt_one {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (wed_100 : O.valuation x < 1) : x⁻¹ ∉ O := by
  intro h
  have h1 : 1 < O.valuation x⁻¹ := (Valuation.one_lt_val_iff _ (inv_ne_zero hx)).2 (by rwa [inv_inv])
  exact absurd ((O.valuation_le_one_iff x⁻¹).2 h) (not_le.2 h1)

theorem transcendence_degree_eq_one {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) := (algebraicIndependent_singleton_iff ()).2 ht
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).2 this
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

theorem transcendental_of_valuation_lt_one {O : ValuationSubring K} (hO : valuation_subring_condition_1 k K O) {π : K} (uniformizer_ne_zero_1 : π ≠ 0)
    (wed_100 : O.valuation π < 1) : Transcendental k π := by
  intro halg
  have hint : IsIntegral k π⁻¹ := (halg.inv).isIntegral
  let f : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
  have h_integrable_10 : IsIntegral O π⁻¹ := by
    refine ⟨(minpoly k π⁻¹).map f, (minpoly.monic hint).map f, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval k π⁻¹
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h_integrable_10
  exact inv_not_mem_of_valuation_lt_one uniformizer_ne_zero_1 wed_100 (hy ▸ y.2)

theorem polynomial_pair_eval_ne_zero [CharZero k] (trace_bound_of_entry_bounds : Algebra.trdeg k K = 1) {t π : K} (ht : Transcendental k t)
    (hπ : Transcendental k π) : polynomial_pair_eval k K t π ≠ 0 := by
  obtain ⟨b, hb⟩ := valuation_descent_condition_1.exists_filtered_section_pair trace_bound_of_entry_bounds t ht
  obtain ⟨c, hc⟩ := valuation_descent_condition_1.exists_filtered_section_pair trace_bound_of_entry_bounds π hπ
  have h : ∃ s : K, KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t := by
    refine ⟨b.repr (KaehlerDifferential.D k K π) (), ?_⟩
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K π)]
    simp [hb]
  have hs := h.choose_spec
  intro h0
  simp only [polynomial_pair_eval, h, ↓reduceDIte] at h0
  rw [h0, zero_smul, ← hc] at hs
  exact c.ne_zero () hs

theorem local_derivative_integrality_of_uniformizer [CharZero k] (hD : uniformizer_derivative_integral) (h_loc_16342 : different_ideal_condition_4) (h_loc_13804 : dedekind_different_ideal_condition)
    {t : K} {P : k[X]} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) (hP : Irreducible P)
    {O : ValuationSubring K} (hO : DifferentialPointConfiguration k K t P O) {π : K} (hπ : is_uniformizer K O π) (s : K) :
    differential_regular_at k K O (s • KaehlerDifferential.D k K t) ↔ s * aeval t P / π ∈ O := by
  have uniformizer_valuation_lt_one : O.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
  have hd : polynomial_pair_eval k K t π ≠ 0 := polynomial_pair_eval_ne_zero (transcendence_degree_eq_one ht hfin) ht
    (transcendental_of_valuation_lt_one hO.1 hπ.2.1 uniformizer_valuation_lt_one)
  have h_loc_11712 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  have uniformizer_ne_zero_1 := hπ.2.1
  obtain ⟨hu, hu'⟩ := h_loc_13804 hD k K t P O π ht hfin hP hO hπ
  rw [h_loc_16342 hD k K t ht hfin O π hO.1 hπ s]
  constructor
  · intro h
    have := mul_mem h hu
    convert this using 1
    field_simp
  · intro h
    have := mul_mem h hu'
    convert this using 1
    field_simp

end dedekind_different_of_local_conditions

open dedekind_different_of_local_conditions in
theorem local_different_ideal_condition : dedekind_different_of_local_conditions := by
  intro hU hD h_loc_16342 h_loc_13804 differential_condition h_arg_12728 k K _ _ _ _ t P ht hfin hP s
  rw [h_arg_12728 differential_condition hU k K t P ht hfin hP s]
  refine forall_congr' fun O => imp_congr_right fun hO => ⟨fun hreg π hπ => ?_, fun h => ?_⟩
  · exact (local_derivative_integrality_of_uniformizer hD h_loc_16342 h_loc_13804 ht hfin hP hO hπ s).1 hreg
  · have h_loc_11712 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
    obtain ⟨π, hπ⟩ := hU k K t ht hfin O hO.1 ⟨_, inv_not_mem_of_valuation_lt_one h_loc_11712 hO.2.2⟩
    exact (local_derivative_integrality_of_uniformizer hD h_loc_16342 h_loc_13804 ht hfin hP hO hπ s).2 (h π hπ)

end w_arith.tower_pairing_criterion
