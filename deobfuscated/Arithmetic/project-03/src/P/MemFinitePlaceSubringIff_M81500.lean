module
public import P.AlgebraicRootBasisBound_M82448

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def integral_at_prime (l : HeightOneSpectrum (𝓞 F)) (Q : F[X]) : Prop := ∀ i, l.valuation F (Q.coeff i) ≤ 1

namespace Frame

variable {η : Frame F K} {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
def integral_subring_1 : Subring K := Subring.closure (algebraMap F K '' {c | l.valuation F c ≤ 1} ∪ {η.T})

variable (η l) in
def finite_place_subring : Subring K := (integralClosure (η.integral_subring_1 l) K).toSubring

theorem mem_finite_place_subring_iff {u : K} : u ∈ η.finite_place_subring l ↔ IsIntegral (η.integral_subring_1 l) u := Iff.rfl

private theorem integral_coeff_iff_mem_lifts {Q : F[X]} :
    integral_at_prime l Q ↔ Q ∈ lifts (l.valuation F).integer.subtype := by
  simp [lifts_iff_coeff_lifts, integral_at_prime, Valuation.mem_integer_iff]

variable (η l) in
private def valuation_integer_polynomial_eval : (l.valuation F).integer[X] →+* K :=
  (aeval η.T).toRingHom.comp (mapRingHom (l.valuation F).integer.subtype)

private theorem level_eq_range : η.integral_subring_1 l = (valuation_integer_polynomial_eval η l).range := by
  apply le_antisymm
  · refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨C ⟨c, hc⟩, by simp [valuation_integer_polynomial_eval]⟩
    · rintro _ rfl
      exact ⟨X, by simp [valuation_integer_polynomial_eval]⟩
  · rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n a =>
      simp only [valuation_integer_polynomial_eval, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial]
      refine mul_mem ?_ (pow_mem ?_ _)
      · exact Subring.subset_closure (Or.inl ⟨a, a.2, rfl⟩)
      · exact Subring.subset_closure (Or.inr rfl)

variable (η l) in
private def edge_change_aut : (l.valuation F).integer[X] →+* η.integral_subring_1 l :=
  (valuation_integer_polynomial_eval η l).codRestrict _ fun p => level_eq_range (η := η) ▸ ⟨p, rfl⟩

private theorem algebra_map_surjective : Function.Surjective (edge_change_aut η l) := by
  rintro ⟨u, hu⟩
  rw [level_eq_range] at hu
  obtain ⟨p, rfl⟩ := hu
  exact ⟨p, rfl⟩

private theorem edge_change_comp_algebra_map :
    (algebraMap (η.integral_subring_1 l) K).comp (edge_change_aut η l) = valuation_integer_polynomial_eval η l := rfl

omit [NumberField F] in
private theorem binary_eval_eq_eval_two (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem mem_place_ring_iff_exists_polynomial {u : K} : u ∈ η.integral_subring_1 l ↔ ∃ Q : F[X], integral_at_prime l Q ∧ aeval η.T Q = u := by
  rw [level_eq_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.map (l.valuation F).integer.subtype, integral_coeff_iff_mem_lifts.2 (mem_lifts _ |>.2 ⟨p, rfl⟩), rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_lifts _).1 (integral_coeff_iff_mem_lifts.1 hQ)
    exact ⟨p, rfl⟩

theorem mem_finite_place_iff_monic_relation {u : K} : u ∈ η.finite_place_subring l ↔
    ∃ P : F[X][Y], P.Monic ∧ (∀ j, integral_at_prime l (P.coeff j)) ∧ aevalAeval η.T u P = 0 := by
  constructor
  · rintro ⟨p, hp, exi_115⟩
    have hl : p ∈ lifts (edge_change_aut η l) :=
      (lifts_iff_coeff_lifts _).2 fun n => algebra_map_surjective _
    obtain ⟨q, hqp, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q.map (mapRingHom (l.valuation F).integer.subtype), hq.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]
      exact integral_coeff_iff_mem_lifts.2 ((mem_lifts _).2 ⟨_, rfl⟩)
    · rw [binary_eval_eq_eval_two, eval₂_map, ← exi_115, ← hqp, eval₂_map]
      rfl
  · rintro ⟨P, hP, hc, h0⟩
    have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
      (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (integral_coeff_iff_mem_lifts.1 (hc n))
    obtain ⟨q, h_loc_17231, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
    refine ⟨q.map (edge_change_aut η l), hq.map _, ?_⟩
    rw [eval₂_map, edge_change_comp_algebra_map, ← h0, binary_eval_eq_eval_two, ← h_loc_17231, eval₂_map]
    rfl

private theorem local_subring_le_finite_place : η.integral_subring_1 l ≤ η.finite_place_subring l :=
  fun u hu => isIntegral_algebraMap (x := (⟨u, hu⟩ : η.integral_subring_1 l))

theorem aeval_mem_finite_place_subring {Q : F[X]} (hQ : integral_at_prime l Q) : aeval η.T Q ∈ η.finite_place_subring l :=
  local_subring_le_finite_place (mem_place_ring_iff_exists_polynomial.2 ⟨Q, hQ, rfl⟩)

theorem smul_mem_finite_place_subring {c : F} (hc : l.valuation F c ≤ 1) {u : K} (hu : u ∈ η.finite_place_subring l) :
    c • u ∈ η.finite_place_subring l := by
  rw [Algebra.smul_def]
  exact mul_mem (local_subring_le_finite_place (Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))) hu

private theorem place_ring_le_adjoin : η.integral_subring_1 l ≤ (Algebra.adjoin F {η.T}).toSubring := by
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨c, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ c
  · rintro _ rfl
    exact Algebra.self_mem_adjoin_singleton F η.T

private theorem mem_simple_extension_of_mem_subring {a : K} (ha : a ∈ η.integral_subring_1 l) : a ∈ F⟮η.T⟯ := by
  refine (Subring.closure_le (t := F⟮η.T⟯.toSubalgebra.toSubring)).2 (Set.union_subset ?_ ?_) ha
  · rintro _ ⟨c, -, rfl⟩
    exact IntermediateField.algebraMap_mem _ c
  · rintro _ rfl
    exact mem_adjoin_simple_self F η.T

omit [NumberField F] in
private theorem coe_aeval_adjoin_gen (Q : F[X]) : (aeval (AdjoinSimple.gen F η.T) Q : K) = aeval η.T Q :=
  (aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q).symm

theorem plane_parametrization_of_mem_place_subring {u : K} (hu : u ∈ η.finite_place_subring l) : η.plane_parametrization_condition u := by
  obtain ⟨p, hp, exi_115⟩ := hu
  exact ⟨p.map (Subring.inclusion place_ring_le_adjoin), hp.map _, by rw [eval₂_map]; exact exi_115⟩

theorem coeff_condition_of_mem_finite_place {Q : F[X]} (h : aeval η.T Q ∈ η.finite_place_subring l) : integral_at_prime l Q := by
  have exi_115 (P : F[X][Y]) : aeval η.T (P.eval Q) = P.eval₂ (aeval η.T).toRingHom (aeval η.T Q) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval_add, map_add, eval₂_add, hp, hq]
    | monomial n a => simp
  obtain ⟨P, hP, hc, h0⟩ := mem_finite_place_iff_monic_relation.1 h
  have scaled_root_bound : P.eval Q = 0 :=
    transcendental_iff_injective.1 η.transcendental (by rw [exi_115, ← binary_eval_eq_eval_two, h0, map_zero])
  have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
    (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (integral_coeff_iff_mem_lifts.1 (hc n))
  obtain ⟨q, h_loc_17231, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
  let := Polynomial.algebra (R := (l.valuation F).integer) (A := F)
  have hint : IsIntegral (l.valuation F).integer[X] Q :=
    ⟨q, hq, by rw [← scaled_root_bound, ← h_loc_17231, eval_map]; rfl⟩
  exact fun i => (Valuation.integer.integers _).mem_of_integral (hint.coeff i)

theorem integral_polynomial_of_mem_finite_place {u : K} (hu : u ∈ η.finite_place_subring l) : integral_at_prime l (η.polynomial_of_adjoin_element u) := by
  refine coeff_condition_of_mem_finite_place (η := η) ?_
  have h : IsIntegral (η.integral_subring_1 l) (Algebra.trace F⟮η.T⟯ K u : K) :=
    is_integral_trace_1 _ (fun _ ha => mem_simple_extension_of_mem_subring ha) hu
  rwa [(plane_parametrization_of_mem_place_subring hu).trace_power_specialization, coe_aeval_adjoin_gen] at h

theorem integral_coeff_adjoin_relation {u : K} (hu : u ∈ η.finite_place_subring l) (j : ℕ) :
    integral_at_prime l ((η.adjoin_relation_polynomial u).coeff j) := by
  refine coeff_condition_of_mem_finite_place (η := η) ?_
  have h : IsIntegral (η.integral_subring_1 l) ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
    is_integral_lmul_charpoly_coeff _ (fun _ ha => mem_simple_extension_of_mem_subring ha) hu j
  rwa [← (plane_parametrization_of_mem_place_subring hu).map_adjoin_relation, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_aeval_adjoin_gen] at h

end Frame

end w_arith.scalar_extension_condition_1
