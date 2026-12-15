module
public import P.UniformPlaneCurveBound_M84314
import P.IntermediateNumberFieldBound_M80202
import P.EncardUnionLeMul_M24812
import P.ValuationMapEqOneOfEqOne_M93200
import P.ExistsSeparatingValuationElement_M83193
import P.ValuationFieldConditionHolds_M62769
import P.FgTopOfFiniteExtension_M60066
import P.MapAevalSimpleGenerator_M36901
import P.ResidueConstantUnique_M72050
import P.DerivationMvPolynomialAeval_M25989
import P.ExistsExpandOfLinearCoeffZero_M69170

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
open Module Polynomial Corollaries_1.Curves_1

namespace uniform_plane_curve_bound

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem integral_extension_condition_7 : intermediate_field_elimination_condition :=
  intermediate_number_field_bound intermediate_field_integer_property (intermediate_number_field_condition_holds (unique_valuation_extension valuation_separator_exists valuation_field_condition_holds))

theorem inv_mem_and_valuation_lt_one {O : ValuationSubring K} {x : K} (hx : x ∉ O) :
    x⁻¹ ∈ O ∧ O.valuation x⁻¹ < 1 := by
  have h1 : 1 < O.valuation x := lt_of_not_ge fun h => hx ((O.valuation_le_one_iff x).1 h)
  refine ⟨(O.mem_or_inv_mem x).resolve_left hx, ?_⟩
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h1

theorem valuation_mul_sub_constant_lt_one {O : ValuationSubring K} (hO : O ∈ poi_100 k K) {x x' : K} {c c' : k}
    (hx : x ∈ O) (hxc : O.valuation (x - algebraMap k K c) < 1)
    (h_loc_12108 : O.valuation (x' - algebraMap k K c') < 1) :
    O.valuation (x * x' - algebraMap k K (c * c')) < 1 := by
  have e : x * x' - algebraMap k K (c * c') =
      x * (x' - algebraMap k K c') + algebraMap k K c' * (x - algebraMap k K c) := by
    rw [map_mul]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le h_loc_12108 (O.valuation_le_one ⟨x, hx⟩)
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hxc (O.valuation_le_one ⟨_, hO.1 c'⟩)

theorem eval_congr_of_small_coordinate_differences {O : ValuationSubring K} (hO : O ∈ poi_100 k K) {t y : K} (ht : t ∈ O)
    (hy : y ∈ O) {a b : k} (global_bound_of_local_estimates : O.valuation (t - algebraMap k K a) < 1)
    (hyb : O.valuation (y - algebraMap k K b) < 1) (G : k[X][X]) :
    G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y ∈ O ∧
      O.valuation (G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y - algebraMap k K (G.evalEval a b)) < 1 := by
  induction G using Polynomial.induction_on with
  | C q =>
    simp only [eval₂_C, evalEval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ⟨has_unique_valuation_extension.aeval_mem_valuation_subring_of_coeffs_mem hO.1 ht q,
      has_unique_valuation_extension.aeval_sub_eval_lt_one hO.1 ht global_bound_of_local_estimates q⟩
  | add p q hp hq =>
    refine ⟨by rw [eval₂_add]; exact O.add_mem _ _ hp.1 hq.1, ?_⟩
    have e : (p + q).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y - algebraMap k K ((p + q).evalEval a b) =
        (p.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y - algebraMap k K (p.evalEval a b)) +
          (q.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y - algebraMap k K (q.evalEval a b)) := by
      rw [eval₂_add, evalEval_add, map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp.2 hq.2
  | monomial m q hq =>
    have e₁ : (C q * X ^ (m + 1) : k[X][X]) = C q * X ^ m * X := by rw [pow_succ, mul_assoc]
    rw [e₁, eval₂_mul, eval₂_X, evalEval_mul, evalEval_X]
    exact ⟨O.mul_mem _ _ hq.1 hy, valuation_mul_sub_constant_lt_one hO hq.1 hq.2 hyb⟩

theorem valuation_root_specialization {O : ValuationSubring K} (hO : O ∈ poi_100 k K) {G : k[X][X]} {t y : K}
    (scaled_root_bound : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) (ht : t ∈ O) (hy : y ∈ O) {a b : k}
    (global_bound_of_local_estimates : O.valuation (t - algebraMap k K a) < 1) (hyb : O.valuation (y - algebraMap k K b) < 1) :
    G.evalEval a b = 0 := by
  by_contra h
  have h' := (eval_congr_of_small_coordinate_differences hO ht hy global_bound_of_local_estimates hyb G).2
  rw [scaled_root_bound, zero_sub, Valuation.map_neg, has_unique_valuation_extension.valuation_map_eq_one_of_eq_one hO.1 h] at h'
  exact lt_irrefl _ h'

theorem valuation_at_finite_point {O : ValuationSubring K} (hO : O ∈ poi_100 k K) {G : k[X][X]} {t y : K}
    (scaled_root_bound : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) (ht : t ∈ O) (hy : y ∉ O) {a : k}
    (global_bound_of_local_estimates : O.valuation (t - algebraMap k K a) < 1) : G.leadingCoeff.eval a = 0 := by
  set f := (aeval t : k[X] →ₐ[k] K).toRingHom
  set d := G.natDegree
  obtain ⟨h_mem_1253, hz⟩ := inv_mem_and_valuation_lt_one hy
  have hy0 : y ≠ 0 := fun h => hy (h ▸ O.zero_mem)
  have hsum : ∑ i ∈ Finset.range (d + 1), f (G.coeff i) * y⁻¹ ^ (d - i) = 0 := by
    have h0 : y⁻¹ ^ d * G.eval₂ f y = 0 := by rw [scaled_root_bound, mul_zero]
    rw [eval₂_eq_sum_range, Finset.mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi => ?_
    have local_valuation_transfer_of_variable_family : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : y⁻¹ ^ d = y⁻¹ ^ (d - i) * y⁻¹ ^ i := by rw [← pow_add, Nat.sub_add_cancel local_valuation_transfer_of_variable_family]
    calc f (G.coeff i) * y⁻¹ ^ (d - i) = f (G.coeff i) * y⁻¹ ^ (d - i) * (y⁻¹ * y) ^ i := by
          rw [inv_mul_cancel₀ hy0, one_pow, mul_one]
      _ = y⁻¹ ^ d * (f (G.coeff i) * y ^ i) := by rw [e, mul_pow]; ring
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hsum
  have hei_109 : O.valuation (∑ i ∈ Finset.range d, f (G.coeff i) * y⁻¹ ^ (d - i)) < 1 := by
    refine Finset.sum_induction _ (fun x => O.valuation x < 1) (fun _ _ => Valuation.map_add_lt _)
      (by rw [Valuation.map_zero]; exact zero_lt_one) fun i hi => ?_
    rw [Valuation.map_mul, Valuation.map_pow, mul_comm]
    exact mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le hz (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))
      (O.valuation_le_one ⟨_, has_unique_valuation_extension.aeval_mem_valuation_subring_of_coeffs_mem hO.1 ht (G.coeff i)⟩)
  have hlead : O.valuation (aeval t G.leadingCoeff) < 1 := by
    have e : aeval t G.leadingCoeff = -∑ i ∈ Finset.range d, f (G.coeff i) * y⁻¹ ^ (d - i) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [e, Valuation.map_neg]
    exact hei_109
  by_contra h
  have h₂ := has_unique_valuation_extension.aeval_sub_eval_lt_one hO.1 ht global_bound_of_local_estimates G.leadingCoeff
  have e : algebraMap k K (G.leadingCoeff.eval a) =
      aeval t G.leadingCoeff - (aeval t G.leadingCoeff - algebraMap k K (G.leadingCoeff.eval a)) := by ring
  have h₃ : O.valuation (algebraMap k K (G.leadingCoeff.eval a)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlead h₂)
  rw [has_unique_valuation_extension.valuation_map_eq_one_of_eq_one hO.1 h] at h₃
  exact lt_irrefl _ h₃

theorem plane_curve_projection_encard_le {G : k[X][X]} {t y : K} {n : ℕ} (hC : IsCurveFunctionField k K) (hM : Corollaries_1.Curves_1.IntegralProjectiveFamily G t y)
    (hD : DegreeLe_1 G n) :
    (poi_100 k K).encard ≤ n + n * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + n) := by
  classical
  set S := Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}
  set R := {a : k | G.leadingCoeff.eval a = 0}
  have exists_weighted_homogeneous_monic_relation : finrank (IntermediateField.adjoin k {t}) K ≤ n := hM.natDegree_eq ▸ hD.1
  have hne_106 : G ≠ 0 := fun h => by simp [h] at hM; exact absurd hM.natDegree_pos (lt_irrefl 0)
  have hR : R.encard ≤ n := by
    have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hne_106
    have e : R = ↑G.leadingCoeff.roots.toFinset := by
      ext a; simp [R, mem_roots hlc]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hD.2 _))
  have trace_bound_of_entry_bounds : Transcendental k t⁻¹ := fun h => hM.transcendental (by simpa using h.inv)
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := by
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self k t))
    · refine IntermediateField.adjoin_simple_le_iff.2 ?_
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)
  have hA := integral_extension_condition_7 k K hC t⁻¹ trace_bound_of_entry_bounds {0}
  have hB := integral_extension_condition_7 k K hC t hM.transcendental (S ∪ R)
  rw [hadj] at hA
  calc (poi_100 k K).encard
      ≤ ({O ∈ poi_100 k K | ∃ a ∈ ({0} : Set k), t⁻¹ ∈ O ∧ O.valuation (t⁻¹ - algebraMap k K a) < 1} ∪
          {O ∈ poi_100 k K | ∃ a ∈ S ∪ R, t ∈ O ∧ O.valuation (t - algebraMap k K a) < 1}).encard := by
        refine Set.encard_le_encard fun O hO => ?_
        by_cases ht : t ∈ O
        · right
          obtain ⟨a, ha⟩ := hO.2 t ht
          refine ⟨hO, a, ?_, ht, ha⟩
          by_cases hy : y ∈ O
          · obtain ⟨b, hb⟩ := hO.2 y hy
            exact Or.inl ⟨(a, b), valuation_root_specialization hO hM.root ht hy ha hb, rfl⟩
          · exact Or.inr (valuation_at_finite_point hO hM.root ht hy ha)
        · left
          obtain ⟨h₁, h₂⟩ := inv_mem_and_valuation_lt_one ht
          exact ⟨hO, 0, rfl, h₁, by rwa [map_zero, sub_zero]⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ finrank (IntermediateField.adjoin k {t}) K * ({0} : Set k).encard +
          finrank (IntermediateField.adjoin k {t}) K * (S ∪ R).encard := add_le_add hA hB
    _ ≤ n * 1 + n * (S.encard + n) := by
        rw [Set.encard_singleton]
        have h_le_2070 : (finrank (IntermediateField.adjoin k {t}) K : ℕ∞) ≤ n := by exact_mod_cast exists_weighted_homogeneous_monic_relation
        gcongr
        exact (Set.encard_union_le _ _).trans (add_le_add le_rfl hR)
    _ = _ := by rw [mul_one]

end uniform_plane_curve_bound

private theorem uniform_plane_curve_bound_of_lifting (hγ : pullback_asymptotic_bound) (hS : plane_curve_place_lifting) : uniform_plane_curve_bound := by
  intro n
  obtain ⟨γ, h_lt_128⟩ := hγ n
  refine ⟨n * n + n + n ^ 2 * (2 * n - 1) + γ, fun k K _ _ _ _ G t y hC hM hD => ⟨?_, fun hP => ?_, ?_⟩⟩
  · refine (uniform_plane_curve_bound.plane_curve_projection_encard_le hC hM hD).trans ?_
    set e := (Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard
    have h₁ : ((n * n + n : ℕ) : ℕ∞) ≤ ((n * n + n + n ^ 2 * (2 * n - 1) + γ : ℕ) : ℕ∞) :=
      Nat.cast_le.2 (le_add_right (le_add_right le_rfl))
    have h₂ : (n : ℕ∞) ≤ ((n * n + n + n ^ 2 * (2 * n - 1) + γ : ℕ) : ℕ∞) :=
      Nat.cast_le.2 (le_add_right (le_add_right (Nat.le_add_left n (n * n))))
    calc (n : ℕ∞) + n * (e + n) = n * e + ((n * n + n : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ ((n * n + n + n ^ 2 * (2 * n - 1) + γ : ℕ) : ℕ∞) * e +
          ((n * n + n + n ^ 2 * (2 * n - 1) + γ : ℕ) : ℕ∞) := by gcongr
      _ = _ := by ring
  · calc {p : k × k | G.evalEval p.1 p.2 = 0}.encard
        ≤ ({p : k × k | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0} ∪
            {p : k × k | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}).encard := by
          refine Set.encard_le_encard fun p hp => ?_
          by_cases h : (derivative G).evalEval p.1 p.2 = 0
          · exact Or.inr ⟨hp, h⟩
          · exact Or.inl ⟨hp, h⟩
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ (poi_100 k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
          add_le_add (polynomial_root_condition.primitive_curve_critical_points hS hC hM hP)
            (by push_cast; exact critical_point_bound_holds k K G t y n hM hD hP)
      _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 (le_add_right (Nat.le_add_left _ _)))
  · exact (h_lt_128 k K G t y hC hM hD).trans (Nat.le_add_left _ _)

theorem uniform_plane_curve_bound_holds : uniform_plane_curve_bound :=
  uniform_plane_curve_bound_of_lifting dedekind_domain_result plane_curve_place_lifting_holds

end w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
