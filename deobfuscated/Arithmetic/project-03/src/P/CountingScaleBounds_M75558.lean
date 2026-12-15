module
public import P.MonicOfMonicSpecializations_M79378
public import P.ExistsUpperTriangularFactor_M51937

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, Mie_100 (k o) (K o)] {σ : ValuativeRankOneBounds}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.FilteredRationalSection → B[X][Y]}

namespace PolynomialDegreeParameters

structure CountingScaleBounds (β : PolynomialDegreeParameters σ) : Prop where
  index_and_power_bounds : β.r * β.d ≤ β.m
  le_top : ∀ i e, 4 * β.d + 2 ≤ σ.wt (β.top i e)
  four_mul_degree_add_four_le_weight : ∀ i e, 4 * β.d + 4 ≤ σ.wt (β.exceptional_index_injection i e)

def fiber_polynomial_condition_1 {r : ℕ} (ev : ∀ o, B →+* k o) (ξ : ∀ o, K o) (π : B[X]) (a : Fin r → B) : Prop :=
  ∀ o, (Function.Injective fun i => ev o (a i)) ∧ ∀ P : PadicComplexValuation (k o) (K o), P.1 (ξ o) ≤ 1 →
    (∀ i, P.ev (aeval (ξ o) (π.map (ev o))) ≠ ev o (a i)) →
      P.valuation_pow_degree_le_of_total_degree_le (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (P.ev (aeval (ξ o) (π.map (ev o))))) = 1

section Helpers

omit [∀ o, CharZero (k o)]

variable (h : σ.filtered_section_condition ev ξ υ G N) (o : Ω)
include h

omit [∀ o, IsAlgClosed (k o)] [∀ o, Mie_100 (k o) (K o)] in
private theorem specialized_derivative_ne_zero :
    aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ≠ 0 :=
  (h o).polynomial_data_of_core.presentation_derivative_ne_zero.2.2

omit [∀ o, IsAlgClosed (k o)] [∀ o, Mie_100 (k o) (K o)] in
private theorem aeval_specialization_eq_zero_of_dvd {p : B[X][Y]} (hp : G σ.subfield_degree_condition_holds_1 ∣ p) :
    aevalAeval (ξ o) (υ o) (p.map (mapRingHom (ev o))) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.map_mul, map_mul, (h o).polynomial_data_of_core.presentation_derivative_ne_zero.1.aeval_eq_zero, zero_mul]

omit [∀ o, IsAlgClosed (k o)] [∀ o, Mie_100 (k o) (K o)] in
private theorem specialized_polynomial_power_bound (w : ℕ) (u : B[X][Y]) :
    aevalAeval (ξ o) (υ o) (u.map (mapRingHom (ev o))) = σ.local_binary_evaluation ev ξ υ G o w u *
      (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ w := by
  rw [ValuativeRankOneBounds.local_binary_evaluation, ValuativeRankOneBounds.bivariate_polynomial_value, bivariate_eval_term, ← pow_mul',
    div_mul_cancel₀ _ (pow_ne_zero _ (specialized_derivative_ne_zero h o))]

private theorem specialized_interpolation_relation {β : PolynomialDegreeParameters σ} {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d)
    {a : Fin β.r → B} (ha : fiber_polynomial_condition_1 ev ξ π a) :
    MinimalPolynomialConditions (ξ o) (σ.local_binary_evaluation ev ξ υ G o 4 (N (σ.s σ.subfield_degree_condition_holds_1 0))) (π.map (ev o)) β.d
      (fun i => ev o (a i)) := by
  have hA := h o
  have hc : (π.map (ev o)).coeff β.d = 1 := by rw [coeff_map, hπ, map_one]
  have heq : (π.map (ev o)).natDegree = β.d :=
    le_antisymm (natDegree_map_le.trans hd) (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have mem_adjoint_orbit_approximation_1 := (hA.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1).negative_part_eq_add_four_smul
  have hx : triple_invariant (σ.chart_coordinate (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) σ.subfield_degree_condition_holds_1) = ξ o := hA.inherited_polynomial_eq
  rw [hx] at mem_adjoint_orbit_approximation_1
  exact { curve_polynomial_of_transcendental := hA.integral_basis_comparison ▸ σ.two_le
          valuation_growth_of_transcendental := hA.polynomial_data_of_core.presentation_derivative_ne_zero.2.1
          ne_zero := (hA.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1).local_factor_congruence.1
          negative_part_eq_add_four_smul := mem_adjoint_orbit_approximation_1
          aeval_unramified_of_derivations_eq_zero := hA.aeval_unramified_of_derivations_eq_zero
          monic := by rw [Monic, leadingCoeff, heq, hc]
          natDegree_eq := heq
          pos := β.d_pos
          injective := (ha o).1
          branch := (ha o).2 }

end Helpers

theorem exists_auxiliary_bivariate_polynomial (β : PolynomialDegreeParameters σ) (hβ : β.CountingScaleBounds) (h : σ.filtered_section_condition ev ξ υ G N) (hB : FiberwiseLinearLifting ev)
    {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : fiber_polynomial_condition_1 ev ξ π a) :
    ∃ (η : B[X][Y]) (T D E : Fin β.r → Fin (σ.eight_times_genus_sub_one * β.d) → B[X][Y]) (A : Fin β.r → B[X][Y]),
      σ.bivariate_weight_condition ev ξ υ G (σ.wt β.eta) η ∧
      (∀ i e, σ.bivariate_weight_condition ev ξ υ G (σ.wt (β.top i e)) (T i e)) ∧
      (∀ i e, σ.bivariate_weight_condition ev ξ υ G (σ.wt (β.bot i e)) (D i e)) ∧
      (∀ i e, σ.bivariate_weight_condition ev ξ υ G (σ.wt (β.exceptional_index_injection i e)) (E i e)) ∧
      (∀ i, σ.bivariate_weight_condition ev ξ υ G (σ.wt (β.fifth_inclusion i)) (A i)) ∧
      G σ.subfield_degree_condition_holds_1 ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.subfield_degree_condition_holds_1 0) ^ β.m -
        η * (C (derivative π) * derivative (G σ.subfield_degree_condition_holds_1) ^ σ.eight_times_genus_sub_one) ∧
      (∀ i e, G σ.subfield_degree_condition_holds_1 ∣ C (π - C (a i)) * D i e - T i e * η ^ (e.val + 1)) ∧
      ∀ i, G σ.subfield_degree_condition_holds_1 ∣ N (σ.s σ.subfield_degree_condition_holds_1 0) ^ β.M -
        (C (π - C (a i)) * A i + ∑ e, E i e * (T i e * D i e)) := by
  classical
  have hy := fun o => specialized_derivative_ne_zero h o
  have hz : ∀ o, aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one ≠ 0 :=
    fun o => pow_ne_zero _ (hy o)
  have hS := fun o => specialized_interpolation_relation h o (β := β) hπ hd ha
  have h_loc_2874 := fun o w u => specialized_polynomial_power_bound h o w u
  have ten_101 : ∀ o (w : ℕ), aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^
      (w * σ.eight_times_genus_sub_one) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^
        σ.eight_times_genus_sub_one) ^ w := fun o w => pow_mul' _ _ _
  have h_mem_1968 : ∀ o i, aevalAeval (ξ o) (υ o) ((C (π - C (a i))).map (mapRingHom (ev o))) =
      aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)) := by
    intro o i
    simp [Polynomial.map_C]
  have h_loc_18780 : ∀ o, aevalAeval (ξ o) (υ o) ((C (derivative π)).map (mapRingHom (ev o))) =
      aeval (ξ o) (derivative (π.map (ev o))) := by
    intro o
    simp [Polynomial.map_C, Polynomial.derivative_map]
  have h_loc_19712 : ∀ o, aevalAeval (ξ o) (υ o) ((derivative (G σ.subfield_degree_condition_holds_1) ^ σ.eight_times_genus_sub_one).map (mapRingHom (ev o))) =
      aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one := by
    intro o
    rw [Polynomial.map_pow, map_pow, Polynomial.derivative_map]
  have hP : ∀ o, aevalAeval (ξ o) (υ o) ((∏ i, C (π - C (a i))).map (mapRingHom (ev o))) =
      ∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) := by
    intro o
    rw [Polynomial.map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => h_mem_1968 o i
  obtain ⟨h_arg_6671, h_loc_2330, h_loc_23140⟩ := h.regular_polynomial_representation hB (J := Unit) (w := fun _ => σ.wt β.eta) (fun _ => σ.local_factor_pos _)
    ((∏ i, C (π - C (a i))) * N (σ.s σ.subfield_degree_condition_holds_1 0) ^ β.m)
    (fun _ => C (derivative π) * derivative (G σ.subfield_degree_condition_holds_1) ^ σ.eight_times_genus_sub_one) (fun o => by
      have has_matrix_derivative_at_ratio := (hS o).eval_of_nested_relation
      have he := div_mul_cancel₀ ((∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.local_binary_evaluation ev ξ υ G o 4 (N (σ.s σ.subfield_degree_condition_holds_1 0)) ^ β.m) has_matrix_derivative_at_ratio
      refine ⟨fun _ => (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.local_binary_evaluation ev ξ υ G o 4 (N (σ.s σ.subfield_degree_condition_holds_1 0)) ^ β.m / aeval (ξ o) (derivative (π.map (ev o))),
        fun _ => ((hS o).nonzero_power_span_multiplier hβ.index_and_power_bounds β.index_succ he).2.1, ?_⟩
      have e1 := β.index_succ
      have h_loc_4792 : (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^
          (4 * β.m) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^
            σ.eight_times_genus_sub_one) ^ σ.wt β.eta * aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^
            σ.eight_times_genus_sub_one := by rw [← e1, pow_succ]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, h_loc_2874 o 4, Polynomial.map_mul, map_mul, h_loc_18780,
        h_loc_19712, ten_101, mul_pow, ← pow_mul, h_loc_4792]
      linear_combination (-((aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one))) * he)
  have h_loc_2235 : ∀ o, σ.local_binary_evaluation ev ξ υ G o (σ.wt β.eta) (h_arg_6671 ()) * aeval (ξ o) (derivative (π.map (ev o))) = (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) * σ.local_binary_evaluation ev ξ υ G o 4 (N (σ.s σ.subfield_degree_condition_holds_1 0)) ^ β.m := by
    intro o
    have h0 := aeval_specialization_eq_zero_of_dvd h o h_loc_23140
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
    rw [Polynomial.map_sub, map_sub, Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, h_loc_2874 o 4,
      Polynomial.map_mul, map_mul, Polynomial.map_mul, map_mul, h_loc_18780, h_loc_19712, h_loc_2874 o (σ.wt β.eta), mul_pow, ← pow_mul,
      ← β.index_succ, pow_succ] at h0
    have eva_108 : (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz o)) (hz o)
    refine mul_right_cancel₀ eva_108 ?_
    linear_combination -h0
  have hE := fun o => (hS o).nonzero_power_span_multiplier hβ.index_and_power_bounds β.index_succ (h_loc_2235 o)
  have hfac : ∀ i (e : Fin (σ.eight_times_genus_sub_one * β.d)), ∃ u : Bool → B[X][Y],
      (∀ j, σ.bivariate_weight_condition ev ξ υ G (bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (u j)) ∧
      G σ.subfield_degree_condition_holds_1 ∣ ∑ j, (bif j then -h_arg_6671 () ^ (e.val + 1) else C (π - C (a i))) * u j ∧
      ∀ o, ∀ Q ∈ {Q : PadicComplexValuation (k o) (K o) | Q.valuation_pow_degree_le_of_total_degree_le (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1},
        derivation_regular_at ((σ.wt (β.top i e) : ℤ) • relative_derivation_at (k o) (ξ o)) (σ.local_binary_evaluation ev ξ υ G o (σ.wt (β.top i e)) (u true))
          Q := by
    intro i e
    refine h.uniform_finite_place_family_bound hB (J := Bool)
      (w := fun j => bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (fun j => by cases j <;> exact σ.local_factor_pos _)
      (fun j => bif j then -h_arg_6671 () ^ (e.val + 1) else C (π - C (a i))) true (σ.eight_times_genus_sub_one * β.d)
      (fun o => {Q : PadicComplexValuation (k o) (K o) | Q.valuation_pow_degree_le_of_total_degree_le (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1}) (fun o => ?_) (fun o Q hQ => ?_)
    · obtain ⟨eva_108, -, -, hfin, hcard⟩ := (hS o).exists_nearby_value_with_bounded_finset (ev o (a i))
      rw [(h o).integral_basis_comparison] at hcard
      let f : {Q : PadicComplexValuation (k o) (K o) | Q.valuation_pow_degree_le_of_total_degree_le (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1} →
          {P : PadicComplexValuation (k o) (K o) // P.1 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) < 1} :=
        fun Q => ⟨Q.1, (PadicComplexValuation.valuation_factor_pos_of_finite _ eva_108).1 (by rw [Q.2]; positivity)⟩
      have hf : Function.Injective f := fun Q Q' h_loc_969 => Subtype.ext (by have := congrArg Subtype.val h_loc_969; exact this)
      exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hcard⟩
    · have hQ' : Q.valuation_pow_degree_le_of_total_degree_le (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = ((e.val + 1 : ℕ) : ℤ) := by push_cast; exact hQ
      obtain ⟨T, hT, D, hD, differential_condition, h_loc_21935⟩ := (hS o).exists_upper_triangular_factor (hE o).1 (hE o).2.1 i
        (fun P hP => (hE o).2.2 P i hP) (hβ.le_top i e) hQ' (Nat.succ_pos _)
      refine ⟨fun j => bif j then T else D, fun j => ?_, ?_, h_loc_21935⟩
      · cases j
        · simp only [Bool.cond_false]
          rw [β.eq_zero_of_weight_gt_bound]
          exact hD
        · exact hT
      · rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        rw [Polynomial.map_neg, map_neg, Polynomial.map_pow, map_pow, h_loc_2874 o (σ.wt β.eta), h_mem_1968, ten_101, ten_101,
          β.eq_zero_of_weight_gt_bound]
        linear_combination ((aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one)        ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ σ.wt β.eta) ^ (e.val + 1)) * differential_condition
  choose mat_105 huF h_loc_10630 h_arg_3536 using hfac
  have h_loc_16560 : ∀ o i e, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) * σ.local_binary_evaluation ev ξ υ G o (σ.wt (β.bot i e)) (mat_105 i e false) = σ.local_binary_evaluation ev ξ υ G o (σ.wt (β.top i e)) (mat_105 i e true) * σ.local_binary_evaluation ev ξ υ G o (σ.wt β.eta) (h_arg_6671 ()) ^ (e.val + 1) := by
    intro o i e
    have h0 := aeval_specialization_eq_zero_of_dvd h o (h_loc_10630 i e)
    rw [Fintype.sum_bool] at h0
    simp only [Bool.cond_true, Bool.cond_false, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_pow, map_add, map_mul, map_neg, map_pow] at h0
    rw [h_loc_2874 o (σ.wt β.eta) (h_arg_6671 ()), h_loc_2874 o (σ.wt (β.top i e)) (mat_105 i e true),
      h_loc_2874 o (σ.wt (β.bot i e)) (mat_105 i e false), h_mem_1968] at h0
    have hb' : (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ σ.wt (β.bot i e) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ σ.wt β.eta) ^ (e.val + 1) := by
      rw [β.eq_zero_of_weight_gt_bound]
      ring
    rw [hb'] at h0
    have hK : (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ σ.wt β.eta) ^ (e.val + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hz o)) (pow_ne_zero _ (pow_ne_zero _ (hz o)))
    refine mul_right_cancel₀ hK ?_
    linear_combination h0
  have h_loc_9115 : ∀ i, ∃ u : Option (Fin (σ.eight_times_genus_sub_one * β.d)) → B[X][Y],
      (∀ j, σ.bivariate_weight_condition ev ξ υ G (Option.elim j (σ.wt (β.fifth_inclusion i)) fun e => σ.wt (β.exceptional_index_injection i e)) (u j)) ∧
      G σ.subfield_degree_condition_holds_1 ∣ N (σ.s σ.subfield_degree_condition_holds_1 0) ^ β.M -
        ∑ j, (Option.elim j (C (π - C (a i))) fun e => mat_105 i e true * mat_105 i e false) * u j := by
    intro i
    refine h.regular_polynomial_representation hB (w := fun j => Option.elim j (σ.wt (β.fifth_inclusion i)) fun e => σ.wt (β.exceptional_index_injection i e))
      (fun j => by cases j <;> exact σ.local_factor_pos _) _ _ (fun o => ?_)
    obtain ⟨α, hα, b, hb, hbz⟩ := (hS o).exists_resultant_bezout_coeffs (hE o).1 i (fun P hP => (hE o).2.2 P i hP)
      (c := σ.eight_times_genus_sub_one * β.d) (M := β.M) (by rw [(h o).integral_basis_comparison]; rfl)
      (v := fun e => σ.wt (β.top i e)) (b := fun e => σ.wt (β.exceptional_index_injection i e))
      (T := fun e => σ.local_binary_evaluation ev ξ υ G o (σ.wt (β.top i e)) (mat_105 i e true)) (D := fun e => σ.local_binary_evaluation ev ξ υ G o (σ.wt (β.bot i e)) (mat_105 i e false))
      (fun e => (huF i e true).2 o) (fun e => by rw [← β.eq_zero_of_weight_gt_bound]; exact (huF i e false).2 o)
      (fun e => h_loc_16560 o i e) (fun e Q hQ => h_arg_3536 i e o Q hQ) (fun e => hβ.four_mul_degree_add_four_le_weight i e)
      (fun e => by rw [← β.eq_zero_of_weight_gt_bound]; exact β.index_bound_eq i e)
    refine ⟨fun j => Option.elim j α b, fun j => ?_, ?_⟩
    · cases j
      · simp only [Option.elim]
        rw [β.pointwise_refl_eq]
        exact hα
      · exact hb _
    · have hsum : ∀ e : Fin (σ.eight_times_genus_sub_one * β.d),
          aevalAeval (ξ o) (υ o) ((mat_105 i e true * mat_105 i e false).map (mapRingHom (ev o))) *
            (b e * aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^
              (σ.wt (β.exceptional_index_injection i e) * σ.eight_times_genus_sub_one)) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ (4 * β.M) * (b e * (σ.local_binary_evaluation ev ξ υ G o (σ.wt (β.top i e)) (mat_105 i e true) * σ.local_binary_evaluation ev ξ υ G o (σ.wt (β.bot i e)) (mat_105 i e false))) := by
        intro e
        rw [Polynomial.map_mul, map_mul, h_loc_2874 o (σ.wt (β.top i e)), h_loc_2874 o (σ.wt (β.bot i e)), ten_101,
          ← β.index_bound_eq i e]
        ring
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [Finset.sum_congr rfl fun e _ => hsum e, ← Finset.mul_sum, Polynomial.map_pow, map_pow,
        h_loc_2874 o 4, h_mem_1968, ten_101, β.pointwise_refl_eq]
      linear_combination (aevalAeval (ξ o) (υ o) (derivative ((G σ.subfield_degree_condition_holds_1).map (mapRingHom (ev o)))) ^ σ.eight_times_genus_sub_one) ^ (4 * β.M) * hbz
  choose h_loc_23199 huB h_loc_15222 using h_loc_9115
  refine ⟨h_arg_6671 (), fun i e => mat_105 i e true, fun i e => mat_105 i e false, fun i e => h_loc_23199 i (some e), fun i => h_loc_23199 i none,
    h_loc_2330 (), fun i e => huF i e true, fun i e => huF i e false, fun i e => huB i (some e), fun i => huB i none,
    ?_, fun i e => ?_, fun i => ?_⟩
  · convert h_loc_23140 using 2
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · convert h_loc_10630 i e using 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    ring
  · have h1 := h_loc_15222 i
    rw [Fintype.sum_option] at h1
    simp only [Option.elim] at h1
    convert h1 using 3
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end PolynomialDegreeParameters

end w_arith.scalar_extension_condition_1
