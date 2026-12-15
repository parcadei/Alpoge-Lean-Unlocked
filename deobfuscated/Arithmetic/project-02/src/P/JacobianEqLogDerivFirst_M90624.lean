module
public import P.IntegralDifferentialBasis_M66931
import P.Jump_M35996
import P.EffectiveFormBoundMono_M83746
import P.AlgOfSizeMono_M11521
import P.LargeDegreePowerBounds_M52933

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (alg_111)

namespace valuation_bound_lift

theorem jacobian_eq_log_deriv_first (P : Pair) (u : Fin P.n → P.K) : P.der_117 u = exists_section_derivative_matrix P.aev_100 u / ∏ i, u i := by
  unfold Pair.der_117 exists_section_derivative_matrix
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem valuation_derivative_congr (P : Pair) (O : ValuationSubring P.K) {u : Fin P.n → P.K}
    (hu : ∀ l, O.valuation (u l) = 1) : O.valuation (P.der_117 u) = O.valuation (exists_section_derivative_matrix P.aev_100 u) := by
  rw [jacobian_eq_log_deriv_first, map_div₀, map_prod]
  simp [hu]

theorem integral_derivation_section {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K) (D : Fin n → Derivation ℚ K K)
    {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O) (hu : ∀ l, u l ∈ O) : exists_section_derivative_matrix D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : exists_section_derivative_matrix D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem system_condition_mono {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : polynomial_direction_condition_1 g z) :
    polynomial_direction_condition_1 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => alg_111 h (hw l), hgen⟩

theorem direction_condition_of_height_indices {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : height_index_condition g P T) :
    polynomial_direction_condition_1 (g + 1) (P.x ∘ T) :=
  ⟨h.2.1, (log_height_of_extension_laws.arity_le_of_height_index h).trans (Nat.le_succ g), P.M + 1, by have := h.1; omega, P.x,
    fun b => alg_111 (Nat.le_succ g) (h.2.2.1 b), P.integral_comparison_eq⟩

theorem bounded_monomial_one_1 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : Bounded_1 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end valuation_bound_lift

open valuation_bound_lift in
theorem valuation_bound_lift_holds : valuation_bound_lift := by
  intro h_finite_24 G G' hG hS hRb hSt g P T e s t b O u hR h_loc_20009 hu hunit
  obtain ⟨h_loc_24806, h_loc_6143, -, he, ht, hb, analytic_polynomial_condition_of_special_linear, hreg⟩ := hR
  obtain ⟨h_arg_13100, h_loc_16021⟩ := hu
  have hlo_168 := hG.1
  have height_linear_forms_le : ∀ i, g ≤ G^[i] g := fun i => hlo_168.le_iterate_of_growth i g
  have hg1 : ∀ i, 1 ≤ i → g + 1 ≤ G^[i] g := fun i hi => by have := hlo_168.add_le_iterate_succ_of_le_iterate_2 i g; omega
  have hn : P.n ≤ g := log_height_of_extension_laws.arity_le_of_height_index h_loc_24806
  let E := local_height_condition_28.reconstruction_field P T h_loc_24806.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have h_ne_zero_968 : exists_section_derivative_matrix P.aev_100 u ≠ 0 := fun h => h_loc_16021 (by rw [jacobian_eq_log_deriv_first, h, zero_div])
  obtain ⟨hind, D, h_le_2598, hchain⟩ := (h_finite_24 P.K P.n P.aev_100 u).2 h_ne_zero_968
  have h_loc_12675 := (h_finite_24 P.K P.n D u).1 h_le_2598
  obtain ⟨h_arg_6599, trace_bound_of_entry_bounds⟩ := hRb (g + 1) P.K P.n (P.x ∘ T) u (direction_condition_of_height_indices h_loc_24806) hind
    fun l => alg_111 (Nat.le_succ g) (h_arg_13100 l)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (hS.1 E g b b hb hb).2.2.2.2.2 m hm
  have extended_function_family : ∀ l, E.Inv_100 (G g) fun i => P.aev_100 l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn.trans (hlo_168.weight_lt_of_boundary_bound g).le, by rw [hcard]; exact hn.trans (hlo_168.weight_lt_of_boundary_bound g).le,
      fun i => ?_⟩
    change Alg_102 (G g) (P.x ∘ T) (P.aev_100 l (P.x (T i)))
    rw [h_loc_6143 i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have blo_104 : Alg_102 (G^[3] g) (P.x ∘ T) (exists_section_derivative_matrix P.aev_100 u) :=
    (hS.2.1 E (G (G g)) (Fin P.n)).2 (Matrix.of fun i j => P.aev_100 j (u i))
      (by rw [Fintype.card_fin]; exact hn.trans (height_linear_forms_le 2))
      fun i l => hS.2.2.2.2.2.2.2.1 E (G g) (P.aev_100 l) (u i) (extended_function_family l) (alg_111 (hlo_168.weight_lt_of_boundary_bound g).le (h_arg_13100 i))
  have hc : Alg_102 (G^[4] g) (P.x ∘ T) (b * exists_section_derivative_matrix P.aev_100 u ^ e) := by
    have hw : ∀ l, Alg_102 (G^[3] g) E.y (![b, exists_section_derivative_matrix P.aev_100 u] l) := by
      intro l
      fin_cases l
      · exact alg_111 (height_linear_forms_le 3) hb
      · exact blo_104
    have h_monic_17 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, exists_section_derivative_matrix P.aev_100 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * exists_section_derivative_matrix P.aev_100 u ^ e) =
        aeval ![b, exists_section_derivative_matrix P.aev_100 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hS.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw ⟨X 0 * X 1 ^ e, 1, bounded_monomial_one_1 _ h_monic_17 ?_,
      bounded_monomial_one_1 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hlo_168.add_le_iterate_succ_of_le_iterate_2 3 g
    omega
  have h_le_1961 : G (g + 1) ≤ G^[5] g :=
    (hlo_168.1 (hg1 4 (by norm_num))).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have hcu : Alg_102 (G^[5] g) u (b * exists_section_derivative_matrix P.aev_100 u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (trace_bound_of_entry_bounds (G^[4] g) (hg1 4 (by norm_num)) _).1 hc
  have htu : ∀ j, Alg_102 (G^[5] g) u (t j) := fun j =>
    alg_111 h_le_1961 ((trace_bound_of_entry_bounds (g + 1) le_rfl (t j)).1 (alg_111 (Nat.le_succ g) (ht j)))
  by_cases h_mem_2233 : ∃ x ∈ O, Alg_102 (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_loc_13692, hxs, j, hxj⟩ := h_mem_2233
    right
    have hxb : Alg_102 (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (trace_bound_of_entry_bounds _ ((hg1 6 (by norm_num)).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, h_mem_1263, uniform_points_of_torsion_orbit_sum⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ Alg_102 (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, alg_111 (hlo_168.iterate_le_size_add_mul (by norm_num) le_rfl) hxb⟩
      · have h_lt_943 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_loc_13692) hx1
        have hA := hS.1 E (G^[7] g) x x hxb hxb
        have h1 : Alg_102 (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have h_loc_21736 := hA.2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at h_loc_21736
          exact h_loc_21736
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_lt_943, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (hS.1 E (G^[8] g) 1 x h1 (alg_111 (hlo_168.iterate_le_size_add_mul (by norm_num) le_rfl) hxb)).1
    have h_loc_11524 : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have h_loc_16857 : exists_section_derivative_matrix P.aev_100 (Function.update u j y) = D j x * exists_section_derivative_matrix P.aev_100 u := by
      rw [hchain (Function.update u j y), h_loc_12675 j y, h_mem_1263]
    have hne_103 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.der_117 u) < O.valuation (P.der_117 (Function.update u j y)) := by
      rw [valuation_derivative_congr P O hunit, valuation_derivative_congr P O h_loc_11524, h_loc_16857, map_mul]
      have hpos : 0 < O.valuation (exists_section_derivative_matrix P.aev_100 u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_ne_zero_968
      simpa using mul_lt_mul_of_pos_right hne_103 hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, h_loc_11524, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using alg_111 (hG.le le_rfl (by norm_num : 9 ≤ 99)) uniform_points_of_torsion_orbit_sum
      · simpa [hl] using alg_111 (hG.le (height_linear_forms_le 0) (by norm_num)) (h_arg_13100 l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at h_mem_2233
    by_cases wed_100 : 1 ≤ O.valuation (b * P.der_117 u ^ e)
    · exact Or.inl wed_100
    exfalso
    push_neg at wed_100
    have hvc : O.valuation (b * exists_section_derivative_matrix P.aev_100 u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← valuation_derivative_congr P O hunit, ← map_pow, ← map_mul]
    have hOu : rationals_and_tuple_mem_valuation_subring O u := ⟨h_loc_20009.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', height_ratio_le, h_loc_24513, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * exists_section_derivative_matrix P.aev_100 u ^ e)
      (system_condition_mono h_le_1961 h_arg_6599) h_le_2598 hOu (mul_ne_zero analytic_polynomial_condition_of_special_linear (pow_ne_zero _ h_ne_zero_968)) hcu hvc h_mem_2233
    have h_loc_7496 : rationals_and_tuple_mem_valuation_subring O' t := ⟨fun q => by simpa using height_ratio_le.1 q, fun j => (hdom _ (htu j)).1 (h_loc_20009.2 j)⟩
    obtain ⟨u', h_loc_6528, hu'v⟩ := hreg O' height_ratio_le h_loc_7496
    have hc' := (hdom _ hcu).2 hvc
    have h_loc_5792 : O'.valuation (exists_section_derivative_matrix D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (integral_derivation_section O' D h_loc_24513 fun l => (O'.valuation_le_one_iff _).1 (h_loc_6528 l).le)
    have heq : O'.valuation (b * P.der_117 u' ^ e) =
        O'.valuation (b * exists_section_derivative_matrix P.aev_100 u ^ e) * O'.valuation (exists_section_derivative_matrix D u') ^ e := by
      rw [map_mul, map_pow, valuation_derivative_congr P O' h_loc_6528, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.der_117 u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h_loc_5792 e)) hc'
    exact absurd hu'v (not_le.2 hlt)


end w_arith.polynomial_submodule_integrality_condition
