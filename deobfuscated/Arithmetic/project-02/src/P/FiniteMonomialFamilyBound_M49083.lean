import P.InertiaActionOfFiniteOrder_M03287
import P.PowMulMemOfSpanMulLe_M45928

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100.PolynomialIdeal

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 Val Data_1
open CoprimeTripleSequence (split inertia_action_of_finite_order)
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finite_monomial_family_bound (V : ValuationSubring K) {c s x a : K} (hc : c ∈ V) (hx : x ≠ 0) (ha : a ≠ 0)
    (e : a = x ^ 8 - c * x ^ 6 - x ^ 2 + c) (h0 : V.valuation (6 * (1 - c ^ 3) ^ 2) = 1)
    (h1 : (1 / x) ^ 2 * (s * a) ∈ V) (h2 : (x * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) / a) ^ 2 * (s * a) ∈ V) : s ∈ V := by
  have aux {u : K} (hu : V.valuation u = 1) (h : u * s ∈ V) : s ∈ V := by
    rwa [← V.valuation_le_one_iff, map_mul, hu, one_mul, V.valuation_le_one_iff] at h
  by_cases h : x ∈ V
  · have h3 : s * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, V.valuation_le_one_iff]
      convert mul_mem h1 h2 using 1
      field_simp
    refine aux h0 ?_
    convert add_mem (mul_mem (mul_mem (pow_mul_mem_of_span_mul_le hc h).1 (pow_mem h 2)) h1) (mul_mem (pow_mul_mem_of_span_mul_le hc h).2 h3) using 1
    rw [← exists_integer_of_power_basis_exists_root c x, ← e]
    field_simp
  · have h3 := (V.mem_or_inv_mem x).resolve_left h
    have h4 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp ((V.valuation_le_one_iff x).not.mpr h))
    have h5 : c * x⁻¹ ^ 7 - x⁻¹ ^ 5 - c * x⁻¹ ∈ V := by apply_rules [sub_mem, mul_mem, pow_mem]
    refine aux (V.valuation.map_one_add_of_lt (x := x⁻¹ * (c * x⁻¹ ^ 7 - x⁻¹ ^ 5 - c * x⁻¹)) ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr h5)).trans_lt h4
    · convert mul_mem h1 (pow_mem h3 6) using 1
      rw [e]
      field_simp
      ring

theorem derivation_complexity_bound (X : Frame k K) (c : ℕ) :
    X.D (X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) = X.x * (8 * X.x ^ 6 - 6 * c * X.x ^ 4 - 2) := by
  simp only [map_add, map_sub, X.D.leibniz, X.D.leibniz_pow, X.hD, X.D.map_natCast, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem map_cubic_discriminant_factor (c : ℕ) : algebraMap k K (6 * (1 - c ^ 3) ^ 2) = 6 * (1 - c ^ 3) ^ 2 := by
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_natCast]

theorem gram_form_eq_quadratic_of_sum [IsCurveFunctionField k K] (cl : Bou_101) (has_deriv_at_linear_exp_action : TranscendentalPlaceData.valuation_extension_compatibility_1) (X : Frame k K) {y : K} (hy : y ≠ 0) {c : ℕ}
    (c1 : (6 * (1 - c ^ 3) ^ 2 * c : k) ≠ 0) (e : y ^ 2 = X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) :
    (y ^ 2)⁻¹ ∈ X.R (2 : ℕ) 0 := by
  refine (gap_basis_weight_pairing_formula cl).mpr fun Q => ?_
  obtain ⟨-, d1, d2⟩ := has_deriv_at_linear_exp_action k K X Q
  have hD := derivation_complexity_bound X c
  rw [← e, X.D.leibniz_pow] at hD
  generalize X.x = x at *
  by_cases h : Q.finrank_le_sum_local_contributions 0 x
  · have hx := (cl.field_algebra_condition_4 k K Q x).mpr h
    have hc := natCast_mem Q.R c
    have h1 : Q.finrank_le_sum_local_contributions 0 y := by
      have : y ^ 2 ∈ Q.R := by rw [e]; apply_rules [sub_mem, add_mem, mul_mem, pow_mem]
      rw [cl.field_algebra_condition_4, Q.filtration_iff_le_valuation (pow_ne_zero 2 hy), Q.valuation_exponent_pow cl.intermediate_field_polynomial_condition_holds_6 hy] at this
      exact .inr (by omega)
    obtain ⟨hp, hq⟩ := pow_mul_mem_of_span_mul_le hc hx
    have h2 : 6 * (1 - c ^ 3) ^ 2 - (x ^ 7 - c * x ^ 5 - x) * x * p (c : K) x ∈ Q.R ∧
        (x ^ 7 - c * x ^ 5 - x) * q (c : K) x * 2 ∈ Q.R := by
      constructor <;> apply_rules (maxDepth := 80) [sub_mem, mul_mem, pow_mem, one_mem, ofNat_mem]
    rw [cl.field_algebra_condition_4, cl.field_algebra_condition_4] at h2
    have h3 := Q.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (Q.constant_regular_at_place cl.field_algebra_condition (6 * (1 - c ^ 3) ^ 2 * c)⁻¹) (Q.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1
      (Q.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 h2.1 (Q.place_order_antitone (neg_nonpos.mpr (d1 h)) h1)) (Q.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 h2.2 (derivative_valuation_lower_bound cl X h1)))
    convert local_bound_pow_1 cl h3 2 using 1
    · ring
    rw [← inv_pow, map_inv₀]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hD
    rw [eq_inv_mul_iff_mul_eq₀ ((map_ne_zero _).mpr c1), mul_inv_eq_iff_eq_mul₀ hy, map_mul, map_cubic_discriminant_factor, map_natCast]
    linear_combination -(6 * (1 - c ^ 3) ^ 2 - (x ^ 7 - c * x ^ 5 - x) * x * p (c : K) x) * e +
      (x ^ 7 - c * x ^ 5 - x) * q (c : K) x * hD + (x ^ 7 - c * x ^ 5 - x) * x * exists_integer_of_power_basis_exists_root (c : K) x
  · have t := BaseChangeCompatibility.coordinate_pow_mem_of_homogeneous_system cl h
    have x0 : x ≠ 0 := fun e => h (.inl e)
    rw [Q.filtration_iff_le_valuation x0] at h
    have curve_point_bound_of_auxiliary_bounds := BaseChangeCompatibility.const cl (y := Q) c
    have h1 := (((((curve_point_bound_of_auxiliary_bounds.mul cl (t.pow cl 8)).fg_adjoin_and_is_transcendence_basis cl (t.pow cl 6)).fg_adjoin_and_is_transcendence_basis cl (curve_point_bound_of_auxiliary_bounds.mul cl (t.pow cl 2))).add cl
      (.const cl 1)).exi_104 cl (by simp)).1
    have h2 := d2 1 0 one_ne_zero
    simp only [one_smul, map_zero, add_zero] at h2
    have h3 := Q.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (local_bound_pow_1 cl (.inr (Q.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 x0).ge : Q.finrank_le_sum_local_contributions (-Q.valuation_pow_degree_le_of_total_degree_le x) x⁻¹) 8) h1
    refine Q.place_order_antitone (m := (8 : ℕ) * -Q.valuation_pow_degree_le_of_total_degree_le x + 0) (by omega) ?_
    convert h3 using 1
    rw [inv_pow x 8, ← mul_inv, e, map_natCast, map_one]
    congr 1
    field_simp
    ring

theorem plane_height_interpolation (cl : Bou_101) (has_deriv_at_linear_exp_action : TranscendentalPlaceData.valuation_extension_compatibility_1) (va : Val.EquivariantRadialContraction) (pl : valued_extension_condition.AbsoluteValueExtensionLaws) {F K : Type} [Field F]
    [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] {n g : ℕ} (P : GaloisEquivariantPlaneData F K n)
    (X : Frame base_field K) {y : K} (l : FinitePlace F) (top : adjoin base_field {X.x, y} = ⊤) (hy : y ≠ 0) {c : ℕ} (c0 : c ≠ 0)
    (curve_point_bound_of_auxiliary_bounds : 5 ∣ c) (e : y ^ 2 = X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) (rat : P.cartier_image_condition F X.x) (hl : l 5 < 1) :
    ¬finite_place_condition_at_indices P X g l 0 := by
  rintro ⟨G, T, h1, h2⟩
  obtain ⟨E, hE⟩ := pl.ext F
  obtain ⟨h2, h3⟩ := h2 (E.fin l) fun a => by rw [E.exists_finite_homogeneous_equations]
  have nat (n : ℕ) : E.fin l n ≤ 1 := (hE.fin l).apply_natCast_le_one (by simp) (by simp)
  rw [← E.exists_finite_homogeneous_equations, up, map_ofNat] at hl
  obtain ⟨β, hβ⟩ := va.valuation_compatibility_16 base_field _ nat
  generalize E.fin l = v at *
  have wed_100 (a) : v a = β a := congrFun hβ a
  replace nat (n : ℕ) : β n ≤ 1 := by exact_mod_cast wed_100 n ▸ nat n
  replace hl : β 5 < 1 := by exact_mod_cast wed_100 5 ▸ hl
  replace curve_point_bound_of_auxiliary_bounds : β c < 1 := by
    obtain ⟨d, rfl⟩ := curve_point_bound_of_auxiliary_bounds
    rw [Nat.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' (nat d)).trans_lt hl
  have h_loc_7277 : β 6 = 1 := by
    rw [show (6 : base_field) = 1 + 5 by norm_num]
    exact β.map_one_add_of_lt hl
  have unit : β (6 * (1 - c ^ 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, h_loc_7277, β.map_one_sub_of_lt (by rw [map_pow]; exact pow_lt_one' curve_point_bound_of_auxiliary_bounds three_ne_zero), one_pow, one_mul]
  have c1 : (6 * (1 - c ^ 3) ^ 2 * c : base_field) ≠ 0 :=
    mul_ne_zero (fun h => by rw [h, map_zero] at unit; exact zero_ne_one unit) (Nat.cast_ne_zero.mpr c0)
  have mem_subfield_of_algebraic_sequence : β 2 = 1 := le_antisymm (nat 2) (by
    rw [← h_loc_7277, show (6 : base_field) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right' (nat 3))
  have x0 : X.x ≠ 0 := by simpa using frame_ne_constant X 0
  have y2 := pow_ne_zero 2 hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun base_field).mp ((h1 2 le_rfl).1.ge (gram_form_eq_quadratic_of_sum cl has_deriv_at_linear_exp_action X hy c1 e))
  have int (j) : β (a j) ≤ 1 := by
    have : Nonempty (Fin (dim g 2)) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
    by_cases h0 : a i = 0
    · have := hi j
      rw [h0, map_zero, wed_100] at this
      exact_mod_cast this.trans zero_le_one
    classical
    obtain ⟨V, half_support_integral, paired_coordinate_map_2⟩ := h2 2 le_rfl (fun j => (a i)⁻¹ * a j) {X.x, y ^ 2}
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) (v.nonneg _)) ⟨i, by simp [h0]⟩
    simp only [mul_smul, ← Finset.smul_sum, ha] at paired_coordinate_map_2
    simp only [Algebra.smul_def, map_inv₀, ← mul_inv, div_inv_eq_mul] at paired_coordinate_map_2
    have h4 : V.valuation (algebraMap base_field K (6 * (1 - c ^ 3) ^ 2)) = 1 := by
      have h5 := (V.valuation_le_one_iff _).mpr ((half_support_integral (6 * (1 - c ^ 3) ^ 2)⁻¹).mpr (by rw [wed_100, map_inv₀, unit]; simp))
      rw [map_inv₀, map_inv₀, inv_le_one_iff₀] at h5
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((half_support_integral _).mpr (by rw [wed_100, unit]; simp))) (h5.resolve_left ?_)
      rw [le_zero_iff, map_eq_zero, map_eq_zero]
      exact left_ne_zero_of_mul c1
    rw [map_cubic_discriminant_factor] at h4
    have := (hi j).trans ((half_support_integral _).mp (finite_monomial_family_bound V (natCast_mem V c) x0 y2 e h4 (X.hD ▸ paired_coordinate_map_2 X.x (by simp))
      (by rw [← derivation_complexity_bound X c, ← e]; exact paired_coordinate_map_2 _ (by simp))))
    exact_mod_cast wed_100 _ ▸ this
  choose r hr using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (c : base_field) (n := m + 2) m.succ.succ_pos
  have auxiliary_height_bound : 0 < β c := (Valuation.pos_iff β).mpr (right_ne_zero_of_mul c1)
  have polynomial_comparison (m) : β (r m) ^ (m + 2) = β c := by rw [← map_pow, hr]
  have tendsto_inv_pow_at_top_zero (m) : 0 < β (r m) := pos_iff_ne_zero.mpr fun h => by simpa [h, auxiliary_height_bound.ne] using polynomial_comparison m
  have r1 (m) : β (r m) < 1 := (pow_lt_one_iff m.succ.succ_ne_zero).mp (polynomial_comparison m ▸ curve_point_bound_of_auxiliary_bounds)
  have := (cl.divisor_degree_1 base_field K X.x (frame_ne_constant X)).1
  choose μ hμ using fun m => (va.scaled_ball_mean_le_integral base_field K β X.x 0).1 (β (r m)) (tendsto_inv_pow_at_top_zero m)
    (fun h => (minpoly.mem_range_of_degree_eq_one base_field _ (IsAlgClosed.degree_eq_one_of_irreducible base_field
      (minpoly.irreducible h.isIntegral))).elim fun a ha => frame_ne_constant X a ha.symm) inferInstance
  have com_124 (m a) : μ m (algebraMap base_field K a) = β a := by
    have := hμ m (.C a)
    rw [Polynomial.aeval_C, (va.poly base_field β 0 (β (r m)) (tendsto_inv_pow_at_top_zero m)).const] at this
    exact_mod_cast this
  have core_condition_22 (m) : μ m c = β (r m) ^ (m + 2) := by rw [polynomial_comparison, ← com_124 m, map_natCast (algebraMap base_field K)]
  have homogeneous_relation_matrix (m) : μ m X.x = β (r m) := by
    have := hμ m (.X - .C 0)
    rw [(va.poly base_field β 0 (β (r m)) (tendsto_inv_pow_at_top_zero m)).lin] at this
    simpa using this
  have mem (m m' : ℕ) : X.x ^ (m + 2) / c ∈ {φ ∈ (μ m').valuationSubring | P.cartier_image_condition F φ} ↔ m' ≤ m := by
    rw [Set.mem_setOf_eq,
      and_iff_left (show P.cartier_image_condition F _ from fun γ hγ => by rw [map_div₀, map_pow, rat γ hγ, map_natCast]),
      Valuation.mem_valuationSubring_iff, map_div₀, map_pow, homogeneous_relation_matrix, core_condition_22, div_le_one₀ (pow_pos (tendsto_inv_pow_at_top_zero _) _),
      pow_le_pow_iff_right_of_lt_one₀ (tendsto_inv_pow_at_top_zero _) (r1 _), add_le_add_iff_right]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (T.preimage (fun m => {φ ∈ (μ m).valuationSubring | P.cartier_image_condition F φ})
    fun m _ m' _ h => le_antisymm ((mem m' m).mp (h.ge ((mem m' m').mpr le_rfl)))
      ((mem m m').mp (h.le ((mem m m).mpr le_rfl))))
  obtain ⟨_, -, -, -, h4⟩ := h3 (μ m).valuationSubring fun c => by
    rw [Valuation.mem_valuationSubring_iff, com_124, wed_100]
    exact NNReal.coe_le_coe.symm
  have weighted_irreducibility_bounds : y ^ 2 ∈ base_field⟮X.x⟯ := by
    have := mem_adjoin_simple_self base_field X.x
    rw [e]
    apply_rules [sub_mem, add_mem, mul_mem, pow_mem, _root_.natCast_mem]
  have h5 (u) : μ m (X.x * X.D u) ≤ μ m u := by
    obtain ⟨p, hp, q, hq, rfl⟩ := split top weighted_irreducibility_bounds u
    refine inertia_action_of_finite_order (X.x • X.D) (μ m) _ (by rw [← mem_subfield_of_algebraic_sequence, ← com_124 m, map_ofNat (algebraMap base_field K)]) (fun a ha => ?_) hp
      (by rw [mul_pow]; exact mul_mem (pow_mem hq 2) weighted_irreducibility_bounds)
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, homogeneous_relation_matrix]
    exact_mod_cast FieldValuationTower.exists_finset_valuation_bound_of_mem_adjoin va.poly X β 0 (ρ := β (r m)) (tendsto_inv_pow_at_top_zero m) _ (hμ m) a ha
  have abv_100 : μ m (X.x ^ 2 * (y ^ 2)⁻¹) < 1 := by
    rw [← ha, Finset.mul_sum]
    refine (μ m).map_sum_lt one_ne_zero fun j _ => ?_
    obtain ⟨c, hc, u, hu⟩ := (h4 (by simpa using hm)).2 j (Nat.zero_le _)
    rw [hu, Algebra.smul_def, show ∀ A : K, X.x ^ 2 * (A * (c * (X.D u / u) ^ 2)) = A * ((X.x * X.D u / u) ^ 2 * c) from
      fun _ => by ring, map_mul, map_mul, com_124, map_pow, map_div₀]
    exact ((mul_le_of_le_one_left' (int j)).trans (mul_le_of_le_one_left' (pow_le_one'
      (div_le_one_of_le₀ (h5 u) zero_le) 2))).trans_lt
      ((Valuation.isEquiv_valuation_valuationSubring (μ m)).lt_one_iff_lt_one.mpr hc)
  rw [map_mul, map_inv₀, mul_inv_lt_iff₀ ((Valuation.pos_iff _).mpr y2), one_mul, map_pow, homogeneous_relation_matrix, e] at abv_100
  have h7 (n : ℕ) (h : 2 ≤ n) : β (r m) ^ n ≤ β (r m) ^ 2 := pow_le_pow_right_of_le_one' (r1 m).le h
  refine abv_100.not_ge ((μ m).map_add_le ((μ m).map_sub_le ((μ m).map_sub_le ?_ ?_) ?_) ?_) <;>
    simp only [map_mul, map_pow, homogeneous_relation_matrix, core_condition_22, ← pow_add] <;> exact h7 _ (by omega)

end w_arith.ValuedFieldExtensions_5.wit_100.PolynomialIdeal
