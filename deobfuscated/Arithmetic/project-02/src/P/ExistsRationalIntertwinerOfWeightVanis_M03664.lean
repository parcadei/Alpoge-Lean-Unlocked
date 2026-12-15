import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace cone_polynomial_condition_1

lemma smul_eq_single_mul (c : ℂ) (x : ℂ⸨X⸩) : c • x = HahnSeries.single 0 c * x := by
  ext n; rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_zero_mul, smul_eq_mul]

lemma algebra_map_eq_single_zero_1 (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]

lemma smul_mul' (c : ℂ) (x y : ℂ⸨X⸩) : (c • x) * y = c • (x * y) := by
  rw [smul_eq_single_mul, smul_eq_single_mul, mul_assoc]

def fiber_reduction_term (n : ℤ) (y : ℂ⸨X⸩) : Prop := ∀ m < n, y.coeff m = 0

lemma fiber_reduction_iff_le_order {n : ℤ} {y : ℂ⸨X⸩} : fiber_reduction_term n y ↔ (n : WithTop ℤ) ≤ y.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact ⟨fun h j hj => h j (WithTop.coe_lt_coe.1 hj), fun h m hm => h m (WithTop.coe_lt_coe.2 hm)⟩

lemma fiber_reduction_mul {a b : ℤ} {x y : ℂ⸨X⸩} (hx : fiber_reduction_term a x) (hy : fiber_reduction_term b y) : fiber_reduction_term (a + b) (x * y) := by
  rw [fiber_reduction_iff_le_order] at *
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + b := WithTop.coe_add a b
    _ ≤ x.orderTop + y.orderTop := add_le_add hx hy
    _ ≤ (x * y).orderTop := HahnSeries.orderTop_add_le_mul

lemma fiber_reduction_sub {n : ℤ} {x y : ℂ⸨X⸩} (hx : fiber_reduction_term n x) (hy : fiber_reduction_term n y) : fiber_reduction_term n (x - y) := fun m hm => by
  rw [HahnSeries.coeff_sub, hx m hm, hy m hm, sub_zero]

lemma fiber_term_single (k : ℤ) (c : ℂ) : fiber_reduction_term k (HahnSeries.single k c) := fun _ hm =>
  HahnSeries.coeff_single_of_ne hm.ne

lemma coeff_laurent_derivative_2 (y : ℂ⸨X⸩) (n : ℤ) : (aev_100 y).coeff n = ((n : ℂ) + 1) * y.coeff (n + 1) := by
  simp only [aev_100, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast; ring

lemma derivative_order_pred {n : ℤ} {y : ℂ⸨X⸩} (h : fiber_reduction_term n y) : fiber_reduction_term (n - 1) (aev_100 y) := fun m hm => by
  rw [coeff_laurent_derivative_2, h (m + 1) (by omega), mul_zero]

lemma regular_derivative_of_regular {y : ℂ⸨X⸩} (h : fiber_reduction_term 0 y) : fiber_reduction_term 0 (aev_100 y) := fun m hm => by
  rw [coeff_laurent_derivative_2]
  rcases eq_or_lt_of_le (show m + 1 ≤ 0 by omega) with h1 | h1
  · rw [show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; ring, h1]; simp
  · rw [h (m + 1) h1, mul_zero]

lemma derivative_single (k : ℤ) (c : ℂ) :
    aev_100 (HahnSeries.single k c) = HahnSeries.single (k - 1) ((k : ℂ) * c) := by
  ext n
  rw [coeff_laurent_derivative_2, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

def exists_rational_intertwiner_of_weight_vanishing (y : ℂ⸨X⸩) : ℂ⸨X⸩ := HahnSeries.single 1 1 * aev_100 y

lemma coeff_euler_deriv (y : ℂ⸨X⸩) (n : ℤ) : (exists_rational_intertwiner_of_weight_vanishing y).coeff n = (n : ℂ) * y.coeff n := by
  rw [exists_rational_intertwiner_of_weight_vanishing, HahnSeries.coeff_single_mul, coeff_laurent_derivative_2, one_mul, sub_add_cancel]; push_cast; ring

lemma support_laurent_part_subset (y : ℂ⸨X⸩) : (exists_rational_intertwiner_of_weight_vanishing y).support ⊆ y.support := fun n hn => by
  rw [HahnSeries.mem_support] at *; rw [coeff_euler_deriv] at hn; exact right_ne_zero_of_mul hn

lemma quadratic_bracket_valuation_bound (x y : ℂ⸨X⸩) : exists_rational_intertwiner_of_weight_vanishing (x * y) = exists_rational_intertwiner_of_weight_vanishing x * y + x * exists_rational_intertwiner_of_weight_vanishing y := by
  ext m
  rw [HahnSeries.coeff_add, coeff_euler_deriv, HahnSeries.coeff_mul (x := x) (y := y),
    HahnSeries.coeff_mul_left' x.isPWO_support (support_laurent_part_subset x),
    HahnSeries.coeff_mul_right' y.isPWO_support (support_laurent_part_subset y), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  rw [coeff_euler_deriv, coeff_euler_deriv, ← hij.2.2]; push_cast; ring

lemma derivative_eq_shift_mul (y : ℂ⸨X⸩) : aev_100 y = HahnSeries.single (-1) 1 * exists_rational_intertwiner_of_weight_vanishing y := by
  rw [exists_rational_intertwiner_of_weight_vanishing, ← mul_assoc, HahnSeries.single_mul_single]; simp

lemma laurent_deriv_mul (x y : ℂ⸨X⸩) : aev_100 (x * y) = aev_100 x * y + x * aev_100 y := by
  rw [derivative_eq_shift_mul (x * y), derivative_eq_shift_mul x, derivative_eq_shift_mul y, quadratic_bracket_valuation_bound]; ring

lemma single_eq_smul_single_one (k : ℤ) (c : ℂ) :
    HahnSeries.single k c = c • HahnSeries.single k (1 : ℂ) := by
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma single_one_mul_single_neg_one_1 : HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma single_neg_one_mul_single_one : HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single 1 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma derivation_on_variable : aev_100 (HahnSeries.single (1 : ℤ) (1 : ℂ)) = 1 := by
  rw [derivative_single]; simp

lemma deriv_one_1 : aev_100 (1 : ℂ⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_one, derivative_single]; simp

lemma exists_sum_variables_mul (z : ℂ⸨X⸩) (N : ℤ) : ∃ (s : Finset ℤ) (t : ℂ⸨X⸩),
    z = ∑ k ∈ s, HahnSeries.single k (z.coeff k) + t ∧ fiber_reduction_term N t := by
  refine ⟨Finset.Ico z.order N, z - ∑ k ∈ Finset.Ico z.order N, HahnSeries.single k (z.coeff k),
    by abel, fun m hm => ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  by_cases h : m ∈ Finset.Ico z.order N
  · rw [Finset.sum_eq_single_of_mem m h
      (fun k _ hk => HahnSeries.coeff_single_of_ne (Ne.symm hk)), HahnSeries.coeff_single_same,
      sub_self]
  · rw [Finset.sum_eq_zero (fun k hk => HahnSeries.coeff_single_of_ne
      (fun e => h (by rw [e]; exact hk)))]
    rw [Finset.mem_Ico] at h
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), sub_zero]

section change
variable {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}

lemma projective_residue_value_smul (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  have e := Φ.commutes c
  rw [algebra_map_eq_single_zero_1] at e
  rw [smul_eq_single_mul, smul_eq_single_mul, map_mul Φ, e]

def laurent_linear_map (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ where
  toFun y := aev_100 (Φ y) - Φ (aev_100 y) * aev_100 (Φ (HahnSeries.single 1 1))
  map_add' x y := by simp only [map_add, add_mul]; abel
  map_smul' c y := by simp only [projective_residue_value_smul, map_smul, smul_mul', smul_sub, RingHom.id_apply]

lemma laurent_chain_rule (y : ℂ⸨X⸩) :
    laurent_linear_map Φ y = aev_100 (Φ y) - Φ (aev_100 y) * aev_100 (Φ (HahnSeries.single 1 1)) := rfl

lemma laurent_linear_map_mul (y z : ℂ⸨X⸩) : laurent_linear_map Φ (y * z) = laurent_linear_map Φ y * Φ z + Φ y * laurent_linear_map Φ z := by
  simp only [laurent_chain_rule, map_mul, laurent_deriv_mul, map_add]; ring

lemma laurent_linear_map_one : laurent_linear_map Φ 1 = 0 := by
  rw [laurent_chain_rule, map_one Φ, deriv_one_1, map_zero Φ, zero_mul, sub_zero]

lemma laurent_linear_map_uniformizer : laurent_linear_map Φ (HahnSeries.single 1 1) = 0 := by
  rw [laurent_chain_rule, derivation_on_variable, map_one Φ, one_mul, sub_self]

lemma fiber_reduction_of_unit_multiplier (h : has_unit_multiplier μ Φ) : fiber_reduction_term 1 (Φ (HahnSeries.single 1 1)) :=
  (h 1 _ (fiber_term_single 1 1)).1

lemma derivative_parameter_order_zero (h : has_unit_multiplier μ Φ) : fiber_reduction_term 0 (aev_100 (Φ (HahnSeries.single 1 1))) := by
  have := derivative_order_pred (fiber_reduction_of_unit_multiplier h); rwa [sub_self] at this

lemma image_uniformizer_ne_zero (h : has_unit_multiplier μ Φ) : Φ (HahnSeries.single 1 1) ≠ 0 := by
  intro h0
  have h1 := (h 1 (HahnSeries.single 1 1) (fiber_term_single 1 1)).2
  rw [h0, HahnSeries.coeff_single_same, mul_one, HahnSeries.coeff_zero] at h1
  exact (μ ^ (1 : ℤ)).ne_zero h1.symm

lemma laurent_map_inverse_uniformizer_eq_zero (h : has_unit_multiplier μ Φ) : laurent_linear_map Φ (HahnSeries.single (-1) 1) = 0 := by
  have e := laurent_linear_map_one (Φ := Φ)
  rw [← single_neg_one_mul_single_one, laurent_linear_map_mul, laurent_linear_map_uniformizer, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (image_uniformizer_ne_zero h)

lemma laurent_linear_map_pow_eq_zero {y : ℂ⸨X⸩} (hy : laurent_linear_map Φ y = 0) (n : ℕ) : laurent_linear_map Φ (y ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact laurent_linear_map_one
  | succ n ih => rw [pow_succ, laurent_linear_map_mul, ih, hy]; simp

lemma laurent_map_monomial_eq_zero (h : has_unit_multiplier μ Φ) (k : ℤ) (c : ℂ) : laurent_linear_map Φ (HahnSeries.single k c) = 0 := by
  rw [single_eq_smul_single_one, map_smul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have e : HahnSeries.single (n : ℤ) (1 : ℂ) = HahnSeries.single 1 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, laurent_linear_map_pow_eq_zero laurent_linear_map_uniformizer, smul_zero]
  · have e : HahnSeries.single (-(n : ℤ)) (1 : ℂ) = HahnSeries.single (-1) 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, laurent_linear_map_pow_eq_zero (laurent_map_inverse_uniformizer_eq_zero h), smul_zero]

lemma laurent_map_order_lower_bound (h : has_unit_multiplier μ Φ) {N : ℤ} {t : ℂ⸨X⸩} (ht : fiber_reduction_term N t) : fiber_reduction_term (N - 1) (laurent_linear_map Φ t) := by
  rw [laurent_chain_rule]
  have h1 : fiber_reduction_term (N - 1) (aev_100 (Φ t)) := derivative_order_pred (h N t ht).1
  have h2 : fiber_reduction_term (N - 1) (Φ (aev_100 t)) := (h (N - 1) _ (derivative_order_pred ht)).1
  have h3 := fiber_reduction_mul h2 (derivative_parameter_order_zero h)
  rw [add_zero] at h3
  exact fiber_reduction_sub h1 h3

lemma value_direct_sum_ge_log_card (h : has_unit_multiplier μ Φ) (y : ℂ⸨X⸩) :
    aev_100 (Φ y) = Φ (aev_100 y) * aev_100 (Φ (HahnSeries.single 1 1)) := by
  have e : laurent_linear_map Φ y = 0 := by
    refine HahnSeries.ext (funext fun m => ?_)
    obtain ⟨s, t, hz, ht⟩ := exists_sum_variables_mul y (m + 2)
    rw [hz, map_add, map_sum]
    simp only [laurent_map_monomial_eq_zero h, Finset.sum_const_zero, zero_add]
    exact laurent_map_order_lower_bound h ht m (by omega)
  rw [laurent_chain_rule, sub_eq_zero] at e; exact e

lemma residue_log_derivative_eq_one (σ τ : ℂ⸨X⸩) (h1 : fiber_reduction_term 1 σ) (h2 : fiber_reduction_term (-1) τ) (h3 : τ * σ = 1) :
    (τ * aev_100 σ).coeff (-1) = 1 := by
  have hσ : σ = HahnSeries.single 1 1 * (HahnSeries.single (-1) 1 * σ) := by
    rw [← mul_assoc, single_one_mul_single_neg_one_1, one_mul]
  have huv : (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ) = 1 := by
    calc (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ)
        = (HahnSeries.single 1 1 * HahnSeries.single (-1) 1) * (τ * σ) := by ring
      _ = 1 := by rw [single_one_mul_single_neg_one_1, h3, one_mul]
  have hd : aev_100 σ = HahnSeries.single (-1) 1 * σ +
      HahnSeries.single 1 1 * aev_100 (HahnSeries.single (-1) 1 * σ) := by
    conv_lhs => rw [hσ]
    rw [laurent_deriv_mul, derivation_on_variable, one_mul]
  have hu : fiber_reduction_term 0 (HahnSeries.single 1 1 * τ) := by
    have := fiber_reduction_mul (fiber_term_single 1 1) h2; rwa [add_neg_cancel] at this
  have wed_100 : fiber_reduction_term 0 (HahnSeries.single (-1) 1 * σ) := by
    have := fiber_reduction_mul (fiber_term_single (-1) 1) h1; rwa [neg_add_cancel] at this
  have hw := fiber_reduction_mul hu (regular_derivative_of_regular wed_100)
  rw [add_zero] at hw
  have key : τ * aev_100 σ = HahnSeries.single (-1) 1 +
      (HahnSeries.single 1 1 * τ) * aev_100 (HahnSeries.single (-1) 1 * σ) := by
    calc τ * aev_100 σ = (HahnSeries.single (-1) 1 * HahnSeries.single 1 1) *
          (τ * (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * (τ * HahnSeries.single 1 1 *
          aev_100 (HahnSeries.single (-1) 1 * σ)) := by rw [single_neg_one_mul_single_one, hd]; ring
      _ = HahnSeries.single (-1) 1 * ((HahnSeries.single 1 1 * τ) *
          (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * ((HahnSeries.single 1 1 * τ) *
          aev_100 (HahnSeries.single (-1) 1 * σ)) := by ring
      _ = _ := by rw [huv, single_neg_one_mul_single_one]; ring
  rw [key, HahnSeries.coeff_add, HahnSeries.coeff_single_same, hw (-1) (by norm_num), add_zero]

lemma residue_transformed_inverse_eq_one (h : has_unit_multiplier μ Φ) :
    (Φ (HahnSeries.single (-1) 1) * aev_100 (Φ (HahnSeries.single 1 1))).coeff (-1) = 1 :=
  residue_log_derivative_eq_one _ _ (fiber_reduction_of_unit_multiplier h) (h (-1) _ (fiber_term_single (-1) 1)).1
    (by rw [← map_mul Φ, single_neg_one_mul_single_one, map_one Φ])

lemma residue_transformed_power_eq_zero (h : has_unit_multiplier μ Φ) {k : ℤ} (hk : k ≠ -1) :
    (Φ (HahnSeries.single k 1) * aev_100 (Φ (HahnSeries.single 1 1))).coeff (-1) = 0 := by
  have hk' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have e : HahnSeries.single k (1 : ℂ) =
      aev_100 (HahnSeries.single (k + 1) (((k : ℂ) + 1)⁻¹)) := by
    rw [derivative_single, add_sub_cancel_right]; push_cast; rw [mul_inv_cancel₀ hk']
  rw [e, ← value_direct_sum_ge_log_card h, coeff_laurent_derivative_2]; norm_num

lemma residue_change_of_variable_1 (h : has_unit_multiplier μ Φ) (z : ℂ⸨X⸩) :
    (Φ z * aev_100 (Φ (HahnSeries.single 1 1))).coeff (-1) = z.coeff (-1) := by
  obtain ⟨s, t, hz, ht⟩ := exists_sum_variables_mul z 0
  have hst : ∀ k ∈ s, (Φ (HahnSeries.single k (z.coeff k)) *
      aev_100 (Φ (HahnSeries.single 1 1))).coeff (-1) =
      (HahnSeries.single k (z.coeff k)).coeff (-1) := by
    intro k _
    rw [single_eq_smul_single_one k (z.coeff k), projective_residue_value_smul, smul_mul', HahnSeries.coeff_smul,
      HahnSeries.coeff_smul]
    by_cases hk : k = -1
    · subst hk; rw [residue_transformed_inverse_eq_one h, HahnSeries.coeff_single_same]
    · rw [residue_transformed_power_eq_zero h hk, HahnSeries.coeff_single_of_ne (Ne.symm hk)]
  have htv := fiber_reduction_mul (h 0 t ht).1 (derivative_parameter_order_zero h)
  rw [add_zero] at htv
  rw [hz, map_add, map_sum, add_mul, Finset.sum_mul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_congr rfl hst, htv (-1) (by norm_num),
    ht (-1) (by norm_num)]

lemma derivative_product_mem_filtered_ring {g : ℕ} {C C' : FixedPairDecomposition ℂ g} (hI : C.OrderedFamilyIso C' μ Φ) {ω : ℂ⸨X⸩}
    (hω : ω ∈ filtered_piece_le_homogeneous_image C.ring) : Φ ω * aev_100 (Φ (HahnSeries.single 1 1)) ∈ filtered_piece_le_homogeneous_image C'.ring := by
  refine ⟨?_, fun y hy => ?_⟩
  · have := fiber_reduction_mul (hI.1 0 ω hω.1).1 (derivative_parameter_order_zero hI.1)
    rw [add_zero] at this; exact this
  · rw [← hI.2] at hy
    obtain ⟨frame_residual, hy0, rfl⟩ := Subalgebra.mem_map.1 hy
    have e : ((Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) frame_residual) = Φ frame_residual := rfl
    rw [e, ← mul_assoc, ← map_mul Φ, residue_change_of_variable_1 hI.1]
    exact hω.2 frame_residual hy0

end change

section has_100
variable {g : ℕ} {C : FixedPairDecomposition ℂ g}

lemma finite_pair_error_set (C : FixedPairDecomposition ℂ g) : (Set.ofPred (· ∈ C.card_mul_error_le)).Finite := C.card_mul_error_le.finite_toSet

lemma card_coordinate_extension (hV : C.theta_value_entry_nonvanishing) : (finite_pair_error_set C).toFinset.card = g := by
  have e : (finite_pair_error_set C).toFinset = C.card_mul_error_le := by ext; simp [Set.ofPred]
  rw [e, hV.card]

lemma gap_index_lt_card (hV : C.theta_value_entry_nonvanishing) (a : Fin g) : a.1 < (finite_pair_error_set C).toFinset.card := by
  rw [card_coordinate_extension hV]; exact a.2

lemma indicator_difference_mem (hV : C.theta_value_entry_nonvanishing) (a : Fin g) : localized_indicator_weight_sub_eq C a ∈ C.card_mul_error_le :=
  Nat.nth_mem_of_lt_card (finite_pair_error_set C) (gap_index_lt_card hV a)

lemma strict_mono_gap_sequence (hV : C.theta_value_entry_nonvanishing) : StrictMono (localized_indicator_weight_sub_eq C) := fun _ b hab =>
  Nat.nth_lt_nth_of_lt_card (finite_pair_error_set C) hab (gap_index_lt_card hV b)

lemma indicator_injective_1 (hV : C.theta_value_entry_nonvanishing) {a b : Fin g} (h : localized_indicator_weight_sub_eq C a = localized_indicator_weight_sub_eq C b) : a = b :=
  (strict_mono_gap_sequence hV).injective h

lemma range_eq_of_normalized_gap_basis (hV : C.theta_value_entry_nonvanishing) : Set.range (localized_indicator_weight_sub_eq C) = C.card_mul_error_le := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact indicator_difference_mem hV a
  · intro i hi
    have : i ∈ Nat.nth (· ∈ C.card_mul_error_le) '' Set.Iio (finite_pair_error_set C).toFinset.card := by
      rw [Nat.image_nth_Iio_card]; exact hi
    obtain ⟨n, hn, rfl⟩ := this
    exact ⟨⟨n, by rw [← card_coordinate_extension hV]; exact hn⟩, rfl⟩

lemma one_le_gap (hV : C.theta_value_entry_nonvanishing) (a : Fin g) : 1 ≤ localized_indicator_weight_sub_eq C a := (hV.range _ (indicator_difference_mem hV a)).1

lemma sum_gap_indices_eq_sum_gaps (hV : C.theta_value_entry_nonvanishing) : ∑ a, localized_indicator_weight_sub_eq C a = ∑ i ∈ C.card_mul_error_le, i := by
  have h_loc_2541 : Finset.univ.image (localized_indicator_weight_sub_eq C) = C.card_mul_error_le := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_eq_of_normalized_gap_basis hV]
  rw [← h_loc_2541, Finset.sum_image (fun a _ b _ h => indicator_injective_1 hV h)]

lemma coeff_gap_differential (C : FixedPairDecomposition ℂ g) (a : Fin g) (n : ℕ) : (weight_pairing_of_twisted_conjugacy C a).coeff (n : ℤ) =
    (if n + 1 = localized_indicator_weight_sub_eq C a then 1 else 0) - (C.f (n + 1)).coeff (-(localized_indicator_weight_sub_eq C a : ℤ)) := by
  rw [weight_pairing_of_twisted_conjugacy, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

lemma gap_basis_pairing_regular (C : FixedPairDecomposition ℂ g) (a : Fin g) : fiber_reduction_term 0 (weight_pairing_of_twisted_conjugacy C a) := fun m hm => by
  rw [weight_pairing_of_twisted_conjugacy, PowerSeries.coeff_coe, if_pos hm]

lemma coeff_gap_sub_one (hV : C.theta_value_entry_nonvanishing) (a b : Fin g) :
    (weight_pairing_of_twisted_conjugacy C a).coeff ((localized_indicator_weight_sub_eq C b : ℤ) - 1) = if a = b then 1 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, localized_indicator_weight_sub_eq C b = n + 1 := ⟨localized_indicator_weight_sub_eq C b - 1, by have := one_le_gap hV b; omega⟩
  have hz := hV.zero _ (indicator_difference_mem hV b)
  rw [hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, coeff_gap_differential, ← hn, hz,
    HahnSeries.coeff_zero, sub_zero]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (fun h => hab (indicator_injective_1 hV h.symm)), if_neg hab]

lemma residue_mul_basis_eq_sum (hV : C.theta_value_entry_nonvanishing) {ω : ℂ⸨X⸩} (hω : fiber_reduction_term 0 ω) {j : ℕ} (hj : j ∉ C.card_mul_error_le) :
    (C.f j * ω).coeff (-1) = ω.coeff ((j : ℤ) - 1) +
      ∑ a, ω.coeff ((localized_indicator_weight_sub_eq C a : ℤ) - 1) * (C.f j).coeff (-(localized_indicator_weight_sub_eq C a : ℤ)) := by
  have ht : fiber_reduction_term 1 (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(localized_indicator_weight_sub_eq C a : ℤ)) ((C.f j).coeff (-(localized_indicator_weight_sub_eq C a : ℤ))))) := by
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    by_cases hi : i ∈ C.card_mul_error_le
    · obtain ⟨b, rfl⟩ : ∃ b, localized_indicator_weight_sub_eq C b = i := by
        rw [← Set.mem_range, range_eq_of_normalized_gap_basis hV]; exact hi
      have h1 : (HahnSeries.single (-(j : ℤ)) (1 : ℂ)).coeff (-(localized_indicator_weight_sub_eq C b : ℤ)) = 0 :=
        HahnSeries.coeff_single_of_ne (by
          intro e; apply hj; have : localized_indicator_weight_sub_eq C b = j := by omega
          rw [← this]; exact hi)
      rw [h1, Finset.sum_eq_single b (fun a _ hab => HahnSeries.coeff_single_of_ne (by
          intro e; apply hab; apply indicator_injective_1 hV; omega)) (by simp),
        HahnSeries.coeff_single_same]
      ring
    · rw [hV.exists_optimal_coeff_minor j hj i hi, Finset.sum_eq_zero (fun a _ => HahnSeries.coeff_single_of_ne (by
          intro e; apply hi; have : i = localized_indicator_weight_sub_eq C a := by omega
          rw [this]; exact indicator_difference_mem hV a))]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, HahnSeries.coeff_single_same]; ring
      · rw [if_neg hij, HahnSeries.coeff_single_of_ne (by omega)]; ring
  have hsplit : C.f j * ω = (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(localized_indicator_weight_sub_eq C a : ℤ)) ((C.f j).coeff (-(localized_indicator_weight_sub_eq C a : ℤ)))) * ω +
      (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(localized_indicator_weight_sub_eq C a : ℤ)) ((C.f j).coeff (-(localized_indicator_weight_sub_eq C a : ℤ))))) * ω := by ring
  have hlo_166 := fiber_reduction_mul ht hω
  rw [hsplit, HahnSeries.coeff_add, hlo_166 (-1) (by norm_num), add_zero, add_mul, Finset.sum_mul,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - -(j : ℤ) = (j : ℤ) - 1 by ring]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HahnSeries.coeff_single_mul, mul_comm,
    show (-1 : ℤ) - -(localized_indicator_weight_sub_eq C a : ℤ) = (localized_indicator_weight_sub_eq C a : ℤ) - 1 by ring]

lemma span_mul_weight_eq (hV : C.theta_value_entry_nonvanishing) {x y : ℂ⸨X⸩} (hx : x ∈ Submodule.span ℂ (Set.range C.f))
    (hy : y ∈ Submodule.span ℂ (Set.range C.f)) : x * y ∈ Submodule.span ℂ (Set.range C.f) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hV.mul i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_comm, smul_mul', mul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul']; exact Submodule.smul_mem _ c hx

lemma ring_mem_span_gap_basis (hV : C.theta_value_entry_nonvanishing) {y : ℂ⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span ℂ (Set.range C.f) := by
  have hy' : y ∈ Algebra.adjoin ℂ (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have e : HahnSeries.single 0 r = r • C.f 0 := by rw [hV.one, smul_eq_single_mul, mul_one]
    rw [algebra_map_eq_single_zero_1, e]
    exact Submodule.smul_mem (Submodule.span ℂ (Set.range C.f)) r
      (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact span_mul_weight_eq hV hx hy

lemma residue_mul_eq_zero_of_gap_relations (hV : C.theta_value_entry_nonvanishing) {ω : ℂ⸨X⸩} (hω : fiber_reduction_term 0 ω) (hc : ∀ j ∉ C.card_mul_error_le, ω.coeff ((j : ℤ) - 1) +
    ∑ a, ω.coeff ((localized_indicator_weight_sub_eq C a : ℤ) - 1) * (C.f j).coeff (-(localized_indicator_weight_sub_eq C a : ℤ)) = 0) {y : ℂ⸨X⸩}
    (hy : y ∈ C.ring) : (y * ω).coeff (-1) = 0 := by
  have hs := ring_mem_span_gap_basis hV hy
  clear hy
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j ∈ C.card_mul_error_le
    · rw [hV.zero j hj, zero_mul]; rfl
    · rw [residue_mul_basis_eq_sum hV hω hj]; exact hc j hj
  | zero => rw [zero_mul]; rfl
  | add x y _ _ hx hy => rw [add_mul, HahnSeries.coeff_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_mul', HahnSeries.coeff_smul, hx, smul_zero]

lemma coeff_gap_expansion (hV : C.theta_value_entry_nonvanishing) (ω : ℂ⸨X⸩) (m : ℕ) :
    (∑ a, ω.coeff ((localized_indicator_weight_sub_eq C a : ℤ) - 1) • weight_pairing_of_twisted_conjugacy C a).coeff (m : ℤ) =
      if m + 1 ∈ C.card_mul_error_le then ω.coeff (m : ℤ)
      else -∑ a, ω.coeff ((localized_indicator_weight_sub_eq C a : ℤ) - 1) * (C.f (m + 1)).coeff (-(localized_indicator_weight_sub_eq C a : ℤ)) := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, coeff_gap_differential]
  split_ifs with h
  · obtain ⟨b, hb⟩ : ∃ b, localized_indicator_weight_sub_eq C b = m + 1 := by
      rw [← Set.mem_range, range_eq_of_normalized_gap_basis hV]; exact h
    rw [hV.zero _ h, Finset.sum_eq_single b]
    · rw [if_pos hb.symm, hb]; simp
    · intro a _ hab
      rw [if_neg (fun h' => hab (indicator_injective_1 hV (h'.symm.trans hb.symm)))]; simp
    · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_neg (fun h' => h (by rw [h']; exact indicator_difference_mem hV a))]; ring

lemma gap_basis_weight_pairing_formula (hV : C.theta_value_entry_nonvanishing) (ω : ℂ⸨X⸩) :
    ω ∈ filtered_piece_le_homogeneous_image C.ring ↔ ω = ∑ a, ω.coeff ((localized_indicator_weight_sub_eq C a : ℤ) - 1) • weight_pairing_of_twisted_conjugacy C a := by
  have hvb : fiber_reduction_term 0 (∑ a, ω.coeff ((localized_indicator_weight_sub_eq C a : ℤ) - 1) • weight_pairing_of_twisted_conjugacy C a) := fun m hm => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [HahnSeries.coeff_smul, gap_basis_pairing_regular C a m hm, smul_zero]
  constructor
  · rintro ⟨h0, h1⟩
    refine HahnSeries.ext (funext fun n => ?_)
    rcases lt_or_ge n 0 with hn | hn
    · rw [h0 n hn, hvb n hn]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeff_gap_expansion hV]
      split_ifs with h
      · rfl
      · have e := residue_mul_basis_eq_sum hV h0 h
        rw [h1 _ (Algebra.subset_adjoin ⟨m + 1, rfl⟩)] at e
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at e
        linear_combination -e
  · intro h
    have hc : ∀ n, ω.coeff n = (∑ a, ω.coeff ((localized_indicator_weight_sub_eq C a : ℤ) - 1) • weight_pairing_of_twisted_conjugacy C a).coeff n :=
      fun n => congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h
    have h0 : fiber_reduction_term 0 ω := fun m hm => (hc m).trans (hvb m hm)
    refine ⟨h0, fun y hy => residue_mul_eq_zero_of_gap_relations hV h0 ?_ hy⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h_lt_753
    · have e1 : ∀ a, (C.f 0).coeff (-(localized_indicator_weight_sub_eq C a : ℤ)) = 0 := fun a => by
        rw [hV.one, HahnSeries.coeff_one, if_neg]; have := one_le_gap hV a; omega
      simp only [e1, mul_zero, Finset.sum_const_zero, add_zero]
      exact h0 _ (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have e := hc m
      rw [coeff_gap_expansion hV, if_neg hj] at e
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e, neg_add_cancel]

end has_100

end cone_polynomial_condition_1


theorem cone_polynomial_condition_1 : polynomial_elimination_auxiliary_condition := by
  intro _ g C hV
  refine ⟨fun a b => cone_polynomial_condition_1.coeff_gap_sub_one hV a b, fun ω => cone_polynomial_condition_1.gap_basis_weight_pairing_formula hV ω,
    ⟨cone_polynomial_condition_1.sum_gap_indices_eq_sum_gaps hV, cone_polynomial_condition_1.strict_mono_gap_sequence hV, cone_polynomial_condition_1.range_eq_of_normalized_gap_basis hV⟩,
    fun C' μ Φ hI => ⟨cone_polynomial_condition_1.value_direct_sum_ge_log_card hI.1, fun ω hω => cone_polynomial_condition_1.derivative_product_mem_filtered_ring hI hω⟩⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
