import P.IntegralPolynomialExtensionLemma_M96875
import P.NumberFieldIdealConditionHolds_M95579
import P.MemBinaryPadicWeightFiltrationOfLe_M92991
import P.VojtaConjectureHolds_M16670

noncomputable section
namespace w_arith.Variants_1.number_field_valuation_comparison_condition_1
open NumberField Module w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open AbcStatement_1 (ht)

namespace polynomial_condition_of_effective_lift

variable {F : Type} [Field F] [NumberField F]

theorem one_le_logarithmic_field_height (F : Type) [Field F] [NumberField F] : 1 ≤ logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := log_discriminant_nonneg_3 F
  unfold logarithmic_field_height
  nlinarith

theorem height_mul_le_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← height_bound_with_error.arithmetic_coordinate_condition.number_ring_ideal_condition.finrank_mul_height_eq_place_sum, ← height_bound_with_error.arithmetic_coordinate_condition.number_ring_ideal_condition.finrank_mul_height_eq_place_sum,
    ← height_bound_with_error.arithmetic_coordinate_condition.number_ring_ideal_condition.finrank_mul_height_eq_place_sum, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← height_bound_with_error.arithmetic_coordinate_condition.number_ring_ideal_condition.finrank_mul_height_eq_place_sum, ← height_bound_with_error.arithmetic_coordinate_condition.number_ring_ideal_condition.finrank_mul_height_eq_place_sum] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

theorem height_div_le_2 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (height_mul_le_2 x y⁻¹).trans_eq (by rw [(height_bound_with_error.arithmetic_coordinate_condition.number_field_ideal_condition_holds_1 F).1 y])

theorem modular_size_mul_le (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := ((w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F).2 x y).1

theorem height_pow_le_mul (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  induction n with
  | zero =>
    have h := ((w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, w_arith.derivation_finset_prod]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [modular_size_mul_le (x ^ n) x]

theorem height_sum_le_add_card {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, lie_hom_of_commutator (g i) ≤ B) :
    lie_hom_of_commutator (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, w_arith.derivation_finset_prod, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (lie_hom_of_commutator (g a)) (lie_hom_of_commutator (∑ i ∈ s, g i)) ≤ B + s.card :=
        max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith

theorem finite_support_log_rational_place_norm {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]

theorem reindexed_product_le_square_bound {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s)
    (he : 0 ≤ e)
    (lie_bracket_eq_zero_of_ne : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 lie_bracket_eq_zero_of_ne he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith

theorem finite_place_pos_of_ne_zero (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))

omit [NumberField F] in
theorem infinite_place_pos_of_ne_zero_1 (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))

theorem finite_place_ratio_bound {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F}
    (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (height_ratio_le : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S,
        -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (finite_support_log_rational_place_norm hU).toFinset ∪
      (finite_support_log_rational_place_norm hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (finite_support_log_rational_place_norm (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have h_loc_25162 : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have h_loc_4270 : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (finite_support_log_rational_place_norm (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ h_loc_4270,
    finsum_eq_sum_of_support_subset _ h_loc_25162]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := height_ratio_le w
    have hU' := finite_place_pos_of_ne_zero w hU
    have hn' := finite_place_pos_of_ne_zero w (hn (b w))
    have hβ' := finite_place_pos_of_ne_zero w (hβ (b w))
    have h_ne_zero_973 := finite_place_pos_of_ne_zero w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow,
      Real.log_mul hβ'.ne' h_ne_zero_973.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by
            rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw =>
          (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => exists_ad_nilpotent_eigenvector_of_row_pairings w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr

theorem log_parameter_lower_bound {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hE : 1 ≤ E)
    (h_le_6873 : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J +
        ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have h_loc_16021 : 0 ≤ J := by linarith
  have h_loc_1940 : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have h_le_5147 : (1 : ℝ) ≤ A + 2 := by linarith
  have galois_compatibility_of_surjective_hom : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have h_loc_23523 : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := reindexed_product_le_square_bound hA hA' hp hps hk galois_compatibility_of_surjective_hom hc hcc
  have dot_product_singleton_words := reindexed_product_le_square_bound hA hA' hp hps zero_le_one h1s zero_le_one h_loc_23523
  have ad_cube_apply_eq_ad_apply := reindexed_product_le_square_bound zero_le_one h_le_5147 hp hps zero_le_one h1s hc hcc
  have number_field_polynomial_data_2 := reindexed_product_le_square_bound zero_le_one h_le_5147 hp hps hp hps zero_le_one h_loc_23523
  have core_condition_22 := reindexed_product_le_square_bound zero_le_one h_le_5147 hp hps hp hps hc hcc
  have linear_independence_eq := reindexed_product_le_square_bound zero_le_one h_le_5147 hp hps zero_le_one h1s zero_le_one h_loc_23523
  have analytic_compatibility := reindexed_product_le_square_bound zero_le_one h_le_5147 zero_le_one h1s zero_le_one h1s zero_le_one h_loc_23523
  have number_field_eq := reindexed_product_le_square_bound zero_le_one h_le_5147 hk galois_compatibility_of_surjective_hom zero_le_one h1s hc hcc
  rw [← hK] at m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 linear_independence_eq analytic_compatibility number_field_eq
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left h_le_6873 (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left h_le_6873 (by positivity)
  have spe_100 : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have finite_prime_condition_of_max_valuation_diff : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left h_le_6873 (by positivity)
  have integral_polynomial_hypothesis_of_aux_conditions : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have derivation_coordinate_eq_sum := mul_le_mul_of_nonneg_right m1 h_loc_16021
  have deriv_eq_sub_base_value := mul_le_mul_of_nonneg_right dot_product_singleton_words h_loc_16021
  have tensor_valuation_bound := mul_le_mul_of_nonneg_right ad_cube_apply_eq_ad_apply h_loc_16021
  have coordinate_ratio_bound := mul_le_mul_of_nonneg_right number_field_polynomial_data_2 h_loc_16021
  have h_loc_22924 := mul_le_mul_of_nonneg_right core_condition_22 h_loc_16021
  have h_loc_21479 := mul_le_mul_of_nonneg_right linear_independence_eq h_loc_16021
  have h_loc_14532 := mul_le_mul_of_nonneg_right analytic_compatibility h_loc_16021
  have h_loc_7151 := mul_le_mul_of_nonneg_right number_field_eq h_loc_16021
  have f2 := mul_le_mul_of_nonneg_right dot_product_singleton_words h_loc_1940
  have bracket_map_of_fixed_vector := mul_le_mul_of_nonneg_right linear_independence_eq h_loc_1940
  have trace_matrix_mul_vec_eq_zero := mul_le_mul_of_nonneg_right analytic_compatibility h_loc_1940
  have g2 : A * 1 * 1 * 1 ≤ K := reindexed_product_le_square_bound hA hA' zero_le_one h1s zero_le_one h1s zero_le_one h_loc_23523
  have h_loc_24544 := mul_le_mul_of_nonneg_right g2 h_loc_1940
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end polynomial_condition_of_effective_lift

open polynomial_condition_of_effective_lift in
theorem arithmetic_polynomial_relation_holds : polynomial_condition_of_effective_lift := by
  classical
  intro hden hdom h_loc_22746 ζ φ _ _ A C F _ _ J z β a b blo_104 hz hβ hzb hza
  have number_field_polynomial_4 := one_le_logarithmic_field_height F
  have hJ1 : 1 ≤ J := number_field_polynomial_4.trans blo_104
  have h_loc_16021 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have h_loc_4856 : C ≤ max C 0 := le_max_left _ _
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have bounded_integral_weighted_coeff : ∀ f i, ht (z f i) ≤ max C 0 * J :=
      fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right h_loc_4856 h_loc_16021)
  have h_le_8613 : ∀ f, ht (β f) ≤ max C 0 * J :=
      fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right h_loc_4856 h_loc_16021)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have h_le_4598 : ∀ f, ∑ i, ht (z f i) + 2 * logarithmic_field_height F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bounded_integral_weighted_coeff f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w h_loc_16518 h_arg_6968 h_finite_83 using fun f => hden F ζ (z f) ν (h_le_4598 f)
  have form_nonneg_of_mem : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (h_loc_16518 f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, h_arg_6131⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have h_loc_10688 : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 :=
      fun f => div_ne_zero (pow_ne_zero _ (form_nonneg_of_mem f true)) (hβ f).1
  have h_le_3767 : Θ ≠ 0 := by
    intro h0
    have h := h_arg_6131 v₀ (a v₀)
    rw [h_loc_10688, h0, map_zero] at h
    exact (infinite_place_pos_of_ne_zero_1 v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, h_loc_10578, first_period_eq, h_arg_11780, hlist, h_loc_19620, h_arg_4826⟩ :=
    h_loc_22746 F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have h_loc_19490 : (U : F) ≠ 0 := fun h => h_loc_10578 (by exact_mod_cast h)
  obtain ⟨finset_spec, h_lt_557⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have h_le_8487 : ∑ f, ht ((β f)⁻¹) + 2 * logarithmic_field_height F ≤ finset_spec := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((height_bound_with_error.arithmetic_coordinate_condition.number_field_ideal_condition_holds_1 F).1 (β f)).trans_le (h_le_8613 f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [h_lt_557]; nlinarith
  obtain ⟨D, q, h_ne_zero_248, -, -⟩ := hden F φ (fun f => (β f)⁻¹) finset_spec h_le_8487
  have hD0 : (D true : F) ≠ 0 := fun h => (h_ne_zero_248 true).1 (by exact_mod_cast h)
  have h_loc_20711 : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((h_ne_zero_248 true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have h_le_4280 : 0 ≤ (Fintype.card φ + 2 : ℝ) * logarithmic_field_height F + A * ν + finset_spec := by
    have : 0 ≤ finset_spec := by rw [h_lt_557]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ logarithmic_field_height F := by linarith
    positivity
  have h_le_4714 : lie_hom_of_commutator (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * logarithmic_field_height F + A * ν + finset_spec) + Fintype.card φ := by
    have h := height_sum_le_add_card Finset.univ (fun f => y f * n f true ^ A * q true f) h_le_4280 fun f _ => by
      have h1 := modular_size_mul_le (y f * n f true ^ A) (q true f)
      have h2 := modular_size_mul_le (y f) (n f true ^ A)
      have h3 := height_pow_le_mul (n f true) A
      have h4 : (A : ℝ) * lie_hom_of_commutator (n f true) ≤ A * ν :=
          mul_le_mul_of_nonneg_left (h_loc_16518 f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((h_ne_zero_248 true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have h_le_5266 : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * logarithmic_field_height F + A * ν + finset_spec + Fintype.card φ) +
      finset_spec := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [h_loc_20711]; field_simp
    rw [hq]
    have h1 := height_div_le_2 ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := w_arith.V.is_adapted_family.ht_coe_le (∑ f, y f * n f true ^ A * q true f)
    have h3 := w_arith.V.is_adapted_family.ht_coe_le (D true)
    linarith [(h_ne_zero_248 true).2.1]
  have h_loc_4127 : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := height_div_le_2 ((n f false : F) ^ A) (β f * Θ)
    have h2 := height_mul_le_2 (β f) Θ
    rw [ht_pow] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((w_arith.V.is_adapted_family.ht_coe_le _).trans (h_loc_16518 f false).2.1) (Nat.cast_nonneg A)
    linarith [h_le_8613 f]
  have h_loc_3639 : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * logarithmic_field_height F ≤
      Fintype.card φ * (A * ν + max C 0 * J +
          (((Fintype.card φ + 2 : ℝ) * logarithmic_field_height F + A * ν + finset_spec +
        Fintype.card φ) + finset_spec)) + (Fintype.card φ + 5) * logarithmic_field_height F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤
          A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * logarithmic_field_height F +
        A * ν + finset_spec + Fintype.card φ) + finset_spec) by linarith [h_loc_4127 f, h_le_5266])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, h_loc_1336, polynomial_extension, h_loc_11136⟩ := log_parameter_lower_bound (Nat.cast_nonneg A)
      (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 number_field_polynomial_4 blo_104
  have analytic_extension_condition_14 : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (polynomial_family_size_bound ζ φ A C : ℝ) := by
    unfold polynomial_family_size_bound
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have h_loc_8441 := mul_le_mul_of_nonneg_right analytic_extension_condition_14 h_loc_16021
  have h_loc_24907 := mul_le_mul_of_nonneg_right analytic_extension_condition_14 (by linarith : (0 : ℝ) ≤ logarithmic_field_height F)
  have h_mem_2103 : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), lie_hom_of_commutator x ≤ polynomial_family_size_bound ζ φ A C * J :=
      fun x hx => by
    have h := hlist x hx
    rw [hν, h_lt_557] at h_loc_3639
    linarith
  have h_le_7292 := h_mem_2103 U List.mem_cons_self
  have h_loc_3643 := h_mem_2103 μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h_le_6418 : ∀ f, lie_hom_of_commutator (g f) ≤ polynomial_family_size_bound ζ φ A C * J := fun f => h_mem_2103 (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) :=
      fun v => by
    have h := h_arg_6131 v (a v)
    rw [h_loc_10688] at h
    have h_loc_21909 := infinite_place_pos_of_ne_zero_1 v (form_nonneg_of_mem (a v) true)
    have h_loc_23535 := infinite_place_pos_of_ne_zero_1 v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) h_loc_23535.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (h_arg_6968 (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have h_loc_2456 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_loc_4796 : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F,
      v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456] at h
    linarith
  have h_loc_23604 := finite_place_ratio_bound A (finrank ℚ F * (2 * logarithmic_field_height F)) b h_loc_19490 h_le_3767 (fun f => form_nonneg_of_mem f false)
    (fun f => (hβ f).1) (fun w => h_arg_4826 w (b w))
    (fun f S hS => h_finite_83 f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have h_loc_16544 := height_bound_with_error.arithmetic_coordinate_condition.ideal_norm_condition_holds F (U : F) h_loc_19490
  have h_loc_20513 := height_bound_with_error.arithmetic_coordinate_condition.ideal_norm_condition_holds F Θ h_le_3767
  have mul_map_div_of_fixed : w_arith.derivation_finset_prod (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F).2 U U).2.2.2.2.2.2.2.1 h_loc_10578
  have hlo_102 : w_arith.V.place_selection_height β a b ≤ w_arith.derivation_finset_prod
      (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * logarithmic_field_height F := by
    unfold w_arith.V.place_selection_height
    linarith
  have h_le_1104 : w_arith.V.place_selection_height β a b / finrank ℚ F ≤
      w_arith.derivation_finset_prod (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * logarithmic_field_height F := by
    rw [div_le_iff₀ has_matrix_derivative_at_ratio]
    have e : w_arith.derivation_finset_prod (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = w_arith.derivation_finset_prod (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ has_matrix_derivative_at_ratio.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * logarithmic_field_height F, fun f s => h_loc_16518 f s,
    fun f => ⟨hy f, h_le_6418 f⟩, ?_, ?_, h_loc_10578, h_le_7292, first_period_eq, ?_, h_loc_3643, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact h_le_3767
  · rw [← hΘ, h_loc_19620]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f,
        (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, h_le_3767]
    rw [← h]; ring
  · unfold w_arith.AllDegreesForm_1.log_residue_norm
    linarith

end w_arith.Variants_1.number_field_valuation_comparison_condition_1
