import P.EvalWeightedHomogeneousScale_M33132
import P.PeriodSeriesRelation_M14948
import P.RadicalMapMaximalIdealOfReducedFibers_M83655
import P.EvalNestedClearDenominators_M04107
import P.EffectiveFormBoundMono_M79487
import P.MajorantIterateMono_M58209
import P.OneLeLogarithmicFieldHeight_M46998
import P.HeightMulLe_M45145
import P.TraceConstantPos_M24834
import P.SumMapProductsFactor_M84622
import P.OneLeHeight_M60499
import P.ValuativeRankOneBounds_M81933

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.FixedDegree_1.fixed_degree_place_criterion.MarkedSubalgebraFamily
open AbcStatement_1 (ht)

private theorem finite_place_rank_bound {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι}
    {κ₁ : FinitePlace F → ValuativeRankOneBounds ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (infinite_place_bounds_1 v).e l → v (x l) ≤ 1) ∧ ((infinite_place_bounds_1 v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact finite_place_bounds_of_exponent_sign v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem global_place_rank_bound {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι}
    {κ₁ : FinitePlace F → ValuativeRankOneBounds ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact finite_place_bounds_of_exponent_sign w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact finite_place_bounds_of_exponent_sign w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem log_height_eq_finrank_mul_height {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem number_field_finite_bound_1 : place_selection_height_lower_bound := by
  intro F ι φ _ _ _ _ K D W x J u infinite_place_bounds_1 κ₁ S sh a b l₁ e t hx hK ha hb
  have key := place_partition_product_estimate (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using finite_place_rank_bound hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using global_place_rank_bound hx hK w l₁)
  rw [key, log_height_eq_finrank_mul_height]
  exact le_of_eq (by ring)

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

theorem fixed_degree_place_criterion_holds : fixed_degree_place_criterion :=
  fixed_degree_place_of_polynomial_conditions polynomial_elimination_condition_holds_9 finite_place_coordinates_bounded block_matrix_transfer_holds arithmetic_polynomial_estimate_holds number_field_polynomial_finset_bound
    (height_bound_of_absolute_irreducibility polynomial_height_condition_is_satisfied absolute_irreducibility multivariate_height_estimate algebraic_set_property
        arithmetic_polynomial_degree_condition_holds polynomial_locus_holds
      polynomial_matrix_estimate exists_projective_point_1 exists_affine_point infinite_place_coordinates_bounded polynomial_constraint_holds
      (fun _ => exists_nonsingular_point) (fun _ => uniform_real_growth_condition_holds) reduction_hypothesis_holds neg_log_sum_le_twice_degree_mul_height_sum number_field_polynomial_condition_holds_3
          number_field_finite_bound_1)

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1 w_arith.One
open AbcStatement_1 (ht)

namespace relative_abc_fixed_degree_reduction

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_1 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤
    height_1 c := by
  unfold height_1
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_of_number_field (c i)]

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem polynomial_size_bounds_mono_2 {σ : Type} {r : ℕ} {𝓛 : PointedFieldExtension σ r} {g g' : ℕ} (h : g ≤ g') (hL : 𝓛.Pol_100 g) :
    𝓛.Pol_100 g' :=
  ⟨hL.1.trans h, fun i => effective_form_bound_mono h (hL.2.1 i), fun i => effective_form_bound_mono h (hL.2.2 i)⟩

theorem bounded_field_coordinates_zero {F : Type} [Field F] [NumberField F] {s : ℕ} (t : Fin s → F) (i : Fin s)
    (exc_101 : t i = 0)
    {g : ℕ} (hg : 1 ≤ g) {h : ℝ} (hh : 0 ≤ h) : bounded_field_coordinates g h t := by
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact hg, fun α => ?_, by simpa using exc_101⟩
  classical
  rw [coeff_X]
  split_ifs
  · simpa [ht, Height.logHeight₁_one] using hh
  · simpa [ht, Height.logHeight₁_zero] using hh

theorem height_bound_of_local_bounds {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F)
    {G X : ℝ} (hX : 0 ≤ X)
    (hG : matrix_coordinate_bound x V G) (hfin : ∀ w, finite_place_vector_condition w x (V 0))
    (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1 := by
  obtain ⟨S, o, o', -, hsum, hC⟩ := hG
  set N : ℕ := ⌈Real.exp X⌉₊ with h_loc_22791
  have h_le_5400 : 1 ≤ Real.exp X := Real.one_le_exp hX
  have h_le_6489 : Real.exp X ≤ N := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N := h_le_5400.trans h_le_6489
  have h_loc_19165 : (N : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_loc_13710 : ∀ w ∈ S, o w ≤ 0 := by
    intro w _
    have := (hC 1 (by simp)).1 w (fun a => by rw [Fin.eq_zero a, Matrix.one_mul]; exact hfin w)
    simpa using this
  have hNF : (N : F) ≠ 0 := by exact_mod_cast
                                 (show N ≠ 0 by exact_mod_cast (show (0 : ℝ) < N by linarith).ne')
  have h_loc_22637 : ∀ w : InfinitePlace F, o' w ≤ Real.log N := by
    intro w
    have dif_105 : (Matrix.of fun _ _ => (N : F)⁻¹ : Matrix (Fin 1) (Fin 1) F).det = (N : F)⁻¹ := by
      rw [Matrix.det_unique]; rfl
    have key := (hC (Matrix.of fun _ _ => (N : F)⁻¹) (by rw [dif_105]; exact inv_ne_zero hNF)).2 w
        (fun a l => by
      rw [Fin.eq_zero a, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, mul_div_assoc,
          map_mul, map_inv₀,
        InfinitePlace.map_natCast]
      calc (N : ℝ)⁻¹ * w (V 0 l / x l) ≤ (N : ℝ)⁻¹ * Real.exp X := by gcongr; exact hinf w l
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith))
    rwa [dif_105, map_inv₀, InfinitePlace.map_natCast, Real.log_inv, neg_neg] at key
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum' : (finrank ℚ F : ℝ) * G ≤ finrank ℚ F * Real.log N := by
    calc (finrank ℚ F : ℝ) * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w := hsum
      _ ≤ 0 + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log N := by
          gcongr with w
          · exact Finset.sum_nonpos h_loc_13710
          · exact h_loc_22637 w
      _ = finrank ℚ F * Real.log N := by
          rw [zero_add, ← Finset.sum_mul]; congr 1; exact_mod_cast InfinitePlace.sum_mult_eq
  have h_le_4422 : G ≤ Real.log N := le_of_mul_le_mul_left hsum' hpos
  have exh_100 : Real.log N ≤ X + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

theorem degree_cutoff_lower_bounds (d : ℕ) : 4 * (d ^ 2 + 1) ≤ degree_cutoff d ∧ d + 1 ≤ degree_cutoff d := by
  have h1 : (d + 3) ^ 6 ≤ degree_cutoff d := Nat.pow_le_pow_left (Nat.self_le_factorial _) 6
  constructor
  · calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 2 * (d + 3) ^ 4 := by
          have : 4 ≤ (d + 3) ^ 4 := le_trans (by norm_num)
              (Nat.pow_le_pow_left (show 3 ≤ d + 3 by omega) 4)
          have hd : d ^ 2 + 1 ≤ (d + 3) ^ 2 := by ring_nf; omega
          calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 4 * (d + 3) ^ 2 := Nat.mul_le_mul this hd
            _ = _ := by ring
      _ = (d + 3) ^ 6 := by ring
      _ ≤ _ := h1
  · calc d + 1 ≤ (d + 3) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := h1

theorem degree_cutoff_le_double_exp (d L : ℕ) : degree_cutoff d ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) := by
  have hx : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have h1 : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) := by
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hx.le _
      _ = _ := by rw [← pow_mul]
  have h2 : 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (L + 4 * (d + 3)) := by
    have h_loc_9582 : 8 ≤ 2 ^ (2 * (d + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hx.le hx.le
    calc 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (2 * (d + 3)) * 2 ^ (2 * (d + 3)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = 2 ^ (4 * (d + 3)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc degree_cutoff d = (d + 3).factorial ^ 6 := rfl
    _ ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

theorem double_exponential_shift_bound (d L : ℕ) : 2 * 2 ^ 2 ^ (L + 4 * (d + 3)) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  set A := 2 ^ (L + 4 * (d + 3)) with hA
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : A + 2 ≤ 2 ^ (L + 8 * (d + 3)) := by
    calc A + 2 ≤ 2 * A := by omega
      _ = 2 ^ (L + 4 * (d + 3) + 1) := by rw [hA, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * 2 ^ A + 1 ≤ 2 ^ (A + 2) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hle

theorem height_bound_index_mono (K k L : ℕ) {s s' : ℕ} (h : s ≤ s') : hei_104 K k L s ≤
    hei_104 K k L s' := by
  unfold hei_104
  gcongr

theorem mul_succ_le_height_bound_index (K k L s : ℕ) : k * (K + 1) ≤ hei_104 (K ^ 3) k L s := by
  unfold hei_104
  have h1 : K + 1 ≤ (K ^ 3 + 1) ^ 7 := by
    calc K + 1 ≤ K ^ 3 + 1 := by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · exact Nat.add_le_add_right (Nat.le_self_pow (by norm_num) K) 1
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc k * (K + 1) ≤ 1 * k * (K ^ 3 + 1) ^ 7 * 1 * 1 := by rw [one_mul, mul_one, mul_one]; gcongr
    _ ≤ _ := by gcongr <;> omega

theorem twice_le_dyadic_bound {S : ℕ} (hS : 4 ≤ S) : 2 * S ≤ S ^ 3 := by
  have : 2 ≤ S * S := by nlinarith
  calc 2 * S ≤ S * S * S := Nat.mul_le_mul_right S this
    _ = S ^ 3 := by ring

theorem sum_heights_le_cubic {ι : Type} [Fintype ι] (h : ι → ℝ) {S d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (integral_polynomial_data_1 : 4 * (d ^ 2 + 1) ≤ S)
    (hcard : Fintype.card ι ≤ 2 * S) (hl : ∀ l, h l ≤ S * d ^ 2 * (H + 1) + S) : ∑ l, h l ≤
        ((S ^ 3 : ℕ) : ℝ) * H := by
  have hS : (4 : ℝ) * ((d : ℝ) ^ 2 + 1) ≤ S := by exact_mod_cast integral_polynomial_data_1
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have h_ne_zero_173 : 0 ≤ H := by linarith
  have h1 : (S : ℝ) * d ^ 2 ≤ S * d ^ 2 * H := le_mul_of_one_le_right (by positivity) hH
  have h2 : (S : ℝ) ≤ S * H := le_mul_of_one_le_right hS0 hH
  have hT : (S : ℝ) * d ^ 2 * (H + 1) + S ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by linarith
  have adj_101 : (0 : ℝ) ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by positivity
  calc ∑ l, h l ≤ ∑ _l : ι, ((S : ℝ) * d ^ 2 * (H + 1) + S) := Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card ι : ℝ) * ((S : ℝ) * d ^ 2 * (H + 1) + S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * S) * (2 * S * ((d : ℝ) ^ 2 + 1) * H) :=
        mul_le_mul hc hT (by positivity) (by positivity)
    _ = (S : ℝ) * S * (4 * ((d : ℝ) ^ 2 + 1)) * H := by ring
    _ ≤ (S : ℝ) * S * S * H := by gcongr
    _ = _ := by push_cast; ring

theorem height_bounds_contradiction {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E)
    (hg : ((1 : ℕ) : ℝ) * E - S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M)
    (hH : (M : ℝ) + 1 ≤ H) : False := by
  have hM' : (2 * ((n : ℝ) + 2)) * ((S : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hg
  have h_loc_2946 : H / (n + 2) = 2 * (H / (2 * (n + 2))) := by field_simp
  have hle : H / (2 * (n + 2)) ≤ S + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

end relative_abc_fixed_degree_reduction

open relative_abc_fixed_degree_reduction in
theorem relative_abc_fixed_degree_reduction_holds : relative_abc_fixed_degree_reduction := by
  intro special_linear h_arg_7129 h_loc_17789 h_le_1577 analytic_condition_12 h_loc_15655 h_loc_8905 h_mem_2400 k F _ _ _ _ _ d n L x₀ 𝓛 c hd hx0 hx1 hsize h_arg_9844 hs hL
      h_loc_16384 M g h_loc_15676
  have hM : M = hei_104 (degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d := rfl
  have hg : g = hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ (L + 8 * (d + 3))) := rfl
  clear_value M g
  obtain ⟨integral_polynomial_data_1, hSd⟩ := degree_cutoff_lower_bounds d
  have hg1 : 1 ≤ g := hg ▸
    Nat.one_le_two_pow.trans (((h_arg_7129 d).2.2 (power_growth_bound d) (h_arg_7129 d).1).1 0 (9 ^ 3) _ _
        (Nat.zero_le _) le_rfl)
  have h_le_3732 : 1 ≤ height_1 c := one_le_height_1 c
  by_cases hz : ∃ i, projective_coefficient_polynomial k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact bounded_field_coordinates_zero (projective_coefficient_polynomial k d x₀ ∘ 𝓛.e) i hi hg1
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  push Not at hz
  have exponential_coordinates : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_loc_7837 : 2 ^ 2 ^ (L + 4 * (d + 3)) ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨v, wed_100⟩ := h_loc_17789 k d 𝓛 c (projective_coefficient_polynomial k d x₀) h_arg_9844
  obtain ⟨N, ξ, hN, hξ, h_loc_4271⟩ := h_loc_8905 d
  have h_le_7875 := degree_cutoff_le_double_exp d L
  generalize degree_cutoff d = S at *
  rcases h_le_1577 d k d (2 ^ 2 ^ (L + 8 * (d + 3))) N 𝓛 c (projective_coefficient_polynomial k d x₀) v ξ le_rfl
    (polynomial_size_bounds_mono_2 (exponential_coordinates.trans h_loc_7837) hsize) h_arg_9844 wed_100
    (fun i => effective_form_bound_mono (h_le_7875.trans h_loc_7837) (hξ i)) with hrel | h_mem_2144
  · rw [hg]; exact hrel
  exfalso
  obtain ⟨r, h_loc_4366, c', x, V, A, f, hr, hsr, -, hsize', hc', h_loc_14065, -, hf, hP⟩ :=
    analytic_condition_12 k d (2 ^ 2 ^ (L + 4 * (d + 3))) S N 𝓛 c (projective_coefficient_polynomial k d x₀) v ξ (by omega) h_le_7875
      (polynomial_size_bounds_mono_2 exponential_coordinates hsize) h_arg_9844 wed_100 hξ hz
  have module_condition_of_valuation_and_aut : 𝓛.s ≤ d := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have h_loc_10984 : hei_104 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ M :=
      hM ▸ height_bound_index_mono _ _ _ module_condition_of_valuation_and_aut
  have h_loc_13464 : ((2 ^ 2 ^ hei_104 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s : ℕ) : ℝ) *
      (height_1 c' + number_field_bound (2 ^ hei_104 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s) k) ≤
          ht x₀ := by
    rw [hc']
    refine le_trans ?_ h_loc_15676
    have h1 := ((special_linear k).2 (2 ^ hei_104 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s)).1
    have ten_101 : 2 ^ 2 ^ hei_104 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ 2 ^ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h_loc_10984)
    have aev_102 := ((special_linear k).2 _).2.2 _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h_loc_10984)
    exact mul_le_mul (by exact_mod_cast ten_101) (by linarith) (by linarith) (Nat.cast_nonneg _)
  have blo_104 : (M : ℝ) + 1 ≤ ht x₀ := by
    have h_loc_15902 := ((special_linear k).2 (2 ^ M)).1
    have h_le_1913 : M + 1 ≤ 2 ^ 2 ^ M :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
    have hc1 : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by exact_mod_cast h_le_1913
    push_cast at hc1
    have : ((2 ^ 2 ^ M : ℕ) : ℝ) * 1 ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) *
        (height_1 c + number_field_bound (2 ^ M) k) := by
      gcongr; linarith
    push_cast at this h_loc_15676
    linarith
  have h_le_1581 : 𝓛.s + r ≤ 2 * S := by omega
  have h_le_6904 : 𝓛.s + r ≤ S ^ 3 := h_le_1581.trans (twice_le_dyadic_bound (by omega))
  have hsum : ∑ l, ht (x l) ≤ ((S ^ 3 : ℕ) : ℝ) * ht x₀ := by
    refine sum_heights_le_cubic _ (by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith) integral_polynomial_data_1
        (by simpa using h_le_1581) fun l => ?_
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    exact (h_loc_15655 k F d x₀ hd).2 _ P hPb
  have valuation_condition_of_analytic_hypotheses : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  obtain ⟨u, hu0, h_arg_14063, h_arg_8559⟩ := h_mem_2400 k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r h_loc_4366 c' x V A
    (ht x₀) (by omega) valuation_condition_of_analytic_hypotheses hs hr h_le_6904 (polynomial_size_bounds_mono_2 (double_exponential_shift_bound d L) hsize') h_loc_14065 h_loc_13464 hsum
  set v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l with hv₁
  have hli : LinearIndependent k v₁.row := by
    rw [linearIndependent_unique_iff]
    obtain ⟨j₀, degree_budget⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    intro h0
    have h1 := congrFun h0 (𝓛.e j₀)
    simp [v₁, Matrix.row, wed_100.1] at h1
    exact degree_budget h1
  have h_loc_16354 : rational_direction_condition ξ (projective_coefficient_polynomial k d x₀) v₁ := by
    intro c₀
    obtain ⟨γ, hγ, h_loc_18427⟩ := h_mem_2144 (fun j => c₀ 0 * u j)
    refine ⟨γ, fun l => ⟨(hγ l).1, ?_⟩, h_loc_18427⟩
    rw [(hγ l).2, Fin.sum_univ_one]
    simp only [v₁, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have height_bihomogeneous_le : ∀ i, Matrix.vecMul u V (f i) = ∑ l,
      aeval (projective_coefficient_polynomial k d x₀) (pderiv l (ξ i)) * v₁ 0 l := by
    intro i
    simp only [Matrix.vecMul, dotProduct, (hf i).2, v₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : 0 ≤ ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) := by
    have := (M.cast_nonneg : (0 : ℝ) ≤ M)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have h_loc_12967 := height_bound_of_local_bounds _ _ hX (h_loc_4271 k F x₀ 1 v₁ hd hx0 hx1 hli h_loc_16354) (fun w => by
    obtain ⟨c₀, hc₀, hl⟩ := h_arg_14063 w
    refine ⟨c₀, hc₀, fun i => ?_⟩
    have h := hl (f i)
    rw [(hf i).1, height_bihomogeneous_le i] at h
    exact h) (fun w i => by
    have h := h_arg_8559 w (f i)
    rw [(hf i).1, height_bihomogeneous_le i] at h
    exact h)
  have h_le_3868 : 2 * (n + 2) * (S + 1) ≤ M := hM ▸ mul_succ_le_height_bound_index S (2 * (n + 2)) _ d
  exact height_bounds_contradiction h_loc_16384 h_loc_12967 h_le_3868 blo_104

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

theorem number_field_logarithmic_estimate_1 : recursive_bound_extensive_of_core := by
  intro exists_bihomogeneous_coordinates d b
  have h := ((exists_bihomogeneous_coordinates d).2.2 (power_growth_bound d) (exists_bihomogeneous_coordinates d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end w_arith.FixedDegree_1

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

theorem logarithmic_bound_holds_1 : recursive_bound_monotone_of_core := by
  intro exists_bihomogeneous_coordinates d b b' h
  exact ((exists_bihomogeneous_coordinates d).1.1.iterate (9 ^ 3)) h

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

private theorem log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem number_field_log_condition_holds_1 : height_threshold_of_radical_gap := by
  intro F _ _ n x₀ Y h_mem_1528 wed_100
  have hS : 0 ≤ logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (logarithmic_radical_nonneg x₀) (div_nonneg (log_abs_number_field_discr_nonneg_1 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold exists_large_parameter_threshold log_discriminant
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end w_arith.FixedDegree_1

end
