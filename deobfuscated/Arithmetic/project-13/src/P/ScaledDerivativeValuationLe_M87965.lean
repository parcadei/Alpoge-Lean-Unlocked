import P.DominatedFunctional_M50448

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module w_arith.One w_arith.AllDegreesForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

namespace number_ring_arithmetic_condition_1

theorem finite_preimage_of_finite_fibers {A B : Type} (below : A → B)
    (hlo_133 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := hlo_133 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_height_product_bound {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0)
    (hx1 : x₀ ≠ 1)
    (local_log_height : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (local_log_height (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (local_log_height (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have stable_subspace_of_commuting_span : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (stable_subspace_of_commuting_span a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (stable_subspace_of_commuting_span a).ne', Real.log_exp]

theorem log_min_product_bound {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (h_loc_8439 : ∀ a, z a ≠ 0) (coordinate_height_bound_one : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have stable_subspace_of_commuting_span : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (h_loc_8439 a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (coordinate_height_bound_one a).symm))
  have height_bound_prod : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => stable_subspace_of_commuting_span a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (stable_subspace_of_commuting_span a).ne', ← Real.log_mul hc height_bound_prod.ne']
  exact Real.log_le_log hy h

theorem log_power_product_expansion (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have ten_101 : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) ten_101, Real.log_pow]
  push_cast
  ring

end number_ring_arithmetic_condition_1

theorem number_ring_condition_holds : number_ring_arithmetic_condition_1 := by
  intro h_arg_13044 h_loc_24236 h_le_3359 filtered_interpolant h_loc_2448 h_loc_3740 h_arg_5595 h_arg_9910 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1
      coefficient_linear_map_3 h_mem_2144 hsym
  have hyp : coordinate_matrix_relation k d s e x₀ v x V := ⟨hd, hx0, hx1, coefficient_linear_map_3, h_mem_2144, hsym⟩
  have h_exists_154 : ∀ b, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := h_mem_2144 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have module_condition_of_valuation_and_aut : s ≤ d := by simpa using coefficient_linear_map_3.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := h_arg_13044 k F d s x₀ v hd coefficient_linear_map_3 h_exists_154
  have h_loc_15807 : ∀ C : Matrix (Fin s) (Fin s) k,
      embedding_matrix_value x₀ ψ (C * v) = algebraMap k L C.det * embedding_matrix_value x₀ ψ v := hC
  obtain ⟨S, local_log_height, hS, hsum, h_arg_3598⟩ := h_le_3359 k F d x₀ hd hx0 hx1
  have height_bihomogeneous_le : finite_place_log_height_condition k d x₀ local_log_height := h_arg_3598
  choose below m dedekind_bound_of_eliminant hlo_133 using fun a : Fin s => (h_loc_24236 F L (ψ a).toRingHom).1
  have h_lt_881 : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := dedekind_bound_of_eliminant
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (local_log_height (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => number_ring_arithmetic_condition_1.finite_preimage_of_finite_fibers (below a)
      (fun w => (hlo_133 a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨h_lt_1192, h0⟩, h1⟩ := h
    rw [hS _ h_lt_1192, h0, h1, min_self, Real.log_one]
    simp
  refine h_loc_3740 k L (Fin s) ι x V (embedding_matrix_value x₀ ψ v) β β' _ hM hfin (fun C h_loc_5442 => ?_) ?_
  · have eva_108 : algebraMap k L C.det * embedding_matrix_value x₀ ψ v ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).2 h_loc_5442) hM
    refine ⟨fun w W hW h_loc_3002 => ?_, fun W h_loc_3002 => ?_⟩
    · have h := filtered_interpolant k F L ι d s e x₀ v x V ψ local_log_height W w (fun a => below a W)
          (fun a => m a W) C hyp height_bihomogeneous_le hW
        (fun a z => (h_lt_881 a W).2 z) h_loc_3002
      rw [h_loc_15807] at h
      rw [hβ]
      exact neg_le_neg (number_ring_arithmetic_condition_1.log_height_product_bound x₀ hx0 hx1 local_log_height _ _ (FinitePlace.pos_iff.2 eva_108) h)
    · have h := h_loc_2448 k F L ι d s e x₀ v x V ψ W C hyp h_loc_3002
      rw [h_loc_15807] at h
      have h' := number_ring_arithmetic_condition_1.log_min_product_bound W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1)))
            (InfinitePlace.pos_iff.2 eva_108) h
      rw [hβ']
      linarith
  · have h_le_3987 := h_arg_5595 k F L s x₀ ψ local_log_height S _ below m hx0 hx1 hS hsum h_lt_881 hlo_133
    have pairing_sub_left : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (local_log_height (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have h_loc_2456 : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a,
              Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib,
          ← Finset.sum_mul, h_loc_2456]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (logarithmicRadical_1 x₀ + log_discriminant F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        logarithmicRadical_1 x₀ + log_discriminant F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := h_arg_9910 d s module_condition_of_valuation_and_aut
    have key : (s * exists_large_parameter_threshold x₀ - degree_cutoff d : ℝ) ≤
        -(s * (logarithmicRadical_1 x₀ + log_discriminant F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [number_ring_arithmetic_condition_1.log_power_product_expansion, exists_large_parameter_threshold]
      nlinarith
    rw [hB] at h_le_3987
    rw [pairing_sub_left, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open w_arith.One

namespace log_factorial_estimate_1

theorem log_four_mul_pow_le_1 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_loc_2751 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 has_matrix_derivative_at_ratio.le
  linarith

theorem log_four_mul_pow_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (4 * d * 4 ^ d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)

theorem scaled_derivative_valuation_le {d : ℕ} : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial ≤
    (d + 3).factorial ^ 6 := by
  have h_le_8134 : 6 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    rwa [show Nat.factorial 3 = 6 by rfl] at this
  have h_le_4383 : d + 1 ≤ (d + 3).factorial := (by omega : d + 1 ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  generalize (d + 3).factorial = N at h_le_8134 h_le_4383 hfN ⊢
  have bracket_quadratic_form_le : (d + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left h_le_4383 3
  have definable_formula_exists_arrays : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have eva_104 : 2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2 ≤ 17 * N ^ 3 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have definable_exists_finite_coefficient_data : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) ≤ N * (17 * N ^ 3) :=
    Nat.mul_le_mul (by omega) eva_104
  have normal_level_polynomial_bound : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have definable_determinant_product_equations : 18 * N ^ 4 ≤ N ^ 6 := by
    calc 18 * N ^ 4 ≤ (N * N) * N ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = N ^ 6 := by ring
  have e : N * (17 * N ^ 3) = 17 * N ^ 4 := by ring
  omega

end log_factorial_estimate_1

open log_factorial_estimate_1 in
theorem log_factorial_bound_1 : log_factorial_estimate_1 := by
  intro d s hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : s = 0 := by omega
    simp [degree_cutoff]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hK := log_four_mul_pow_le_1 hd
  have hK0 := log_four_mul_pow_nonneg hd
  have hA : 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) ≤
      2 + 10 * ((d : ℝ) + 1) ^ 3 + 5 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have h_ne_zero_861 : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA h_ne_zero_861 (by linarith)
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have key : ((d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial : ℕ) : ℝ) ≤
      (degree_cutoff d : ℝ) := by
    unfold degree_cutoff
    exact_mod_cast scaled_derivative_valuation_le
  push_cast at key
  linarith

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module IsDedekindDomain
open AbcStatement_1 (logarithmicRadical_1)

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_eq_one_iff_not_mem_2 (P : FinitePlace F) (x : F) :
    P x = 1 ↔ P.maximalIdeal.valuation F x = 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (NumberField.HeightOneSpectrum.absNorm_ne_zero _)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _).ne'

private theorem valuation_exception_iff (P : FinitePlace F) (x₀ : F) :
    ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1) ↔
      (P.maximalIdeal.valuation F x₀ ≠ 1 ∨ P.maximalIdeal.valuation F (x₀ - 1) ≠ 1) := by
  rw [finite_place_eq_one_iff_not_mem_2, finite_place_eq_one_iff_not_mem_2, Valuation.map_sub_swap]
  tauto

private theorem finite_exceptional_valuations_2 {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}.Finite := by
  have h1 : (1 - x₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hfin := (FinitePlace.hasFiniteMulSupport hx0).union (FinitePlace.hasFiniteMulSupport h1)
  refine (hfin.preimage (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)).subset fun v wed_100 => ?_
  have := (valuation_exception_iff (FinitePlace.mk v) x₀).2 (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [Set.mem_preimage, Set.mem_union, Function.mem_mulSupport]
  tauto

private theorem sum_log_norm_le_radical {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (T : Finset (FinitePlace F)) :
    ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
      Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * logarithmicRadical_1 x₀ := by
  classical
  have hS := finite_exceptional_valuations_2 hx0 hx1
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  have e : (finrank ℚ F : ℝ) * logarithmicRadical_1 x₀ = ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [AbcStatement_1.logarithmicRadical_1, mul_div_cancel₀ _ hd]
    rfl
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hS]
  calc _ = ∑ v ∈ (T.filter fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)).image FinitePlace.maximalIdeal,
        Real.log (Ideal.absNorm v.asIdeal) :=
        (Finset.sum_image fun a _ b _ h => FinitePlace.maximalIdeal_injective h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => ?_) fun v _ _ =>
        Real.log_natCast_nonneg _
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 wed_100
  rw [Set.Finite.mem_toFinset]
  exact (valuation_exception_iff P x₀).1 (Finset.mem_filter.1 hP).2

theorem local_height_comparison_of_absolute_values : number_field_absolute_value_condition_5 := by
  intro hR k F _ _ _ _ _ d x₀ e s hx0 hx1 he
  classical
  set T := s.filter (fun P => P (d.factorial : F) = 1)
  have hT : ∀ P ∈ T, P (d.factorial : F) = 1 := fun P hP => (Finset.mem_filter.1 hP).2
  clear_value T
  have h1 := hR k F T e fun P _ => he P
  have h2 := sum_log_norm_le_radical hx0 hx1 T
  have h3 : ∑ P ∈ T, finite_place_contribution d x₀ e P = ∑ P ∈ T,
      ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) +
      ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
        Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    unfold finite_place_contribution
    split_ifs with hd hc <;> first | exact absurd (hT P hP) hd | ring
  rw [h3]
  linarith

end w_arith.RelativeForm_1

end
