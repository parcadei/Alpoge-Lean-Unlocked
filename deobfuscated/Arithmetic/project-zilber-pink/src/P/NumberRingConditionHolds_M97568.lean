import P.DominatedFunctional_M79335

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module w_arith.One w_arith.AllDegreesForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

namespace number_ring_arithmetic_condition_1

theorem finite_preimage_of_finite_fibers {A B : Type} (below : A → B) (hlo_133 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := hlo_133 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_height_product_bound {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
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
  intro h_arg_13044 h_loc_24236 h_le_3359 filtered_interpolant h_loc_2448 h_loc_3740 h_arg_5595 h_arg_9910 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1 coefficient_linear_map_3 h_mem_2144 hsym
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
  · have eva_108 : algebraMap k L C.det * embedding_matrix_value x₀ ψ v ≠ 0 := mul_ne_zero ((map_ne_zero _).2 h_loc_5442) hM
    refine ⟨fun w W hW h_loc_3002 => ?_, fun W h_loc_3002 => ?_⟩
    · have h := filtered_interpolant k F L ι d s e x₀ v x V ψ local_log_height W w (fun a => below a W) (fun a => m a W) C hyp height_bihomogeneous_le hW
        (fun a z => (h_lt_881 a W).2 z) h_loc_3002
      rw [h_loc_15807] at h
      rw [hβ]
      exact neg_le_neg (number_ring_arithmetic_condition_1.log_height_product_bound x₀ hx0 hx1 local_log_height _ _ (FinitePlace.pos_iff.2 eva_108) h)
    · have h := h_loc_2448 k F L ι d s e x₀ v x V ψ W C hyp h_loc_3002
      rw [h_loc_15807] at h
      have h' := number_ring_arithmetic_condition_1.log_min_product_bound W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1))) (InfinitePlace.pos_iff.2 eva_108) h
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
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, h_loc_2456]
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
