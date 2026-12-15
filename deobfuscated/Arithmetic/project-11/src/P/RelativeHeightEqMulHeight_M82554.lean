import P.FinprodLeOne_M96138
import P.ChartComplexityBound_M65151

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem relative_height_eq_mul_height_2 {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    relativeLogHeight_1 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem independent_rows_coordinate_constraint {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, matrix_row_evaluation B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (h_arg_11728 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : affineHeight_1 ξ ≤ Real.log (integral_matrix_family_height B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hle_101 := one_le_integral_matrix_family_height B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have hlo_136 : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact hlo_136
  have exists_det_difference_representation : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 exists_det_difference_representation ⟨ξ, hmem ξ h_arg_11728⟩
  have h_mem_1479 : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using h_mem_1479)
  have has_matrix_derivative_at_ratio : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_4790 : ∀ w : InfinitePlace F, infiniteNorm_1 w r ≤ integral_matrix_family_height B := fun w =>
    ciSup_le fun j => (infinite_place_le_house_2 w _).trans (house_le_matrix_family_height B f i j)
  have h_loc_19933 : ∀ w : InfinitePlace F, 0 ≤ infiniteNorm_1 w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have h_loc_8251 : ∀ v : FinitePlace F, finite_place_vector_value v r ≤ 1 := fun v =>
    ciSup_le fun j => finite_place_apply_integer_le_one v (B f i j)
  have h_loc_21333 : ∀ v : FinitePlace F, 0 ≤ finite_place_vector_value v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, infiniteNorm_1 w r ^ w.mult ≤ integral_matrix_family_height B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, infiniteNorm_1 w r ^ w.mult ≤ ∏ w : InfinitePlace F, integral_matrix_family_height B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h_loc_19933 w) _)
            (fun w _ => pow_le_pow_left₀ (h_loc_19933 w) (h_loc_4790 w) _)
      _ = integral_matrix_family_height B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : relativeLogHeight_1 r ≤ integral_matrix_family_height B ^ Module.finrank ℚ F := by
    unfold relativeLogHeight_1
    calc (∏ w : InfinitePlace F, infiniteNorm_1 w r ^ w.mult) * ∏ᶠ v : FinitePlace F, finite_place_vector_value v r
        ≤ integral_matrix_family_height B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (finprod_le_one h_loc_21333 h_loc_8251)
            (finprod_nonneg fun v => h_loc_21333 v) (pow_nonneg (by linarith) _)
      _ = integral_matrix_family_height B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < relativeLogHeight_1 r := by
    rw [relative_height_eq_mul_height_2 r hr0]
    exact Height.mulHeight_pos r
  rw [h_mem_1479]
  unfold affineHeight_1
  rw [relative_height_eq_mul_height_2 _ (smul_ne_zero hs0 hr0),
      Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← relative_height_eq_mul_height_2 r hr0, div_le_iff₀ has_matrix_derivative_at_ratio]
  calc Real.log (relativeLogHeight_1 r) ≤ Real.log (integral_matrix_family_height B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (integral_matrix_family_height B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

theorem sum_update_balance {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (wed_100 : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) wed_100
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) wed_100
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem sum_update_pred_add_one {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

theorem height_one_independence_estimate : number_field_independence_condition := by
  classical
  intro complex_transform_condition hR N q d t u hN K _ _ hd B hB T h_loc_6440 arithmetic_parameter_bound_3 y hy c a J hc1 hw wed_100 hvol blo_104 h_loc_6340 ξ hξ h_arg_11728
  replace h_loc_6340 := PLift.up h_loc_6340
  have exists_normalized_moment_derivative : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_loc_406 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_5682 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hle_101 := one_le_integral_matrix_family_height B
  have hℓ : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg hle_101
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have log_height_linear_family : 1 + Real.log (integral_matrix_family_height B) ≤ packing_matrix_height B := by unfold packing_matrix_height; linarith
  have h_le_2507 : ((complex_transform_condition N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) * packing_matrix_height
      B ≤ J := by
    have h := blo_104
    simp only [kappa30_1] at h
    push_cast at h
    linarith
  have h_loc_5909 : (0 : ℝ) ≤ complex_transform_condition N q d t u := Nat.cast_nonneg _
  have h_le_1161 : 0 ≤ packing_matrix_height B := by linarith
  have h_loc_3793 : ((u : ℝ) + 1) * packing_matrix_height B ≤ J := by
    nlinarith [mul_nonneg h_loc_5909 h_le_1161, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h_le_1161]
  have h_loc_12488 : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * packing_matrix_height B ≤ J := by
    nlinarith [mul_nonneg h_loc_5909 h_le_1161, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h_le_1161]
  have h_loc_18618 : (complex_transform_condition N q d t u : ℝ) * packing_matrix_height B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h_le_1161,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h_le_1161]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have h_loc_7132 : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ packing_matrix_height B) zero_le_one (by linarith)]
  by_cases exists_weighted_homogeneous_monic_relation : ∃ f i, ∀ b, matrix_row_evaluation B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := exists_weighted_homogeneous_monic_relation
    have key := independent_rows_coordinate_constraint hN B hB y hy f i hfi ξ hξ h_arg_11728
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (integral_matrix_family_height B) ≤ packing_matrix_height B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at exists_weighted_homogeneous_monic_relation
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = real_integral_height_bound N d (integral_matrix_family_height B) := ⟨_, rfl⟩
  have h_loc_3705 : 1 ≤ Q := hQ ▸ one_le_height_bound (by omega) d hle_101
  have h_loc_7783 : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (pow_height_bound_le_exp hN exists_normalized_moment_derivative hle_101).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left log_height_linear_family (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (matrix_row_evaluation B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact archimedean_row_bound B (h_loc_6440 w) (hB (h_loc_6440 w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left h_loc_7132.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le h_loc_3705 (Real.one_le_exp h_loc_7132.le)
  have h_loc_13445 : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right h_loc_7783 (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have nor_101 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := exists_weighted_homogeneous_monic_relation (h_loc_6440 w) i
    obtain ⟨joint_or_coordinate_function, hxo⟩ := exists_integral_row_evaluation B (h_loc_6440 w) i (y b)
    have h_ne_zero_929 : joint_or_coordinate_function ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have h_loc_7048 : c w i * J ≤ 0 := by nlinarith
    have hwx : w (joint_or_coordinate_function : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have h_loc_23394 : w (joint_or_coordinate_function : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 h_loc_7048)
    have h1 := one_le_place_mul_pow joint_or_coordinate_function h_ne_zero_929 hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (h_loc_6440 w) i b)
      w h_loc_23394
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx h_loc_13445 (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have h_le_4383 : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left h_loc_5682 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) h_loc_7132,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) h_loc_7132.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_weight_sum T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', h_le_4951, h_loc_7899, h_le_3987⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_weight_sum T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [h_le_3987]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have hlo_102 : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → finite_place_weight_sum T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v h_loc_17048 h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have height_bihomogeneous_le : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact sum_update_pred_add_one _ hi
    have h_loc_15971 : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (h_le_4951 _ _)
        · rw [Function.update_of_ne hj]
          exact h_le_4951 _ _
      · rw [Function.update_of_ne hx]
        exact h_le_4951 x j
    have h_mem_1434 : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := sum_update_balance T (fun _ n => n) a' h_loc_17048 r
      rw [← ha''] at h
      omega
    have h_loc_16384 : finite_place_weight_sum T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        finite_place_weight_sum T a' := by
      have h := sum_update_balance T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' h_loc_17048 r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold finite_place_weight_sum
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N,
        (w.mult : ℝ) * c w i) * J - finite_place_weight_sum T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := stable_subspace_of_commuting_span a'' h_loc_15971 hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have h_loc_4576 : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have h_loc_23762 : finite_place_weight_sum T' a' = finite_place_weight_sum T a' := by
    rw [hT']
    unfold finite_place_weight_sum
    refine Finset.sum_filter_of_ne fun v _ wed_100 => ?_
    by_contra h
    push_neg at h
    apply wed_100
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have h_loc_15339 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have h_le_5243 : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨h_loc_17048, h2⟩ := (h_loc_4576 v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := exists_weighted_homogeneous_monic_relation (arithmetic_parameter_bound_3 v) i
    obtain ⟨joint_or_coordinate_function, hxo⟩ := exists_integral_row_evaluation B (arithmetic_parameter_bound_3 v) i (y b)
    have h_ne_zero_929 : joint_or_coordinate_function ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have h_le_1119 : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [h_loc_15339 v]
    have hai : a v i ≠ 0 := by have := h_le_4951 v i; omega
    have hvx : v (joint_or_coordinate_function : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (wed_100 v h_loc_17048 i b).trans (inv_anti₀ h_le_1119 (le_self_pow₀ (h_loc_15339 v) hai))
    have h1 := one_le_pow_mul_finite_place joint_or_coordinate_function h_ne_zero_929 hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (arithmetic_parameter_bound_3 v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul h_loc_13445 hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 h_le_1119.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ h_le_1119.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp h_le_1119).2 h4
  have h_le_6154 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : finite_place_family_weight T' a' ≤ 6 * (d : ℝ) * N * J := by
    have h_le_500 : finite_place_family_weight T' a' ≤ 2 * finite_place_weight_sum T' a' := by
      unfold finite_place_family_weight finite_place_weight_sum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v wed_100 => ?_
      have h2 := ((h_loc_4576 v).1 wed_100).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have det_eq_weight_two_minor : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases h_loc_8788 : T'.Nonempty
    · obtain ⟨v, wed_100⟩ := h_loc_8788
      obtain ⟨h_loc_17048, h2⟩ := (h_loc_4576 v).1 wed_100
      have hk := hlo_102 v h_loc_17048 h2
      have h_loc_24748 := h_le_5243 v wed_100
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) h_loc_7132.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have h_loc_7048 := mul_le_mul_of_nonneg_right h_le_6154 h_loc_7132.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left h_loc_5682
              (mul_nonneg (Nat.cast_nonneg _) h_loc_7132.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right h_loc_406 h_loc_7132.le
      have spe_100 : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) h_loc_7132.le
      rw [h_loc_23762] at h_le_500
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h_loc_8788
      rw [h_loc_8788]
      simp only [finite_place_family_weight, Finset.sum_empty]
      exact mul_nonneg (by positivity) h_loc_7132.le
  have hv' : ∀ v ∈ T', ∀ i b, v (matrix_row_evaluation B (arithmetic_parameter_bound_3 v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have h_loc_17048 := ((h_loc_4576 v).1 hvm).1
    exact (wed_100 v h_loc_17048 i b).trans
      (inv_anti₀ (pow_pos (by linarith [h_loc_15339 v]) _) (pow_le_pow_right₀ (h_loc_15339 v) (h_le_4951 v i)))
  have h_loc_12938 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_weight_sum T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [h_loc_23762]; exact h_loc_7899
  have hsub : Real.log (finite_place_finset_weight T') ≤ Real.log (finite_place_finset_weight T) := by
    have e : ∀ S : Finset (FinitePlace K), Real.log (finite_place_finset_weight S) = _ := fun S =>
      Real.log_prod fun v _ => (one_pos.trans_le (h_loc_15339 v)).ne'
    rw [e, e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => ((h_loc_4576 v).1 wed_100).1) fun v _ _ =>
        Real.log_nonneg (h_loc_15339 v)
  exact hR N q d t u hN K hd B hB T' h_loc_6440 arithmetic_parameter_bound_3 y hy c a' J hc1 nor_101 exists_weighted_homogeneous_monic_relation
    (fun v wed_100 => ((h_loc_4576 v).1 wed_100).2) h_le_5243 horder hw hv' h_loc_12938 h_loc_18618
    (le_trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) h_loc_6340.down) ξ hξ h_arg_11728

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
