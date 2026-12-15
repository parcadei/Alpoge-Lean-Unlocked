import P.LogFactorialLeSquare_M23981
import P.NumberFieldIdealConditionHolds_M55077
import P.FinitePlaceWeightPos_M66031
import P.Kappa32_M41242
section

noncomputable section

namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix SubmoduleEstimates

theorem integral_bound_of_finset_bound {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : uniform_absolute_bound_condition C₃) : uniform_ternary_bound_spec (kappa35_1
    C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T h_loc_6440 arithmetic_parameter_bound_3 hF a b x lam stable_subspace_of_commuting_span k hk val_151 weight_difference_bound
  by_contra eva_108
  set ω := plucker_coordinates (first_rows x k hk.le) with h_arg_2217
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h_loc_21112
  set I₀ := distinguished_subset_index n k hk.le with hI₀
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨homogeneous_pred, hmono⟩ := number_field_ideal_condition_holds_1.2.2.2.2.2.2.2 K n R L T h_loc_6440 arithmetic_parameter_bound_3 hF a b x lam stable_subspace_of_commuting_span
  have h_le_7493 : 0 ≤ Real.log |(discr K : ℝ)| := (number_field_ideal_condition_holds_1.2.2.2.2.2.2.1 K n R L T).1
  have h_loc_7920 : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (stable_subspace_of_commuting_span.2 j).1.1 i
  have h_loc_8114 : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have h_le_6181 : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have h_ne_zero_1076 : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp stable_subspace_of_commuting_span.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have h_loc_14743 : compound_matrix k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← plucker_initial_basis hk.le, ← (matrix_ring_property K n k X X).2.2, h_arg_2217]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have h_loc_968 : ω ≠ 0 := by
    intro h
    have h2 := congrFun (compound_mul_vec_eq_zero h_ne_zero_1076 (h_loc_14743.trans h)) I₀
    simp at h2
  have h_mem_477 : ω ∈ exterior_coordinate_subspace L ω := selected_minor_vanishing_transfer.mpr fun J blo_104 => blo_104
  obtain ⟨ω₁, h_arg_4386, hω₁⟩ : ∃ ω₁ ∈ exterior_coordinate_subspace L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push_neg at h
    exact eva_108 (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h_mem_477)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp h_loc_968
  let φ : ({g : Fin k → Fin R // selected_row_minors L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => selected_row_minors L g.1) (fun _ => Pi.single c₀ 1)
  have hlo_136 : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have h_mem_972 : ω₂ ∈ exterior_coordinate_subspace L ω := Submodule.sub_mem _ h_arg_4386 (Submodule.smul_mem _ _ h_mem_477)
    have h_loc_17017 : ω c₀ ≠ 0 := hc₀
    have h_loc_14340 : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h_loc_17017, sub_self]
    have h_ne_zero_1116 : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have h_loc_2977 : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact selected_minor_vanishing_transfer.mp h_mem_972 g hg
        · simp [φ, single_dotProduct, h_loc_14340]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply h_ne_zero_1116
    funext l
    have := h_loc_2977 (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have h_loc_24166 : ∀ (g : Fin k → Fin R) l, selected_row_minors L g l ∈ S := fun g l =>
    det_mem_subring_1 S _ fun a b => (h_le_6181 _).mpr (h_loc_8114 _ _)
  have h_loc_13001 : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact h_loc_24166 g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have h_loc_22306 : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (selected_row_minors L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := rational_matrix_weighted_bound (absolute_value_nat_bound w.1) (Matrix.of fun a b => L (g b) (subset_index_embedding n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (SubmoduleEstimates.infinite_place_apply_le_house w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact h_loc_22306 w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, h_arg_11126, hyS, hyv⟩ := exists_bounded_orthogonal_vector (Nat.choose_pos hk.le) φ hlo_136
  have h_loc_18099 : ∀ g : Fin k → Fin R, selected_row_minors L g ⬝ᵥ ω = 0 → selected_row_minors L g ⬝ᵥ y = 0 :=
    fun g hg => h_arg_11126 (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using h_arg_11126 (Sum.inr ())
  have h_loc_2761 : ∀ l, IsIntegral ℤ (y l) := fun l => (h_le_6181 _).mp (hyS S h_loc_13001 l)
  set has_normalized_inverse_data : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with h_le_2249
  have h_le_560 : 0 ≤ has_normalized_inverse_data := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ has_normalized_inverse_data := fun w l =>
    hyv w.1 _ (absolute_value_nat_bound w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := compound_matrix k (adjugate X) *ᵥ y with h_arg_13908
  obtain ⟨I, h_arg_7772, h_loc_12041⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push_neg at h
    have h_loc_21446 : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have h_loc_4533 : X.det ^ k • y = δ I₀ • ω := by
      have h1 : compound_matrix k X *ᵥ δ = X.det ^ k • y := by
        have h_loc_12429 := compound_mul_adjugate k X
        calc compound_matrix k X *ᵥ δ = (compound_matrix k X * compound_matrix k (adjugate X)) *ᵥ y := by
              rw [h_arg_13908, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [h_loc_12429, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = compound_matrix k X *ᵥ δ := h1.symm
        _ = compound_matrix k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ h_loc_21446
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, h_loc_14743]
    have h2 := congrFun h_loc_4533 c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at h_loc_4533
    exact hy0 ((smul_eq_zero.mp h_loc_4533).resolve_left (pow_ne_zero _ h_ne_zero_1076))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine det_mem_subring_1 S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (h_le_6181 _).mpr (h_loc_7920 c r)
  have h_loc_21231 : IsIntegral ℤ (δ I) := by
    rw [← h_le_6181, h_arg_13908]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (det_mem_subring_1 S _ fun a b => hadj _ _) (hyS S h_loc_13001 J)
  have h_loc_19493 : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (h_le_6181 _).mp (det_mem_subring_1 S _ fun a b => (h_le_6181 _).mpr (h_loc_7920 _ _))
  have h_loc_1705 : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (h_loc_6440 w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (h_loc_6440 w i) j)).mp (hF.1 w))).ne_zero
  have h_loc_20710 : ∀ v ∈ T, (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det ≠ 0 := fun v wed_100 =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j)).mp (hF.2 v wed_100))).ne_zero
  have h_loc_86 : ∀ v : FinitePlace K, 0 < finite_place_weight v := fun v => by
    unfold finite_place_weight
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have h_loc_2234 : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (h_loc_6440 w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_loc_6440 w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(stable_subspace_of_commuting_span.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_loc_6440 w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h_loc_10308 : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j) *ᵥ x j) i) ≤ finite_place_weight v ^ (-(a v i : ℤ)) * 1 := by
    intro v wed_100 i j
    rw [mul_one]
    exact (stable_subspace_of_commuting_span.2 j).1.2 v wed_100 i
  have hinf := fun w : InfinitePlace K => invertible_frame_estimate (absolute_value_nat_bound w.1)
    (fun m => Nat.cast_nonneg m) L (h_loc_6440 w) (h_loc_1705 w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) homogeneous_pred (h_loc_2234 w) (Real.exp_pos h₁).le
    (fun r l => (SubmoduleEstimates.infinite_place_apply_le_house w _).trans (hL r l).2) hk.le h_loc_968 y h_loc_18099 I
  choose h_finite_1 h_arg_12225 h_lt_806 using hinf
  have hfin := fun (v : FinitePlace K) (wed_100 : v ∈ T) => invertible_frame_estimate
    (nonarchimedean_matrix_bound v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (arithmetic_parameter_bound_3 v) (h_loc_20710 v wed_100) x
    (fun i => finite_place_weight v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (h_loc_86 v) _)
    (fun _ => one_pos) (h_loc_10308 v wed_100) zero_le_one (fun r l => finite_place_eval_bound v (h_loc_8114 r l))
    hk.le h_loc_968 y h_loc_18099 I
  choose! lift_paired_indices h_arg_1965 h_lt_451 using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => homogeneous_pred j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (subset_index_embedding n k I b))⁻¹ with hρ
  have h_lt_505 : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (homogeneous_pred _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (homogeneous_pred _).le))
  have h_le_1119 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set ExtendedAuxiliaryPolynomialBounds : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with h_loc_13343
  have h_le_7265 : 0 < ExtendedAuxiliaryPolynomialBounds := by rw [h_loc_13343]; positivity
  have h_lt_169 : 0 < has_normalized_inverse_data := by rw [h_le_2249]; positivity
  have h_mem_1677 : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (h_loc_6440 w i) j).det ^ k * w (δ I) *
        w (selected_row_minors L (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) ⬝ᵥ ω) ≤
      ExtendedAuxiliaryPolynomialBounds * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * has_normalized_inverse_data * ρ := fun w =>
    (h_lt_806 w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) h_le_560) (mul_nonneg h_le_7265.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) h_lt_505)
  have h_loc_18077 : ∀ v ∈ T,
      v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det ^ k * v (δ I) *
        v (selected_row_minors L (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) ⬝ᵥ ω) ≤
      (∏ i, finite_place_weight v ^ (-(a v i : ℤ))) ^ k := by
    intro v wed_100
    have h_le_6454 : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => finite_place_eval_bound v (h_loc_2761 l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, finite_place_weight v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (h_loc_86 v) _).le) _
    refine (h_lt_451 v wed_100).trans ?_
    calc _ = (∏ i, finite_place_weight v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, finite_place_weight v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left h_le_6454 hP0
      _ = _ := mul_one _
  have h_loc_3471 := place_weight_comparison (k := k) T
    (fun w => w (Matrix.of fun i j => L (h_loc_6440 w i) j).det) (fun w => w (δ I))
    (fun w => w (selected_row_minors L (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) ⬝ᵥ ω))
    (fun w => ExtendedAuxiliaryPolynomialBounds * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * has_normalized_inverse_data * ρ)
    (fun v => v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det) (fun v => v (δ I))
    (fun v => v (selected_row_minors L (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, finite_place_weight v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    h_mem_1677 h_loc_18077
  have hU : (∏ w : InfinitePlace K,
        (ExtendedAuxiliaryPolynomialBounds * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * has_normalized_inverse_data * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, finite_place_weight v ^ (-(a v i : ℤ))) ^ k =
      ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (ExtendedAuxiliaryPolynomialBounds * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * has_normalized_inverse_data * ρ) ^ w.mult =
        (ExtendedAuxiliaryPolynomialBounds * has_normalized_inverse_data * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (ExtendedAuxiliaryPolynomialBounds * has_normalized_inverse_data * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, local_ideal_log_estimate]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T h_loc_6440 arithmetic_parameter_bound_3 hF a b x lam stable_subspace_of_commuting_span
  have h_loc_10617 : (∏ j, lam j) ^ d * Real.exp (adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * number_field_height_bound_2 K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := one_le_place_product_1 h_loc_12041 h_loc_21231 (house_nonneg (δ I))
      (fun w => SubmoduleEstimates.infinite_place_apply_le_house w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set ConvexCoordinateChart : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with h_loc_18780
  have h_le_6522 : 1 ≤ ConvexCoordinateChart := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have h_loc_2732 : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => h_loc_6440 w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => arithmetic_parameter_bound_3 v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => h_loc_6440 w = γ),
          w (Matrix.of fun i j => L (h_loc_6440 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => arithmetic_parameter_bound_3 v = γ), v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det) *
        ConvexCoordinateChart ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have h_ne_zero_42 : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => h_loc_6440 w = γ),
          w (Matrix.of fun i j => L (h_loc_6440 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => arithmetic_parameter_bound_3 v = γ), v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases eva_108 : (Finset.univ.filter fun w => h_loc_6440 w = γ).Nonempty ∨
        (T.filter fun v => arithmetic_parameter_bound_3 v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases eva_108 with ⟨w, hw⟩ | ⟨v, wed_100⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h_loc_1705 w
        · rw [Finset.mem_filter] at wed_100
          rw [← wed_100.2]
          exact h_loc_20710 v wed_100.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (h_le_6181 _).mp (det_mem_subring_1 S _ fun i j => (h_le_6181 _).mpr (h_loc_8114 _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ ConvexCoordinateChart := fun w =>
        (rational_matrix_weighted_bound (absolute_value_nat_bound w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (SubmoduleEstimates.infinite_place_apply_le_house w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [h_loc_18780]))
      have h1 := one_le_place_product_1 hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => h_loc_6440 w = γ) (T.filter fun v => arithmetic_parameter_bound_3 v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => h_loc_6440 w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => h_loc_6440 w = γ),
            w (Matrix.of fun i j => L (h_loc_6440 w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => arithmetic_parameter_bound_3 v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => arithmetic_parameter_bound_3 v = γ), v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det :=
        Finset.prod_congr rfl fun v wed_100 => by rw [(Finset.mem_filter.mp wed_100).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((prod_pow_mult_le h_le_6522 _).trans_eq (by rw [hd])) h_ne_zero_42)
    · rw [not_or] at eva_108
      rw [Finset.not_nonempty_iff_eq_empty.mp eva_108.1, Finset.not_nonempty_iff_eq_empty.mp eva_108.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ h_le_6522
  have h_loc_5447 := local_product_of_group_action h_loc_6440 T arithmetic_parameter_bound_3 (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (h_loc_6440 w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det) h_loc_2732 (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at h_loc_5447
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have h_le_4913 : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨h_mem_1283, exists_arithmetic_projector_bounds⟩ := number_field_ideal_condition_holds_1.2.2.1 K _ ω h_loc_968
  have h_ne_zero_1276 : (d : ℝ) ≠ 0 := has_matrix_derivative_at_ratio.ne'
  have h_loc_18118 : Real.log (relativeLogHeight_1 ω) = (d : ℝ) * affineHeight_1 ω := by
    rw [affineHeight_1, hd]
    field_simp
  have h_prime : 1 ≤ relativeLogHeight_1 ω := by
    have h0 : 0 ≤ Real.log (relativeLogHeight_1 ω) := by rw [h_loc_18118]; exact mul_nonneg has_matrix_derivative_at_ratio.le exists_arithmetic_projector_bounds
    exact (Real.log_nonneg_iff h_mem_1283).mp h0
  have h_loc_11687 : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) = γ),
          infiniteNorm_1 w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) = γ), finite_place_vector_value v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) = γ),
          w (selected_row_minors L (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) = γ),
          v (selected_row_minors L (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) ⬝ᵥ ω)) * (c₂ ^ d * relativeLogHeight_1 ω) := by
    intro γ
    by_cases eva_108 : (Finset.univ.filter fun w => (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) =
        γ).Nonempty ∨
        (T.filter fun v => (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) = γ).Nonempty
    · have h_le_1642 : selected_row_minors L γ ⬝ᵥ ω ≠ 0 := by
        rcases eva_108 with ⟨w, hw⟩ | ⟨v, wed_100⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h_arg_12225 w
        · rw [Finset.mem_filter] at wed_100
          rw [← wed_100.2]
          exact h_arg_1965 v wed_100.1
      have h_loc_23390 : ∀ w : InfinitePlace K, w (selected_row_minors L γ ⬝ᵥ ω) ≤ c₂ * infiniteNorm_1 w ω := by
        intro w
        have h := absolute_value_nat_bound w.1 (Fin (n.choose k)) (fun l => selected_row_minors L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * infiniteNorm_1 w ω)
          (mul_nonneg (by positivity) (SubmoduleEstimates.infinite_norm_nonneg w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (h_loc_22306 w γ l) (coordinate_le_infinite_norm_cons w ω l) (apply_nonneg _ _) (by positivity))
        calc w (selected_row_minors L γ ⬝ᵥ ω) = w.1 (∑ l, selected_row_minors L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * infiniteNorm_1 w ω := by rw [Fintype.card_fin, hc₂]; ring
      have h_loc_24006 : ∀ v : FinitePlace K, v (selected_row_minors L γ ⬝ᵥ ω) ≤ finite_place_vector_value v ω := by
        intro v
        have h := nonarchimedean_matrix_bound v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => selected_row_minors L γ l * ω l) (finite_place_vector_value v ω) (SubmoduleEstimates.finite_place_vector_value_nonneg_1 v ω) (fun l => by
            rw [map_mul]
            calc v.1 (selected_row_minors L γ l) * v.1 (ω l) ≤ 1 * finite_place_vector_value v ω :=
                  mul_le_mul (finite_place_eval_bound v ((h_le_6181 _).mp (h_loc_24166 γ l))) (finite_value_le_vector_value v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = finite_place_vector_value v ω := one_mul _)
        calc v (selected_row_minors L γ ⬝ᵥ ω) = v.1 (∑ l, selected_row_minors L γ l * ω l) := rfl
          _ ≤ 1 * finite_place_vector_value v ω := h
          _ = finite_place_vector_value v ω := one_mul _
      have h1 := adelic_product_comparison h_loc_968 h_le_1642 (by linarith) h_loc_23390 h_loc_24006
        (Finset.univ.filter fun w => (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) = γ)
        (T.filter fun v => (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) = γ),
            w (selected_row_minors L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) = γ),
            w (selected_row_minors L (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) = γ),
            v (selected_row_minors L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) = γ),
            v (selected_row_minors L (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v wed_100 => by rw [(Finset.mem_filter.mp wed_100).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((prod_pow_mult_le h_le_4913 _).trans_eq (by rw [hd])) h_mem_1283.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at eva_108
      rw [Finset.not_nonempty_iff_eq_empty.mp eva_108.1, Finset.not_nonempty_iff_eq_empty.mp eva_108.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_4913) h_prime
  have h_loc_16792 := local_product_of_group_action (fun w => fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) T
    (fun v => fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) (fun w => infiniteNorm_1 w ω)
    (fun w => w (selected_row_minors L (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) ⬝ᵥ ω)) (fun v => finite_place_vector_value v ω)
    (fun v => v (selected_row_minors L (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) ⬝ᵥ ω)) h_loc_11687
    (fun w => SubmoduleEstimates.infinite_norm_nonneg w ω) (fun v => SubmoduleEstimates.finite_place_vector_value_nonneg_1 v ω)
  have h_loc_9167 := relative_height_le_partial_product h_loc_968 h_loc_19493 T
  have h_le_3979 : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (homogeneous_pred _) (homogeneous_pred _)
  have h_le_6423 : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have h_mem_2304 : 0 < ∏ b, lam (subset_index_embedding n k I b) := Finset.prod_pos fun b _ => homogeneous_pred _
    have hl := homogeneous_pred ⟨k - 1, by omega⟩
    have h := initial_product_mul_le homogeneous_pred hmono hk val_151 h_arg_7772
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (subset_index_embedding n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos h_mem_2304 hl)).mpr h
  have h_le_3767 : 0 ≤ (∏ w : InfinitePlace K,
        w (selected_row_minors L (fun a => h_loc_6440 w (subset_index_embedding n k (h_finite_1 w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (selected_row_minors L (fun a => arithmetic_parameter_bound_3 v (subset_index_embedding n k (lift_paired_indices v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (h_loc_6440 w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have h_loc_3103 : 0 ≤ (∏ j, lam j) ^ d * Real.exp (adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b) := by positivity
  have exh_100 := normalized_inverse_estimate_1 h_mem_1283 h_le_3979 h_le_7265 h_lt_169 h_lt_505 h_loc_3103 (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < ConvexCoordinateChart) h_le_3767 hD0 h_loc_9167 h_loc_16792 hΔ h_loc_5447
    (h_loc_3471.trans_eq hU) h_loc_10617 h_le_6423
  rw [Real.log_exp] at exh_100
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at exh_100
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (h_loc_6440 w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := log_factorial_height_bound_1 hk.le hR1 hh₁
  rw [← h_loc_13343, ← h_le_2249, ← hc₂, ← h_loc_18780] at hconst
  have hs : 1 + h₁ ≤ number_field_height_bound_2 K h₁ := by unfold number_field_height_bound_2; linarith
  have h_ne_zero_368 : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have scaled_corrections_mem_valuation_subring := mul_le_mul_of_nonneg_left hconst has_matrix_derivative_at_ratio.le
  have BinaryPolynomial_1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h_ne_zero_368) has_matrix_derivative_at_ratio.le
  have h_loc_23653 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have finite_place_chordal_distance_properties := mul_le_mul_of_nonneg_right h_loc_23653 (mul_nonneg has_matrix_derivative_at_ratio.le exists_arithmetic_projector_bounds)
  have h_loc_5730 : 0 ≤ (C₃ n R d : ℝ) * number_field_height_bound_2 K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold number_field_height_bound_2; linarith)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have entry_bound_and_exists_pullback : (k : ℝ) ≤ d * n := by
    have analytic_bound_of_normalizer_reduction : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := analytic_bound_of_normalizer_reduction
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right exists_normalized_moment_derivative (Nat.cast_nonneg n)
  have height_condition_finitely_generated_subfield := mul_le_mul_of_nonneg_right entry_bound_and_exists_pullback h_loc_5730
  have h_loc_10854 := weight_difference_bound
  push_cast [kappa35_1] at h_loc_10854
  have exists_embedding_of_dvd_discr := mul_lt_mul_of_pos_left h_loc_10854 has_matrix_derivative_at_ratio
  have is_admissible_complex_tuple := mul_nonneg has_matrix_derivative_at_ratio.le exists_arithmetic_projector_bounds
  rw [h_loc_18118] at exh_100
  linarith [exh_100, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties, height_condition_finitely_generated_subfield, exists_embedding_of_dvd_discr, is_admissible_complex_tuple]

end ExplicitBounds_1.EffectiveSubspace_1
