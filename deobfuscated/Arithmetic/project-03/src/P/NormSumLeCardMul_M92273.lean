import P.NormDetLePow_M80315

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.polynomial_degree_bound_35

open MvPolynomial Matrix w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.GradedOperatorExpansion NumberFieldEmbeddings_1 ArithmeticAnalysis ComplexArithmetic.K
open scoped Nat

variable {g M s D : ℕ}

abbrev derivation_rank_index_type (g M s D : ℕ) : Type :=
  (Fin s → Der_100 g M × Der_100 g M) × (Fin D → Fin s × (Fin g → rank_condition_space g M) × Fin g)

abbrev coordinate_fiber_1 (q : derivation_rank_index_type g M s D) (j : Fin s) : Type := {i : Fin D // (q.2 i).1 = j}

def period_matrix_coordinate (q : derivation_rank_index_type g M s D) (j : Fin s) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑ x : coordinate_fiber_1 q j → Fin g, (∏ i, (M : ℂ) ^ (g - 1) * rank_matrix_coordinate τ (q.2 i.1).2 (x i)) *
    ∑ t ∈ (Finset.univ : Finset (coordinate_fiber_1 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
      (((M : ℂ) ^ t.card * theta_partial_derivative (t.val.map x) M τ 0 (q.1 j).1) *
        ((M : ℂ) ^ (Finset.univ \ t).card * theta_partial_derivative ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2))

theorem expand_period_product (hH : theta_polynomial_linearity_and_product_formula) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (q : derivation_rank_index_type g M s D) (j : Fin s) :
    theta_polynomial_value τ (q.1 j) (∏ i with (q.2 i).1 = j, theta_coordinate_polynomial τ (q.2 i).2) =
      ∑ x : coordinate_fiber_1 q j → Fin g, (∏ i, rank_matrix_coordinate τ (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (coordinate_fiber_1 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (theta_partial_derivative (t.val.map x) M τ 0 (q.1 j).1 * theta_partial_derivative ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2) := by
  obtain ⟨coefficient_linear_map_3, hmono⟩ := hH g M τ (q.1 j) hτ
  let L : MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ := IsLinearMap.mk' _ coefficient_linear_map_3
  have hL : ∀ P, theta_polynomial_value τ (q.1 j) P = L P := fun _ => rfl
  rw [Finset.prod_subtype (Finset.univ.filter fun i => (q.2 i).1 = j) (p := fun i => (q.2 i).1 = j)
    (fun i => by simp)]
  simp only [linear_form_eq_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, hL, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, C_mul', map_smul, smul_eq_mul, ← hL, hmono]

theorem scaled_period_product (hH : theta_polynomial_linearity_and_product_formula) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (q : derivation_rank_index_type g M s D) : (M : ℂ) ^ (g * D) * theta_derivative_coefficient τ q = ∏ j, period_matrix_coordinate q j τ := by
  have hcard : D = ∑ j : Fin s, Fintype.card (coordinate_fiber_1 q j) := by
    simp only [coordinate_fiber_1, Fintype.card_subtype]
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun i => (q.2 i).1) (s := Finset.univ)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have ten_101 : (M : ℂ) ^ (g * D) = ∏ j : Fin s, (M : ℂ) ^ (g * Fintype.card (coordinate_fiber_1 q j)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hcard]
  rw [ten_101, theta_derivative_coefficient, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  set n := Fintype.card (coordinate_fiber_1 q j)
  have hn : g * n = (g - 1) * n + n := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have : n = 0 := Fintype.card_eq_zero_iff.2 ⟨fun i => by have := (q.2 i.1).2.2.isLt; omega⟩
      simp [this]
    · rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  rw [expand_period_product hH hτ, period_matrix_coordinate]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  have ht : t.card + (Finset.univ \ t).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t), Finset.card_univ]
  have e : (M : ℂ) ^ (g * n) = ((M : ℂ) ^ (g - 1)) ^ n * ((M : ℂ) ^ t.card * (M : ℂ) ^ (Finset.univ \ t).card) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ht, hn]
  rw [e]
  ring

theorem card_sym_square_le_1 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ g * g := by
  simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))

def coset_polynomial_size (g : ℕ) : ℕ := g * (1 + 2 * g + Fintype.card (Sym2 (Fin g))) + g !

def degree_bound_of_growth (g D : ℕ) : ℕ := D * (coset_polynomial_size g + Fintype.card (Sym2 (Fin g))) +
  (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) + Fintype.card (Sym2 (Fin g)) + (g + 1) ^ D

theorem scaled_period_coordinate_degree (e : rank_condition_space g M) (j : Fin g) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (1 + 2 * g) fun ξ => (M : ℂ) * period_polynomial_coordinate (exists_pos_period_on M ξ) e j := by
  have h := scaled_theta_derivative_bound (M := M) {j} e.1
  rw [Multiset.card_singleton] at h
  exact h.congr fun ξ _ => by rw [pow_one]; rfl

theorem scaled_period_coefficient (q : (Fin g → rank_condition_space g M) × Fin g) (l : Fin g) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (coset_polynomial_size g) fun ξ => (M : ℂ) ^ (g - 1) * rank_matrix_coordinate (exists_pos_period_on M ξ) q l := by
  have h := has_bounded_polynomial_representation_1.det (H := {ξ | Adj_101 (exists_pos_period_on M ξ)}) (A := 1 + 2 * g)
    (F := fun ξ => ((M : ℂ) • (of fun i j => period_polynomial_coordinate (exists_pos_period_on M ξ) (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1))
    fun i j => ?_
  · rw [Fintype.card_fin] at h
    exact h.congr fun ξ _ => (period_minor_eq_update_row_det _ q l).symm
  · by_cases hi : i = l
    · by_cases hj : j = q.2
      · exact ((has_bounded_polynomial_representation_1.const (H := {ξ | Adj_101 (exists_pos_period_on M ξ)}) (z := 1) IsOfFinOrder.one).mono
          (Nat.zero_le _)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
      · exact ((has_bounded_polynomial_representation_1.pol_100 (H := {ξ | Adj_101 (exists_pos_period_on M ξ)}) (A := 1 + 2 * g) (s := (∅ : Finset Unit))
          (F := fun _ _ => 0) (by simp)).mono (by simp)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
    · exact (scaled_period_coordinate_degree (q.1 j) i).congr fun ξ _ => by simp [updateRow_apply, hi]

theorem norm_sum_le_card_mul {ι : Type} (T : Finset ι) {f : ι → ℂ} {B : ℝ} (h : ∀ i ∈ T, ‖f i‖ ≤ B) :
    ‖∑ i ∈ T, f i‖ ≤ T.card * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

theorem period_matrix_degree_bound (q : derivation_rank_index_type g M s D) (j : Fin s) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (degree_bound_of_growth g D) fun ξ => period_matrix_coordinate q j (exists_pos_period_on M ξ) := by
  set H : Set (Sym2 (Fin g) → ℂ) := {ξ | Adj_101 (exists_pos_period_on M ξ)}
  have hn : Fintype.card (coordinate_fiber_1 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  have hP : ∀ x : coordinate_fiber_1 q j → Fin g, has_bounded_polynomial_representation_1 H (Fintype.card (coordinate_fiber_1 q j) * (coset_polynomial_size g + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      ∏ i, (M : ℂ) ^ (g - 1) * rank_matrix_coordinate (exists_pos_period_on M ξ) (q.2 i.1).2 (x i) := fun x => by
    simpa using has_bounded_polynomial_representation_1.witt_filtration_finset_prod (s := Finset.univ) fun i _ => scaled_period_coefficient (M := M) (q.2 i.1).2 (x i)
  have hm : ∀ (u : Multiset (Fin g)) (c : Der_100 g M) (k : ℕ), Multiset.card u = k → k ≤ D →
      has_bounded_polynomial_representation_1 H (D + 2 * g) fun ξ => (M : ℂ) ^ k * theta_partial_derivative u M (exists_pos_period_on M ξ) 0 c := by
    rintro u c k rfl hk
    exact (scaled_theta_derivative_bound u c).mono (by omega)
  have hI : ∀ a : ℕ, IsOfFinOrder (Complex.I ^ a) := fun a =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Complex.I_pow_four⟩).pow
  have hS : ∀ x : coordinate_fiber_1 q j → Fin g, has_bounded_polynomial_representation_1 H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) fun ξ =>
      ∑ t ∈ (Finset.univ : Finset (coordinate_fiber_1 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
        (((M : ℂ) ^ t.card * theta_partial_derivative (t.val.map x) M (exists_pos_period_on M ξ) 0 (q.1 j).1) *
          ((M : ℂ) ^ (Finset.univ \ t).card *
            theta_partial_derivative ((Finset.univ \ t).val.map x) M (exists_pos_period_on M ξ) 0 (q.1 j).2)) := fun x => by
    have hT : ∀ t ∈ (Finset.univ : Finset (coordinate_fiber_1 q j)).powerset, has_bounded_polynomial_representation_1 H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)))
        fun ξ => Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * theta_partial_derivative (t.val.map x) M (exists_pos_period_on M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              theta_partial_derivative ((Finset.univ \ t).val.map x) M (exists_pos_period_on M ξ) 0 (q.1 j).2)) := fun t _ => by
      have h1 := hm (t.val.map x) (q.1 j).1 t.card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ t).trans hn)
      have h2 := hm ((Finset.univ \ t).val.map x) (q.1 j).2 (Finset.univ \ t).card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ _).trans hn)
      exact ((h1.mul h2).mul_mem_add_filtration (hI _)).mono (le_of_eq (by ring))
    refine (has_bounded_polynomial_representation_1.pol_100 hT).mono ?_
    rw [Finset.card_powerset, Finset.card_univ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    omega
  have hX : ∀ x : coordinate_fiber_1 q j → Fin g, has_bounded_polynomial_representation_1 H (degree_bound_of_growth g D - (g + 1) ^ D) fun ξ =>
      (∏ i, (M : ℂ) ^ (g - 1) * rank_matrix_coordinate (exists_pos_period_on M ξ) (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (coordinate_fiber_1 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * theta_partial_derivative (t.val.map x) M (exists_pos_period_on M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              theta_partial_derivative ((Finset.univ \ t).val.map x) M (exists_pos_period_on M ξ) 0 (q.1 j).2)) := fun x => by
    refine ((hP x).mul (hS x)).mono ?_
    have := Nat.mul_le_mul_right (coset_polynomial_size g + Fintype.card (Sym2 (Fin g))) hn
    simp only [degree_bound_of_growth]
    omega
  refine (has_bounded_polynomial_representation_1.pol_100 fun x _ => hX x).mono ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have h1 : g ^ Fintype.card (coordinate_fiber_1 q j) ≤ (g + 1) ^ D :=
    (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
  simp only [degree_bound_of_growth]
  generalize 2 ^ D = u
  omega

section Norm
variable {K : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem scaled_period_coordinate_norm_le (hK : 0 < K) (h_mem_2487 : matrix_tolerance_condition (1 / (K : ℝ)) Ω) (e : rank_condition_space g M) (j : Fin g) :
    ‖(M : ℂ) * period_polynomial_coordinate Ω e j‖ ≤ M * 12 ^ (K * g) := by
  have h := norm_theta_derivative_le_1 (M := M) hK {j} e.1 h_mem_2487
  rw [Multiset.card_singleton, Nat.cast_one, one_pow, one_mul] at h
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem norm_scaled_period_coefficient_le (hM : 0 < M) (hK : 0 < K) (h_mem_2487 : matrix_tolerance_condition (1 / (K : ℝ)) Ω)
    (q : (Fin g → rank_condition_space g M) × Fin g) (l : Fin g) :
    ‖(M : ℂ) ^ (g - 1) * rank_matrix_coordinate Ω q l‖ ≤ g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g := by
  rw [period_minor_eq_update_row_det]
  refine norm_det_le_pow _ fun i k => ?_
  have hB : (1 : ℝ) ≤ M * 12 ^ (K * g) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))
  by_cases hi : i = l
  · rw [updateRow_apply, if_pos hi]
    by_cases hk : k = q.2
    · simp [hk, hB]
    · simp only [Pi.single_apply, hk, if_false, norm_zero]
      linarith
  · rw [updateRow_apply, if_neg hi, Matrix.smul_apply, transpose_apply, of_apply, smul_eq_mul]
    exact scaled_period_coordinate_norm_le hK h_mem_2487 _ _

theorem theta_partial_norm_bound (hK : 0 < K) (h_mem_2487 : matrix_tolerance_condition (1 / (K : ℝ)) Ω) (u : Multiset (Fin g))
    (c : Der_100 g M) {k : ℕ} (hu : Multiset.card u = k) (hk : k ≤ D) :
    ‖(M : ℂ) ^ k * theta_partial_derivative u M Ω 0 c‖ ≤ ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g) := by
  have h := norm_theta_derivative_le_1 (M := M) hK u c h_mem_2487
  rw [hu] at h
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : ((M : ℝ) * k) ^ k ≤ ((M : ℝ) * D + 1) ^ D := by
    refine (pow_le_pow_left₀ (by positivity) ?_ k).trans (pow_le_pow_right₀ (by nlinarith [M.cast_nonneg (α := ℝ), D.cast_nonneg (α := ℝ)]) hk)
    have : (k : ℝ) ≤ D := by exact_mod_cast hk
    nlinarith [M.cast_nonneg (α := ℝ)]
  calc (M : ℝ) ^ k * ‖theta_partial_derivative u M Ω 0 c‖ ≤ (M : ℝ) ^ k * ((k : ℝ) ^ k * 12 ^ (K * g)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((M : ℝ) * k) ^ k * 12 ^ (K * g) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem period_family_norm_estimate (hM : 0 < M) (hK : 0 < K) (h_mem_2487 : matrix_tolerance_condition (1 / (K : ℝ)) Ω)
    (q : derivation_rank_index_type g M s D) (j : Fin s) :
    ‖period_matrix_coordinate q j Ω‖ ≤ ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g) ^ D *
      (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)) ^ 2)) := by
  have hn : Fintype.card (coordinate_fiber_1 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  set UnitRatioConditions : ℝ := g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g
  set NormalizedWeightCoordinates : ℝ := ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)
  have h_le_2560 : 1 ≤ UnitRatioConditions := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 g.factorial_ne_zero)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))))
  have h_loc_4948 : 0 ≤ NormalizedWeightCoordinates := by positivity
  rw [period_matrix_coordinate]
  refine (norm_sum_le_card_mul _ (B := UnitRatioConditions ^ D * (2 ^ D * NormalizedWeightCoordinates ^ 2)) fun x _ => ?_).trans ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [norm_prod]
      calc ∏ i, ‖(M : ℂ) ^ (g - 1) * rank_matrix_coordinate Ω (q.2 i.1).2 (x i)‖ ≤ ∏ _i : coordinate_fiber_1 q j, UnitRatioConditions := by
            gcongr with i
            exact norm_scaled_period_coefficient_le hM hK h_mem_2487 _ _
        _ = UnitRatioConditions ^ Fintype.card (coordinate_fiber_1 q j) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ UnitRatioConditions ^ D := pow_le_pow_right₀ h_le_2560 hn
    · refine (norm_sum_le_card_mul _ (B := NormalizedWeightCoordinates ^ 2) fun t _ => ?_).trans ?_
      · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_mul, sq]
        exact mul_le_mul
          (theta_partial_norm_bound hK h_mem_2487 _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ t).trans hn))
          (theta_partial_norm_bound hK h_mem_2487 _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ _).trans hn)) (norm_nonneg _) h_loc_4948
      · rw [Finset.card_powerset, Finset.card_univ]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : g ^ Fintype.card (coordinate_fiber_1 q j) ≤ (g + 1) ^ D :=
      (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
    exact_mod_cast this

end Norm

end w_arith.AbelianHeights_1.GradedOperatorExpansion.polynomial_degree_bound_35
