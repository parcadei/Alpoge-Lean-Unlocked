import P.ExistsHomogeneousExtension_M44798

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 MvPolynomial

private theorem integer_height_mul_le (a b : ℤ) : w_arith.derivation_finset_prod (a * b) ≤ w_arith.derivation_finset_prod a + w_arith.derivation_finset_prod b := by
  unfold w_arith.derivation_finset_prod
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem product_complexity_le_sum {α : Type} (t : Finset α) (x : α → ℤ) :
    w_arith.derivation_finset_prod (∏ i ∈ t, x i) ≤ ∑ i ∈ t, w_arith.derivation_finset_prod (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w_arith.derivation_finset_prod]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (integer_height_mul_le _ _).trans (by linarith)

private theorem weighted_degree_le_mul {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    weighted_degree_2 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem coe_monomial_count {n k : ℕ} :
    (monomial_count_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [monomial_count_1]

private theorem coordinate_degree_le {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    weighted_coordinate_degree n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [weighted_coordinate_degree, Nat.ceil_le, coe_monomial_count]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem degree_constant_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < degree_constant_2 k ∧ degree_constant_2 k ≤ 1 / 40 := by
  have abv_100 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold degree_constant_2; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem inv_monomial_count_bounds {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (monomial_count_1 n k : ℝ) ∧ 1 / (monomial_count_1 n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [coe_monomial_count]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem small_parameter_bounds_1 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ degree_weight_1 n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * degree_weight_1 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have polynomial_extension : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * degree_weight_1 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold degree_weight_1 degree_constant_2 polynomial_index_bound_2
    rw [coe_monomial_count]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold degree_weight_1
    have := (degree_constant_bounds hk).1
    have := (inv_monomial_count_bounds (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem tower_index_card_bounds (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (tower_index ι φ s) ≤ polynomial_degree_bound_12 k ∧
      Fintype.card (homogeneous_extension_parameter_space κ φ s) ≤ polynomial_degree_bound_12 k ∧
      Fintype.card φ ≤ polynomial_degree_bound_12 k ∧ n ≤ polynomial_degree_bound_12 k ∧ s ≤ polynomial_degree_bound_12 k ∧ k < polynomial_degree_bound_12 k ∧
      1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have h_loc_20446 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have h_le_8543 : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [polynomial_degree_bound_12, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

theorem polynomial_family_height_estimate (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {integral_transform_congruence : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {M : ℤ} (blo_104 : 0 < J) (hC : w_arith.ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ) (hM : M
        ≠ 0)
    (h_loc_9014 : w_arith.derivation_finset_prod M ≤ k * J) :
    (∀ l, 0 ≤ tower_coordinate_data (s := s) n k τ u l ∧ tower_coordinate_data (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ polynomial_degree_bound_12 k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ integer_polynomial_evaluation s z u M ∧ w_arith.derivation_finset_prod (eval z (u j f)) ≤ (polynomial_index_bound_2 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ weighted_coefficient k γ j ∧
      weighted_coefficient k γ j + 1 / (polynomial_degree_bound_12 k : ℝ) ≤
        ∑ f, g j f * (w_arith.derivation_finset_prod (eval z (u j f)) / (polynomial_index_bound_2 k * J))) ∧
    integer_polynomial_evaluation s z u M ≠ 0 ∧
      w_arith.derivation_finset_prod (integer_polynomial_evaluation s z u M) ≤ (polynomial_degree_bound_12 k : ℝ) * (polynomial_index_bound_2 k * J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have aev_102 : (polynomial_index_bound_2 k : ℝ) = 4 * k := by simp [polynomial_index_bound_2]
  have h_loc_3057 : (polynomial_degree_bound_12 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [polynomial_degree_bound_12]
  obtain ⟨adj_101, hT⟩ := small_parameter_bounds_1 hk hnk
  obtain ⟨he0, he1⟩ := degree_constant_bounds hk
  obtain ⟨hr0, hr1⟩ := inv_monomial_count_bounds (n := n) hk
  have hlo_139 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h_loc_19368 : ∀ l, (weighted_coordinate_degree n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast coordinate_degree_le (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (weighted_coordinate_degree n k τ l : ℝ) * degree_weight_1 n k ∧
        (weighted_coordinate_degree n k τ l : ℝ) * degree_weight_1 n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (h_loc_19368 l) adj_101]⟩
    · change 0 ≤ degree_weight_1 n k ∧ degree_weight_1 n k ≤ 1 / 4
      exact ⟨adj_101, by nlinarith [mul_le_mul_of_nonneg_right hN1 adj_101]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (polynomial_index_bound_2 k : ℝ)) ∧ 1 / (4 * (polynomial_index_bound_2 k : ℝ)) ≤ 1 / 4
        rw [aev_102]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (weighted_degree_2 (weighted_coordinate_degree n k τ) (u j f) : ℝ) * degree_weight_1 n k ∧
          (weighted_degree_2 (weighted_coordinate_degree n k τ) (u j f) : ℝ) * degree_weight_1 n k ≤ 1 / 4
        have hE : (weighted_degree_2 (weighted_coordinate_degree n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (weighted_degree_le_mul (u j f) fun l => coordinate_degree_le (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE adj_101, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1 / 4 + degree_constant_2 k) / (polynomial_index_bound_2 k : ℝ) ∧
          (1 / 4 + degree_constant_2 k) / (polynomial_index_bound_2 k : ℝ) ≤ 1 / 4
        rw [aev_102, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (monomial_count_1 n k : ℝ) + 2 * degree_constant_2 k) / (polynomial_index_bound_2 k : ℝ) ∧
          (1 / (monomial_count_1 n k : ℝ) + 2 * degree_constant_2 k) / (polynomial_index_bound_2 k : ℝ) ≤ 1 / 4
        rw [aev_102, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, hlo_148, h_ne_zero_669, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hlo_148, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold polynomial_degree_bound_12
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [aev_102]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK blo_104.le]
    · exact div_nonneg (add_nonneg h_ne_zero_669 (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (w_arith.derivation_finset_prod (eval z (u j f)) / (polynomial_index_bound_2 k * J)) =
          (∑ f, (g j f : ℝ) * (w_arith.derivation_finset_prod (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [aev_102]
        ring
      have h_loc_18716 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, weighted_coefficient, aev_102, h_loc_3057]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have height_bound_prod : w_arith.derivation_finset_prod (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc w_arith.derivation_finset_prod (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, w_arith.derivation_finset_prod (eval z (u j
          f)) :=
            (product_complexity_le_sum _ _).trans (Finset.sum_le_sum fun j _ => product_complexity_le_sum _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have h_le_8543 : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have h_loc_24889 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [integer_polynomial_evaluation, h_loc_3057, aev_102]
    nlinarith [integer_height_mul_le M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right h_loc_24889 blo_104.le,
      mul_le_mul_of_nonneg_right h_le_8543 (by linarith : (0 : ℝ) ≤ J / 4)]

end ExplicitBounds_1.polynomial_lifting_property
