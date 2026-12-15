module
public import P.NormProdThreeLe_M72833
public import P.AbsIntCastLeSq_M27616
public import P.DifferentialCoverTransform_M69773

@[expose] public section

namespace Corollaries_1

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

open PrimeResidues_3

variable {p : ℕ} [Fact p.Prime]


private theorem residue_triple_sum_pos_of_large_im (hG : modular_residue_near_orthogonality) (hp : weierstrass_degree_bound_1 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    0 < ∑ c, (residue_triple_value κ c : ℝ) ^ 2 * (∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 := by
  obtain ⟨c0, hc0⟩ := exists_residue_triple_ne_zero hn hκ
  have hs : (residue_triple_value κ c0 : ℝ) ^ 2 = 1 := by
    rcases residue_triple_sq_eq_zero_or_one hκ c0 with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hc0
    · exact_mod_cast h
  have hpos : 0 < ∏ i, finite_complex_norm (modular_residue_value (p := p) (c0 i) τ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.2 ((hG p τ hp hτ hy).1 (c0 i))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun c => (residue_triple_value κ c : ℝ) ^ 2 * (∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2)
    (fun c _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ c0))
  rw [hs, one_mul]
  exact pow_pos hpos 2

private theorem residue_triple_norm_bound (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) :
    (∑ c, |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 ≤
      48 ^ 3 * ∑ c, (residue_triple_value κ c : ℝ) ^ 2 * (∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun c : Fin 3 → ZMod 48 =>
      |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ))
  have hcard : ((Finset.univ : Finset (Fin 3 → ZMod 48)).card : ℝ) = 48 ^ 3 := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, sq_abs]

private theorem modular_pairing_of_residue_bound (h_loc_2486 : modular_residue_correlation_bound) (hp : weierstrass_degree_bound_1 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : representation_condition ρ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) {g : SL(2, ZMod p)} (hlo_156 : g 1 0 = 0)
    (polynomial_differentiation : g 0 0 ^ 2 = -1) :
    ‖conjugate_dual_list_criterion (tensor_action_1 ρ g (period_coordinate_value κ τ)) (period_coordinate_value κ τ)‖ ≤
      (log p)⁻¹ *
        (∑ c, |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 := by
  have five_le_prime_1 := five_le_of_matrix_bound hp
  have h2 := two_ne_zero_of_five_le five_le_prime_1
  have harnack_imaginary_part : g 0 0 ≠ 1 := fun h => h2 (by rw [h] at polynomial_differentiation; linear_combination polynomial_differentiation)
  have h_ne_184 : g 0 0 ≠ -1 := fun h => h2 (by rw [h] at polynomial_differentiation; linear_combination polynomial_differentiation)
  have ha0 : g 0 0 ≠ 0 := fun h => by
    rw [h] at polynomial_differentiation
    exact one_ne_zero (by linear_combination polynomial_differentiation : (1 : ZMod p) = 0)
  have hL : 0 ≤ (log p)⁻¹ := inv_nonneg.2 (Real.log_natCast_nonneg p)
  refine residue_product_norm_estimate hκ ρ g τ _ fun c c' hc _ => ?_
  have h_loc_1941 : c ≠ 0 := fun h => hc (h ▸ residue_triple_zero hn hκ)
  obtain ⟨i0, mul_vec_mem_kernel⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact h_loc_1941 (funext h)
  have hb : ∀ i, ‖conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value (c i) τ) (modular_residue_value (c' i) τ)‖ ≤
      (if i = i0 then (log p)⁻¹ else 1) *
        (finite_complex_norm (modular_residue_value (p := p) (c i) τ) * finite_complex_norm (modular_residue_value (p := p) (c' i) τ)) := by
    intro i
    refine (norm_triangular_pairing_le hρ g hlo_156 _ _).trans ?_
    split_ifs with hi
    · subst hi
      have := h_loc_2486 p τ (g 0 0) hp hτ hy harnack_imaginary_part h_ne_184 ⟨2, by simp, Or.inr polynomial_differentiation⟩ (c i) (c' i) mul_vec_mem_kernel
      unfold finite_complex_norm
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [one_mul]
      exact sum_norm_mul_le_norm_mul _ ha0 _ _
  have height_bound_prod := norm_prod_three_le (fun i => by split_ifs <;> [exact hL; exact zero_le_one])
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (log p)⁻¹)] at height_bound_prod
  simp only [Finset.mem_univ, if_true] at height_bound_prod
  exact height_bound_prod

private theorem modular_pairing_of_triangular (hU : weierstrass_reduction_condition) (hp : weierstrass_degree_bound_1 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : representation_condition ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) {g : SL(2, ZMod p)} (hlo_156 : g 1 0 ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ c c' : ZMod 48, ‖conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value c τ) (modular_residue_value c' τ)‖ ≤
      s * (finite_complex_norm (modular_residue_value (p := p) c τ) * finite_complex_norm (modular_residue_value (p := p) c' τ))) :
    ‖conjugate_dual_list_criterion (tensor_action_1 ρ g (period_coordinate_value κ τ)) (period_coordinate_value κ τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
        (∑ c, |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 := by
  set e := 100 * (1 + √(p / τ.im)) / √p
  have he : 0 ≤ e := by positivity
  refine residue_product_norm_estimate hκ ρ g τ _ fun c c' _ _ => ?_
  have hb : ∀ i, ‖conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value (c i) τ) (modular_residue_value (c' i) τ)‖ ≤
      (if i = 0 then e else s) *
        (finite_complex_norm (modular_residue_value (p := p) (c i) τ) * finite_complex_norm (modular_residue_value (p := p) (c' i) τ)) := by
    intro i
    split_ifs
    · exact residue_factor_norm_bound hU hρ hp hτ g hlo_156 _ _
    · exact hs _ _
  have height_bound_prod := norm_prod_three_le (fun i => by split_ifs <;> assumption)
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  have hm : ∏ i : Fin 3, (if i = 0 then e else s) = e * s ^ 2 := by
    simp only [Fin.prod_univ_three]
    simp
    ring
  rw [hm] at height_bound_prod
  exact height_bound_prod

private theorem weierstrass_criterion_of_modular_bounds (hG : modular_residue_near_orthogonality) (h_loc_2486 : modular_residue_correlation_bound) :
    dedekind_weierstrass_criterion_5 := by
  intro h_loc_11661 hW hU p n _ κ ρ J a b c τ hp0 hn hκ hρ h_le_2977 hθ hc ha hb haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear hτ hy hS
  have five_le_prime_1 : 5 ≤ p := five_le_of_matrix_bound hp0
  have hL : (2 : ℝ) ^ 150 ≤ log p := log_and_pow_le_of_threshold hp0
  have h2p := two_div_prime_le_inv_log hp0
  have hpf : ∀ _ : Unit, weierstrass_degree_bound_1 ≤ p := fun _ => hp0
  clear hp0
  have h_loc_11313 : 0 < log p := lt_of_lt_of_le (by positivity) hL
  have hlt_101 := residue_triple_sum_pos_of_large_im hG (hpf ()) hn hκ hτ hy
  have h_loc_10978 := residue_triple_norm_bound (p := p) κ τ
  have h_lt_798 := residue_square_sum_of_large_im hG (hpf ()) hκ ρ hτ hy
  have h_loc_8922 : ∀ g ∈ special_linear_fiber J, g 1 0 = 0 → g ≠ 1 → g ≠ -1 →
      ‖conjugate_dual_list_criterion (tensor_action_1 ρ g (period_coordinate_value κ τ)) (period_coordinate_value κ τ)‖ ≤
        (log p)⁻¹ * (∑ c, |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 :=
    fun g h_loc_11898 hlo_156 h1 h2 => modular_pairing_of_residue_bound h_loc_2486 (hpf ()) hn hκ hρ hτ hy hlo_156
      (special_linear_action_of_eigenvectors five_le_prime_1 hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear h_loc_11898 hlo_156 h1 h2)
  have hKr : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      (∀ c c' : ZMod 48, ‖conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value c τ) (modular_residue_value c' τ)‖ ≤
        s * (finite_complex_norm (modular_residue_value (p := p) c τ) * finite_complex_norm (modular_residue_value (p := p) c' τ))) →
      ‖conjugate_dual_list_criterion (tensor_action_1 ρ g (period_coordinate_value κ τ)) (period_coordinate_value κ τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
          (∑ c, |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 :=
    fun g hlo_156 s hs0 hs => modular_pairing_of_triangular hU (hpf ()) hκ hρ hτ hlo_156 hs0 hs
  have h_le_6544 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ c c' : ZMod 48,
      ‖conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value c τ) (modular_residue_value c' τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p *
          (finite_complex_norm (modular_residue_value (p := p) c τ) * finite_complex_norm (modular_residue_value (p := p) c' τ)) :=
    fun g hlo_156 c c' => residue_factor_norm_bound hU hρ (hpf ()) hτ g hlo_156 c c'
  have hei_109 := fun hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) => moderate_height_error_le_inv_log (hpf ()) hy hyp
  have h_loc_13721 := fun hyp : (p : ℝ) ^ (9 / 10 : ℝ) < τ.im => large_height_error_le_inv_log (hpf ()) hyp
  have he0 : 0 ≤ 100 * (1 + √(p / τ.im)) / √p := by positivity
  generalize (∑ c, |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) = S1
    at h_loc_10978 h_lt_798 h_loc_8922 hKr
  generalize (∑ c, (residue_triple_value κ c : ℝ) ^ 2 * (∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2) = D
    at hlt_101 h_loc_10978 h_lt_798
  generalize 100 * (1 + √(p / τ.im)) / √p = e at hKr h_le_6544 hei_109 h_loc_13721 he0
  set θ := period_coordinate_value (p := p) κ τ with h_arg_9025
  set N := special_linear_fiber J with hN
  set X : SL(2, ZMod p) → ℂ := fun g => conjugate_dual_list_criterion (tensor_action_1 ρ g θ) θ with hX
  have key : ∑ g ∈ N, X g = 0 := by
    rw [hX, ← tensor_pairing_sum_over_fiber, hS]
    simp [conjugate_dual_list_criterion]
  have h_le_3777 : (1 : SL(2, ZMod p)) ∈ N := by simp [N, special_linear_fiber]
  have h_loc_7437 : (-1 : SL(2, ZMod p)) ∈ N := by simp [N, special_linear_fiber]
  have eva_108 : (1 : SL(2, ZMod p)) ≠ -1 := sl_one_ne_neg_one (by omega)
  have hX1 : X 1 = ((finite_complex_norm θ ^ 2 : ℝ) : ℂ) := by simp only [X, tensor_action_one, pairing_self_eq_norm_sq]
  have h_loc_310 : X (-1) = ((finite_complex_norm θ ^ 2 : ℝ) : ℂ) := by simp only [X]; rw [hθ, pairing_self_eq_norm_sq]
  set R := (N.erase 1).erase (-1) with hR
  have hsum : ∑ g ∈ N, X g = X 1 + X (-1) + ∑ g ∈ R, X g := by
    rw [← Finset.add_sum_erase N X h_le_3777,
      ← Finset.add_sum_erase (N.erase 1) X (Finset.mem_erase.2 ⟨eva_108.symm, h_loc_7437⟩)]
    ring
  have h_loc_3608 : ∀ g ∈ R, g ∈ N ∧ g ≠ 1 ∧ g ≠ -1 := by
    intro g hg
    simp only [R, Finset.mem_erase] at hg
    exact ⟨hg.2.2, hg.2.1, hg.1⟩
  have exc_100 : 0 ≤ finite_complex_norm θ := Real.sqrt_nonneg _
  have h2 : 2 * finite_complex_norm θ ^ 2 ≤ ∑ g ∈ R, ‖X g‖ := by
    have hc : (((2 * finite_complex_norm θ ^ 2 : ℝ)) : ℂ) = -∑ g ∈ R, X g := by
      rw [hsum, hX1, h_loc_310] at key
      push_cast at key ⊢
      linear_combination key
    have h := congrArg norm hc
    rw [norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))] at h
    rw [h]
    exact norm_sum_le _ _
  rw [← Finset.sum_filter_add_sum_filter_not R (fun g => g 1 0 = 0)] at h2
  have h_le_8819 : 0 ≤ S1 ^ 2 := sq_nonneg _
  have h_loc_11844 : 0 ≤ (log p)⁻¹ := inv_nonneg.2 h_loc_11313.le
  have hT : ∑ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
    have hcard : (R.filter fun g => g 1 0 = 0).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (card_triangular_fiber_le five_le_prime_1 hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear)
      intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      obtain ⟨h_loc_11898, h1, h2⟩ := h_loc_3608 g hg.1
      exact ⟨h_loc_11898, hg.2, h1, h2⟩
    have hbound : ∀ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ (log p)⁻¹ * S1 ^ 2 := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨h_loc_11898, hg1, h_arg_7557⟩ := h_loc_3608 g hg.1
      exact h_loc_8922 g h_loc_11898 hg.2 hg1 h_arg_7557
    calc _ ≤ (R.filter fun g => g 1 0 = 0).card • ((log p)⁻¹ * S1 ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg h_loc_11844 h_le_8819)
  have hK : ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ 1 / log p * S1 ^ 2 := by
    by_cases hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤
          e * (((modular_matrix_index τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have hA : 0 ≤ ((modular_matrix_index τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p := by positivity
        have h := hKr g hg.2 _ (Real.sqrt_nonneg (((modular_matrix_index τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p))
          fun c c' => by
          have hll :
              0 ≤ finite_complex_norm (modular_residue_value (p := p) c τ) * finite_complex_norm (modular_residue_value (p := p) c' τ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          calc _ ≤ √(((modular_matrix_index τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
                (finite_complex_norm (modular_residue_value (p := p) c τ) *
                  finite_complex_norm (modular_residue_value (p := p) c' τ)) ^ 2) :=
                Real.le_sqrt_of_sq_le (by
                  rw [mul_pow (finite_complex_norm _)]
                  exact modular_entry_bound_of_im_le hW hU hρ (hpf ()) hτ hyp g c c')
            _ = _ := by rw [Real.sqrt_mul hA, Real.sqrt_sq hll]
        rw [Real.sq_sqrt hA] at h
        exact h
      calc _ ≤ ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0),
            e * (((modular_matrix_index τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := Finset.sum_le_sum hbound
        _ ≤ ∑ g ∈ N, e * (((modular_matrix_index τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => by positivity
          intro g hg
          exact (h_loc_3608 g (Finset.mem_filter.1 hg).1).1
        _ = e * ((∑ g ∈ N, (modular_matrix_index τ.im g : ℝ) + N.card * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ e * ((10 ^ 11 * p * log p ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          gcongr
          · exact fiber_estimate_of_eigenvectors h_loc_11661 (hpf ()) hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear hy hyp
          · exact_mod_cast card_special_linear_fiber_le five_le_prime_1 hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (hei_109 hyp) h_le_8819
    · push Not at hyp
      have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ e ^ 3 * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have h := hKr g hg.2 e he0 (h_le_6544 g hg.2)
        calc _ ≤ _ := h
          _ = _ := by ring
      have hcard : ((R.filter fun g => ¬ g 1 0 = 0).card : ℝ) ≤ 2 * p := by
        have := (Finset.card_le_card (s := R.filter fun g => ¬ g 1 0 = 0) (t := N)
          (fun g hg => (h_loc_3608 g (Finset.mem_filter.1 hg).1).1)).trans
          (card_special_linear_fiber_le five_le_prime_1 hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear)
        exact_mod_cast this
      calc _ ≤ (R.filter fun g => ¬ g 1 0 = 0).card • (e ^ 3 * S1 ^ 2) :=
            Finset.sum_le_card_nsmul _ _ _ hbound
        _ ≤ 2 * p * (e ^ 3 * S1 ^ 2) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg he0 3) h_le_8819)
        _ = 2 * p * e ^ 3 * S1 ^ 2 := by ring
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (h_loc_13721 hyp) h_le_8819
  have hfin : 2 * D ≤ 5 / log p * S1 ^ 2 := by
    have h3 : 2 * (p : ℝ)⁻¹ * S1 ^ 2 ≤ 1 / log p * S1 ^ 2 := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h2p h_le_8819
    have h4 : 2 * ((log p)⁻¹ * S1 ^ 2) = 2 * (1 / log p * S1 ^ 2) := by rw [one_div]
    have h5 : 5 / log p * S1 ^ 2 = 5 * (1 / log p * S1 ^ 2) := by ring
    nlinarith
  have abv_100 : 5 / log p * S1 ^ 2 ≤ 5 / log p * (48 ^ 3 * D) :=
    mul_le_mul_of_nonneg_left h_loc_10978 (div_nonneg (by norm_num) h_loc_11313.le)
  have h7 : 5 / log p * (48 ^ 3 * D) < 2 * D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h_loc_11313]
    have : (5 : ℝ) * 48 ^ 3 < 2 * 2 ^ 150 := by norm_num
    nlinarith
  linarith


theorem dedekind_weierstrass_criterion_12 : dedekind_weierstrass_criterion_5 :=
  weierstrass_criterion_of_modular_bounds prime_residue_auxiliary_bound modular_representation_estimate

end Corollaries_1
