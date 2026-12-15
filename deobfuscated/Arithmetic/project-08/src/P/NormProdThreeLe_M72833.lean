module
public import P.FiveLeOfMatrixBound_M29196
public import P.ConjugateDualListCriterion_M42047
public import P.ModularResidueNearOrthogonality_M00679

@[expose] public section

namespace Corollaries_1.PrimeResidues_3

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem norm_character_sum_le (φ : ZMod p → ℂ) (s t : ZMod p) : ‖character_sum φ s t‖ ≤ finite_complex_norm φ ^ 2 := by
  unfold character_sum
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖φ (x + s) * (starRingEnd ℂ) (φ x) * residue_character_1 (-(2 * x + s) * t)‖ =
      ‖φ (x + s)‖ * ‖φ x‖ := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_residue_character_1, mul_one]
  simp only [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have hs : ∑ x : ZMod p, ‖φ (x + s)‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => rfl
  rw [hs, finite_complex_norm, sq]

theorem modular_entry_bound_of_im_le (hW : weierstrass_uniformity_condition) (hU : weierstrass_reduction_condition)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : representation_condition ρ) (hp : weierstrass_degree_bound_1 ≤ p)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p))
    (c c' : ZMod 48) :
    ‖conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value (p := p) c τ) (modular_residue_value (p := p) c' τ)‖ ^ 2 ≤
      ((modular_matrix_index τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
        (finite_complex_norm (modular_residue_value (p := p) c τ) ^ 2 * finite_complex_norm (modular_residue_value (p := p) c' τ) ^ 2) := by
  classical
  set u := modular_residue_value (p := p) c τ with hu
  set u' := modular_residue_value (p := p) c' τ with hu'
  have five_le_prime_1 : 5 ≤ p := five_le_of_matrix_bound hp
  have hA : ∀ φ : ZMod p → ℂ, (∑ x, ‖φ x‖ ^ 2) = finite_complex_norm φ ^ 2 := fun φ =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_le_8422 := hW p ρ five_le_prime_1 hρ g u u'
  have heq : conjugate_dual_list_criterion (ρ g *ᵥ u) u' = star u' ⬝ᵥ (ρ g *ᵥ u) := by
    unfold conjugate_dual_list_criterion dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm]
  have h_ne_zero_861 : 0 ≤ finite_complex_norm u ^ 2 := by positivity
  have h_loc_19417 : 0 ≤ finite_complex_norm u' ^ 2 := by positivity
  have h_loc_18478 : 0 ≤ finite_complex_norm u ^ 2 * finite_complex_norm u' ^ 2 := mul_nonneg h_ne_zero_861 h_loc_19417
  have hq : (0 : ℝ) < (p : ℝ) ^ 9 := by positivity
  have h_loc_18716 : finite_complex_norm u ^ 2 * finite_complex_norm u' ^ 2 * (1 / (p : ℝ) ^ 9) ≤
      finite_complex_norm u ^ 2 * finite_complex_norm u' ^ 2 * (2 / (p : ℝ) ^ 9) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq.le) h_loc_18478
  have h_loc_24483 : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 9 := by positivity
  have h_loc_5629 : ∀ v : Fin 2 → ZMod p,
      ‖character_sum u (v 1) (v 0)‖ * ‖character_sum u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        finite_complex_norm u ^ 2 * finite_complex_norm u' ^ 2 *
          ((if modular_vector_condition p τ.im v ∧ modular_vector_condition p τ.im (g.1 *ᵥ v) then 1 else 0) + 2 / (p : ℝ) ^ 9) := by
    intro v
    have hb1 := (hU p c τ hp hτ).2 hy (v 1) (v 0)
    have hb2 := (hU p c' τ hp hτ).2 hy ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    rw [hA u] at hb1
    rw [hA u'] at hb2
    have tez_100 := norm_character_sum_le u (v 1) (v 0)
    have twm_100 := norm_character_sum_le u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have n1 := norm_nonneg (character_sum u (v 1) (v 0))
    have power_growth_estimate_of_le_pow := norm_nonneg (character_sum u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0))
    by_cases h : modular_vector_condition p τ.im v ∧ modular_vector_condition p τ.im (g.1 *ᵥ v)
    · rw [if_pos h]
      calc _ ≤ finite_complex_norm u ^ 2 * finite_complex_norm u' ^ 2 := mul_le_mul tez_100 twm_100 power_growth_estimate_of_le_pow h_ne_zero_861
        _ ≤ _ := le_mul_of_one_le_right h_loc_18478 (by linarith)
    · rw [if_neg h, zero_add]
      rcases not_and_or.1 h with h1 | h1
      · have h_loc_12395 : ‖character_sum u (v 1) (v 0)‖ ≤ finite_complex_norm u ^ 2 / (p : ℝ) ^ 9 := hb1.resolve_right h1
        calc _ ≤ finite_complex_norm u ^ 2 / (p : ℝ) ^ 9 * finite_complex_norm u' ^ 2 := mul_le_mul h_loc_12395 twm_100 power_growth_estimate_of_le_pow (by positivity)
          _ = finite_complex_norm u ^ 2 * finite_complex_norm u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := h_loc_18716
      · have hb2' : ‖character_sum u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤ finite_complex_norm u' ^ 2 / (p : ℝ) ^ 9 :=
          hb2.resolve_right h1
        calc _ ≤ finite_complex_norm u ^ 2 * (finite_complex_norm u' ^ 2 / (p : ℝ) ^ 9) := mul_le_mul tez_100 hb2' power_growth_estimate_of_le_pow h_ne_zero_861
          _ = finite_complex_norm u ^ 2 * finite_complex_norm u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := h_loc_18716
  have hsum : ∑ v : Fin 2 → ZMod p,
      ‖character_sum u (v 1) (v 0)‖ * ‖character_sum u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        finite_complex_norm u ^ 2 * finite_complex_norm u' ^ 2 * ((modular_matrix_index τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) := by
    refine (Finset.sum_le_sum fun v _ => h_loc_5629 v).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · rw [modular_matrix_index, Finset.card_filter]
      push_cast
      rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, heq]
  calc ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 * p = p * ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 := by ring
    _ ≤ _ := h_le_8422.trans hsum
    _ = _ := by ring

theorem residue_factor_norm_bound (hU : weierstrass_reduction_condition) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : representation_condition ρ) (hp : weierstrass_degree_bound_1 ≤ p) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (c c' : ZMod 48) :
    ‖conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value (p := p) c τ) (modular_residue_value (p := p) c' τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * (finite_complex_norm (modular_residue_value (p := p) c τ) * finite_complex_norm (modular_residue_value (p := p) c' τ)) := by
  set K : ℝ := 100 * (1 + √(p / τ.im)) with h_loc_10744
  have hK : 0 ≤ K := by positivity
  have h1 := bounded_of_degree_and_coeffs (modular_residue_value (p := p) c τ) K hK ((hU p c τ hp hτ).1)
  have h2 := bounded_of_degree_and_coeffs (modular_residue_value (p := p) c' τ) K hK ((hU p c' τ hp hτ).1)
  have h3 := scaled_matrix_coefficient_bound hρ g hg (modular_residue_value (p := p) c τ) (modular_residue_value (p := p) c' τ)
  have hp0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have exc_100 : 0 ≤ finite_complex_norm (modular_residue_value (p := p) c' τ) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ ∑ x, ‖modular_residue_value (p := p) c' τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : (∑ x, ‖modular_residue_value (p := p) c τ x‖) * ∑ x, ‖modular_residue_value (p := p) c' τ x‖ ≤
      K * (finite_complex_norm (modular_residue_value (p := p) c τ) * finite_complex_norm (modular_residue_value (p := p) c' τ)) := by
    calc _ ≤ (√K * finite_complex_norm (modular_residue_value (p := p) c τ)) * (√K * finite_complex_norm (modular_residue_value (p := p) c' τ)) :=
          mul_le_mul h1 h2 hs1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (√K * √K) * (finite_complex_norm (modular_residue_value (p := p) c τ) * finite_complex_norm (modular_residue_value (p := p) c' τ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


theorem residue_triple_sq_eq_zero_or_one {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) (c : Fin 3 → ZMod 48) :
    residue_triple_value κ c ^ 2 = 0 ∨ residue_triple_value κ c ^ 2 = 1 := by
  unfold residue_triple_value
  rw [hκ.1]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem abs_residue_triple_value_eq_sq {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) (c : Fin 3 → ZMod 48) :
    |(residue_triple_value κ c : ℝ)| = (residue_triple_value κ c : ℝ) ^ 2 := by
  rcases residue_triple_sq_eq_zero_or_one hκ c with h | h
  · have h0 : residue_triple_value κ c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp [h0]
  · have h1 : (residue_triple_value κ c : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [h1]
    have : |(residue_triple_value κ c : ℝ)| ^ 2 = 1 := by rw [sq_abs, h1]
    nlinarith [abs_nonneg (residue_triple_value κ c : ℝ)]

theorem residue_triple_zero {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : modular_weight_condition_1 n κ) : residue_triple_value κ 0 = 0 := by
  have h := hκ.1 (fun _ => 0)
  have eva_108 : ¬ ((6 : ℤ) ∣ ∑ i, (fun _ : Fin 3 => (0 : ℤ)) i ∧
      (fun _ : Fin 3 => (0 : ℤ)) ⬝ᵥ (fun _ => 0) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [dotProduct, mul_zero, Finset.sum_const_zero] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [if_neg eva_108] at h
  have h0 : κ (fun _ => 0) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  unfold residue_triple_value
  simpa using h0

theorem exists_residue_triple_ne_zero {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : modular_weight_condition_1 n κ) : ∃ c, residue_triple_value κ c ≠ 0 := by
  have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i → v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
      ∃ c, residue_triple_value κ c ≠ 0 := by
    intro v h1 h2
    refine ⟨fun i => (v i : ZMod 48), ?_⟩
    rw [residue_triple_value_cast hκ]
    intro h0
    have h := hκ.1 v
    rw [if_pos ⟨h1, h2⟩, h0] at h
    norm_num at h
  rcases hn with rfl | rfl | rfl | rfl
  · exact key ![1, -1, 0] (by decide) (by decide)
  · exact key ![3, 2, 1] (by decide) (by decide)
  · exact key ![-4, 3, 1] (by decide) (by decide)
  · exact key ![-5, 3, 2] (by decide) (by decide)

theorem norm_prod_three_le {z : Fin 3 → ℂ} {m x x' : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (h : ∀ i, ‖z i‖ ≤ m i * (x i * x' i)) :
    ‖∏ i, z i‖ ≤ (∏ i, m i) * ((∏ i, x i) * ∏ i, x' i) := by
  rw [norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h i

theorem tensor_pairing_sum_over_fiber (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ ψ : (Fin 3 → ZMod p) → ℂ) :
    conjugate_dual_list_criterion (representation_transform ρ J φ) ψ = ∑ g ∈ special_linear_fiber J, conjugate_dual_list_criterion (tensor_action_1 ρ g φ) ψ := by
  unfold conjugate_dual_list_criterion representation_transform
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem residue_product_norm_estimate {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) (M : ℝ)
    (hM : ∀ c c' : Fin 3 → ZMod 48, residue_triple_value κ c ≠ 0 → residue_triple_value κ c' ≠ 0 →
      ‖∏ i, conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value (c i) τ) (modular_residue_value (c' i) τ)‖ ≤
        M * ((∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c' i) τ))) :
    ‖conjugate_dual_list_criterion (tensor_action_1 ρ g (period_coordinate_value κ τ)) (period_coordinate_value κ τ)‖ ≤
      M * (∑ c, |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 := by
  rw [period_pairing_eq_residue_sum hκ, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h0 : residue_triple_value κ c = 0
  · simp [h0]
  by_cases h_loc_23187 : residue_triple_value κ c' = 0
  · simp [h_loc_23187]
  calc |(residue_triple_value κ c : ℝ)| * |(residue_triple_value κ c' : ℝ)| *
        ‖∏ i, conjugate_dual_list_criterion (ρ g *ᵥ modular_residue_value (c i) τ) (modular_residue_value (c' i) τ)‖ ≤
      |(residue_triple_value κ c : ℝ)| * |(residue_triple_value κ c' : ℝ)| *
        (M * ((∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c' i) τ))) :=
        mul_le_mul_of_nonneg_left (hM c c' h0 h_loc_23187) (by positivity)
    _ = _ := by ring

theorem residue_square_sum_of_large_im (hG : modular_residue_near_orthogonality) (hp : weierstrass_degree_bound_1 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    (∑ c, (residue_triple_value κ c : ℝ) ^ 2 * (∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2) -
        (p : ℝ)⁻¹ * (∑ c, |(residue_triple_value κ c : ℝ)| * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) ^ 2 ≤
      finite_complex_norm (period_coordinate_value (p := p) κ τ) ^ 2 := by
  set CompatibleTorsionAction : (Fin 3 → ZMod 48) → ℝ := fun c => ∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)
  set T : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' =>
    (residue_triple_value κ c : ℂ) * (residue_triple_value κ c' : ℂ) * ∏ i, conjugate_dual_list_criterion (modular_residue_value (p := p) (c i) τ) (modular_residue_value (c' i) τ)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : conjugate_dual_list_criterion (period_coordinate_value (p := p) κ τ) (period_coordinate_value (p := p) κ τ) = ∑ c, ∑ c', T c c' := by
    have h := period_pairing_eq_residue_sum hκ ρ 1 τ
    rw [tensor_action_one] at h
    rw [h]
    simp only [map_one, one_mulVec, T]
  have hdiag : ∀ c, T c c = (((residue_triple_value κ c : ℝ) ^ 2 * CompatibleTorsionAction c ^ 2 : ℝ) : ℂ) := by
    intro c
    simp only [T, CompatibleTorsionAction, pairing_self_eq_norm_sq]
    push_cast
    rw [Finset.prod_pow]
    ring
  have hoff : ∀ c c', c' ≠ c → ‖T c c'‖ ≤ (p : ℝ)⁻¹ * (|(residue_triple_value κ c : ℝ)| * CompatibleTorsionAction c * (|(residue_triple_value κ c' : ℝ)| * CompatibleTorsionAction c')) := by
    intro c c' eva_108
    obtain ⟨i0, mul_vec_mem_kernel⟩ : ∃ i0, c i0 ≠ c' i0 := by
      by_contra h
      push_neg at h
      exact eva_108 (funext h).symm
    have hb : ∀ i, ‖conjugate_dual_list_criterion (modular_residue_value (p := p) (c i) τ) (modular_residue_value (c' i) τ)‖ ≤
        (if i = i0 then (p : ℝ)⁻¹ else 1) *
          (finite_complex_norm (modular_residue_value (p := p) (c i) τ) * finite_complex_norm (modular_residue_value (p := p) (c' i) τ)) := by
      intro i
      split_ifs with hi
      · subst hi
        have := (hG p τ hp hτ hy).2 (c i) (c' i) mul_vec_mem_kernel
        unfold conjugate_dual_list_criterion finite_complex_norm
        calc _ ≤ _ := this
          _ = _ := by ring
      · rw [one_mul]; exact norm_pairing_le_product_norms _ _
    have height_bound_prod := norm_prod_three_le (fun i => by split_ifs <;> positivity)
      (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (p : ℝ)⁻¹)] at height_bound_prod
    simp only [Finset.mem_univ, if_true] at height_bound_prod
    simp only [T, norm_mul, Complex.norm_intCast, CompatibleTorsionAction]
    calc |(residue_triple_value κ c : ℝ)| * |(residue_triple_value κ c' : ℝ)| *
          ‖∏ i, conjugate_dual_list_criterion (modular_residue_value (p := p) (c i) τ) (modular_residue_value (c' i) τ)‖ ≤
        |(residue_triple_value κ c : ℝ)| * |(residue_triple_value κ c' : ℝ)| * ((p : ℝ)⁻¹ *
          ((∏ i, finite_complex_norm (modular_residue_value (p := p) (c i) τ)) * ∏ i, finite_complex_norm (modular_residue_value (p := p) (c' i) τ))) :=
          mul_le_mul_of_nonneg_left height_bound_prod (by positivity)
      _ = _ := by ring
  set R : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' => if c' = c then 0 else T c c'
  have hsplit : ∑ c, ∑ c', T c c' = ∑ c, T c c + ∑ c, ∑ c', R c c' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∀ c', T c c' = (if c' = c then T c c else 0) + R c c' := by
      intro c'
      simp only [R]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun c' _ => this c', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hR : ‖∑ c, ∑ c', R c c'‖ ≤ (p : ℝ)⁻¹ * (∑ c, |(residue_triple_value κ c : ℝ)| * CompatibleTorsionAction c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    simp only [R]
    split_ifs with h
    · have : 0 ≤ CompatibleTorsionAction c := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      have : 0 ≤ CompatibleTorsionAction c' := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [norm_zero]
      positivity
    · exact hoff c c' h
  have twisted_real_part_cosine_bound : finite_complex_norm (period_coordinate_value (p := p) κ τ) ^ 2 = (conjugate_dual_list_criterion (period_coordinate_value (p := p) κ τ) (period_coordinate_value κ τ)).re := by
    rw [pairing_self_eq_norm_sq, Complex.ofReal_re]
  have hd : (∑ c, T c c).re = ∑ c, (residue_triple_value κ c : ℝ) ^ 2 * CompatibleTorsionAction c ^ 2 := by
    simp only [hdiag]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [twisted_real_part_cosine_bound, parabolic_lie_automorphism_exp_of_nilpotent_ad, hsplit, Complex.add_re, hd]
  have h2 := Complex.abs_re_le_norm (∑ c, ∑ c', R c c')
  have h3 := neg_abs_le (∑ c, ∑ c', R c c').re
  simp only [CompatibleTorsionAction] at hR ⊢
  linarith

end Corollaries_1.PrimeResidues_3
