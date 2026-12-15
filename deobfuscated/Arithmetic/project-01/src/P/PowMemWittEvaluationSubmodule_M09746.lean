import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace parameter_fiber_polynomial_interpolation

theorem index_le_mul_sum (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : Mat_100 fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, exists_ring_maps_with_nilpotent_images p I l := by
  simp only [index, exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring

theorem pow_mem_witt_evaluation_submodule (exists_bihomogeneous_coordinates : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ witt_evaluation_submodule p K n x a) : ∀ N : ℕ, y ^ N ∈ witt_evaluation_submodule p K n x (N * a)
  | 0 => by simpa using (exists_bihomogeneous_coordinates p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (exists_bihomogeneous_coordinates p K n η S x).2.2.1 _ _ _ _ (pow_mem_witt_evaluation_submodule exists_bihomogeneous_coordinates p K n x a y hy N) hy
    convert this using 2
    push_cast; ring

theorem pow_coeff_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, pow_coeff_zero a n, pow_succ]

end parameter_fiber_polynomial_interpolation

open parameter_fiber_polynomial_interpolation

theorem polynomial_interpolation : parameter_fiber_polynomial_interpolation := by
  intro exists_bihomogeneous_coordinates dom G finite_encoding_criterion m D
  obtain ⟨e, he, product_index_transfer⟩ := finite_encoding_criterion m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk hei_109
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.g_lt_prime
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := product_index_transfer p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.witt_auxiliary_polynomial_of_char_p.1 hc.witt_auxiliary_polynomial_of_char_p.2.1 fun I hI => by
    refine hei_109 I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, exists_ring_maps_with_nilpotent_images p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have projection_intertwines_matrix : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (polynomial_complexity_bound_6 m D (s + r)) I
        ≤ polynomial_complexity_bound_6 m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (index_le_mul_sum p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (generated_degree_bound m D (s + r) + 1) * p ^ m := by
          rw [generated_degree_bound, ← mul_assoc, add_mul, one_mul]; omega
  have lw := exists_bihomogeneous_coordinates p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.val_111.2 f
    have le := exists_bihomogeneous_coordinates p K (m + 1) _ S (P.eval2_pderiv_sum_smul_map z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [pow_coeff_zero, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.deg_101.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have h_loc_6084 : bounded_adjoin_representation p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, pow_coeff_zero]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (pow_mem_witt_evaluation_submodule exists_bihomogeneous_coordinates p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : witt_evaluation_submodule p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => h_loc_6084).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : witt_evaluation_submodule p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ witt_evaluation_submodule p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [pow_coeff_zero, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', combine_arithmetic_bounds⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := pow_mem_witt_evaluation_submodule exists_bihomogeneous_coordinates p K (m + 1) w _ _ (combine_arithmetic_bounds 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp

end w_arith.FixedDegree_1
