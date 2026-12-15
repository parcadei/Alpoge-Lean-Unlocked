import P.HouseZero_M69078

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Polynomial w_arith.D w_arith.D.CharacteristicPhaseAction w_arith.D.CommonModulusApproximation_1

variable {F : Type} [Field F] [NumberField F]

theorem weight_affine_substitution_le (p : OrthogonalTripotentDecomposition F) (m : F) (j c : ℕ) :
    tripotent_weight (MvPolynomial.C (m ^ c) * affine_substitution_1 m (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [affine_monomial_expansion]
  refine (tripotent_weight_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (tripotent_weight_mul_le _ _).trans ?_
  rw [MvPolynomial.C_apply, tripotent_weight_monomial]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
  refine (tripotent_weight_mul_le _ _).trans ?_
  have h1 := (tripotent_weight_pow_le (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) (e 0)).trans
    (pow_le_pow_left₀ (tripotent_weight_nonneg _) (tripotent_weight_linear_le j) _)
  have h2 : tripotent_weight ((MvPolynomial.X 1 : OrthogonalTripotentDecomposition F) ^ e 1) ≤ 1 :=
    (tripotent_weight_pow_le _ _).trans (by rw [tripotent_weight_variable, one_pow])
  calc tripotent_weight ((MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ^ e 0) *
        tripotent_weight ((MvPolynomial.X 1 : OrthogonalTripotentDecomposition F) ^ e 1) ≤ (1 + (j : ℝ)) ^ e 0 * 1 :=
        mul_le_mul h1 h2 (tripotent_weight_nonneg _) (by positivity)
    _ = (1 + (j : ℝ)) ^ e 0 := mul_one _

theorem scaled_affine_substitution_mem_ideal (p : OrthogonalTripotentDecomposition F) (m : 𝓞 F) (j c : ℕ)
    (hint : ∀ e ∈ p.support, (m : F) * p.coeff e ∈ (algebraMap (𝓞 F) F).range)
    (hpos : ∀ e ∈ p.support, 1 ≤ e 0 + e 1 + c) :
    MvPolynomial.C ((m : F) ^ c) * affine_substitution_1 (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [affine_monomial_expansion]
  refine Subring.sum_mem _ fun e he => Subring.mul_mem _ ?_ (Subring.mul_mem _ (Subring.pow_mem _ ?_ _)
    (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := RingHom.mem_range.1 (hint e he)
    obtain ⟨k, hk⟩ : ∃ k, e 0 + e 1 + c = k + 1 := ⟨e 0 + e 1 + c - 1, by have := hpos e he; omega⟩
    refine ⟨MvPolynomial.C (y * m ^ k), ?_⟩
    rw [MvPolynomial.map_C, map_mul, map_pow, hy, hk, pow_succ]
    congr 1
    change (m : F) * p.coeff e * (m : F) ^ k = p.coeff e * ((m : F) ^ k * (m : F))
    ring
  · exact ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, by simp⟩
  · exact ⟨MvPolynomial.X 1, by simp⟩

theorem affine_substitution_height_bound {p : OrthogonalTripotentDecomposition F} {n : ℕ} (hp : p.IsHomogeneous n) (m : F) (j c : ℕ)
    (hnc : 1 ≤ n + c) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (hm : Real.log (max 1 (house m)) ≤ B)
    (projection_intertwines_matrix : ∀ e, Real.log (max 1 (house (m * p.coeff e))) ≤ B) (hj : Real.log (1 + j) ≤ ℓ) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((MvPolynomial.C (m ^ c) * affine_substitution_1 m (j : F) p).coeff e'))) ≤
      n + (n + c) * B + n * ℓ := by
  have h_le_1496 : house m ≤ Real.exp B := house_le_exp_of_height_bound hm
  have h_loc_25135 : 1 + (j : ℝ) ≤ Real.exp ℓ := (Real.log_le_iff_le_exp (by positivity)).1 hj
  have h_loc_5629 : ∀ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤
      Real.exp ((n + c) * B + n * ℓ) := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    rw [binary_weight_eq_sum] at hw
    rw [hw]
    obtain ⟨k, hk⟩ : ∃ k, n + c = k + 1 := ⟨n + c - 1, by omega⟩
    have h1 : house (p.coeff e * m ^ (n + c)) ≤ Real.exp B ^ (n + c) := by
      rw [hk, pow_succ, pow_succ, show p.coeff e * (m ^ k * m) = (m * p.coeff e) * m ^ k by ring]
      calc house ((m * p.coeff e) * m ^ k) ≤ house (m * p.coeff e) * house (m ^ k) := house_mul_le _ _
        _ ≤ Real.exp B * Real.exp B ^ k :=
            mul_le_mul (house_le_exp_of_height_bound (projection_intertwines_matrix e)) ((house_pow _ _).le.trans
              (pow_le_pow_left₀ (house_nonneg _) h_le_1496 _)) (house_nonneg _) (Real.exp_pos _).le
        _ = Real.exp B ^ k * Real.exp B := mul_comm _ _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp ℓ ^ n :=
      calc (1 + (j : ℝ)) ^ e 0 ≤ Real.exp ℓ ^ e 0 := pow_le_pow_left₀ (by positivity) h_loc_25135 _
        _ ≤ Real.exp ℓ ^ n := pow_le_pow_right₀ (Real.one_le_exp hℓ) (by omega)
    calc house (p.coeff e * m ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ Real.exp B ^ (n + c) * Real.exp ℓ ^ n := mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = Real.exp ((n + c) * B + n * ℓ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hsum := weight_affine_substitution_le p m j c
  have hcard := binary_support_card_bound hp
  have hT : 0 ≤ (n : ℝ) + (n + c) * B + n * ℓ := by positivity
  refine log_max_house_le hT ?_
  refine (house_coeff_le_tripotent_weight _ _).trans (hsum.trans ?_)
  calc ∑ e ∈ p.support, house (p.coeff e * m ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ ∑ e ∈ p.support, Real.exp ((n + c) * B + n * ℓ) := Finset.sum_le_sum h_loc_5629
    _ = p.support.card * Real.exp ((n + c) * B + n * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp n * Real.exp ((n + c) * B + n * ℓ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (p.support.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
          _ ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    _ = Real.exp (n + (n + c) * B + n * ℓ) := by rw [← Real.exp_add]; ring_nf

end w_arith.AllDegreesForm_1
