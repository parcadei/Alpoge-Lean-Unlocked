import P.LogDegreeBoundLeTwiceHeight_M31947
import P.HeightZero_M25649

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm

private theorem abc_height_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem one_le_logarithmic_field_height (K : Type) [Field K] [NumberField K] : 1 ≤ logarithmic_field_height K := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h1 : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_nonneg hd
  have h2 : 0 ≤ log_discriminant K := div_nonneg (Real.log_nonneg hD) (by linarith)
  unfold logarithmic_field_height
  nlinarith

private theorem card_support_le_of_homogeneous {K : Type} [CommRing K] (G : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ local_congruence_of_intertwining ∈ G.support, ∀ k, local_congruence_of_intertwining k ≤ δ := fun local_congruence_of_intertwining hmo k =>
    ((Finsupp.le_degree k local_congruence_of_intertwining).trans (MvPolynomial.le_totalDegree hmo)).trans hδ
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun local_congruence_of_intertwining => (local_congruence_of_intertwining 0, local_congruence_of_intertwining 1)) (fun local_congruence_of_intertwining hmo => ?_) (fun a _ b _ hab => ?_)
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle local_congruence_of_intertwining hmo 0), Nat.lt_succ_of_le (hle local_congruence_of_intertwining hmo 1)⟩
        · simp only [Prod.mk.injEq] at hab
          ext k
          fin_cases k
          · exact hab.1
          · exact hab.2
    _ = (δ + 1) ^ 2 := by simp [sq]

private def indexed_presentation_estimate {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (h : Λ ≤ Λ')
    (M : PlaneModel_1.ProjectiveImageCriterion K δ Λ) : PlaneModel_1.ProjectiveImageCriterion K δ Λ' :=
  { M with
    sized := by
      have w : ∀ P n, PlaneModel_1.Sized_1 (K := K) P n Λ → PlaneModel_1.Sized_1 P n Λ' := fun P n hP =>
        ⟨hP.1, fun i => ⟨(hP.2 i).1, fun j => ((hP.2 i).2 j).trans h⟩⟩
      exact ⟨w _ _ M.sized.1, w _ _ M.sized.2.1, w _ _ M.sized.2.2.1, w _ _ M.sized.2.2.2⟩ }

theorem number_field_polynomial_property_11 : weierstrass_integral_model_condition_1 := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, y, hm0, -, hy⟩ := finite_place_condition_holds_3 K _ G.support fun local_congruence_of_intertwining => G.coeff local_congruence_of_intertwining
  set L := ∑ local_congruence_of_intertwining ∈ G.support, AbcStatement_1.ht (G.coeff local_congruence_of_intertwining) + 2 * logarithmic_field_height K with h_loc_21268
  have h_ne_zero_173 : 0 ≤ H := (abc_height_nonneg _).trans (hH 0)
  have hfE := one_le_logarithmic_field_height K
  have hS : ∑ local_congruence_of_intertwining ∈ G.support, AbcStatement_1.ht (G.coeff local_congruence_of_intertwining) ≤ (δ + 1) ^ 2 * H := by
    calc ∑ local_congruence_of_intertwining ∈ G.support, AbcStatement_1.ht (G.coeff local_congruence_of_intertwining) ≤ ∑ h_arg_14747 ∈ G.support, H := Finset.sum_le_sum fun local_congruence_of_intertwining _ => hH local_congruence_of_intertwining
      _ = G.support.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ + 1) ^ 2 * H := by
        gcongr
        exact_mod_cast card_support_le_of_homogeneous G hδ
  have hS0 : 0 ≤ ∑ local_congruence_of_intertwining ∈ G.support, AbcStatement_1.ht (G.coeff local_congruence_of_intertwining) := Finset.sum_nonneg fun local_congruence_of_intertwining _ => abc_height_nonneg _
  have hL : 0 ≤ L := by rw [h_loc_21268]; linarith
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ local_congruence_of_intertwining ∈ G.support, MvPolynomial.monomial local_congruence_of_intertwining (y local_congruence_of_intertwining)
  have hcoeff : ∀ local_congruence_of_intertwining, G₀.coeff local_congruence_of_intertwining = if local_congruence_of_intertwining ∈ G.support then y local_congruence_of_intertwining else 0 := fun local_congruence_of_intertwining => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have is_unit_of_matrix_base_change : G₀.map (algebraMap (𝓞 K) K) = (m : K) • G := by
    ext local_congruence_of_intertwining
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs with hmo
    · exact (hy local_congruence_of_intertwining hmo).1
    · rw [MvPolynomial.notMem_support_iff.mp hmo, map_zero, mul_zero]
  have h_loc_750 : ∀ local_congruence_of_intertwining, Real.log (max 1 (house ((G₀.coeff local_congruence_of_intertwining : 𝓞 K) : K))) ≤ L := fun local_congruence_of_intertwining => by
    rw [hcoeff]
    split_ifs with hmo
    · exact (hy local_congruence_of_intertwining hmo).2
    · simpa [NumberField.house] using hL
  have hm : (m : K) ≠ 0 := by exact_mod_cast hm0
  obtain ⟨M, Ω, _, _, C, y', g, hgen, h_mem_573, hg, h_loc_17065, h_mem_1423⟩ :=
    PlaneModel_1.integral_multiple_height_bound δ K i G H hδ hG hH G₀ m hm is_unit_of_matrix_base_change L hL h_loc_750
  have hsize : 5 * ((δ + 2 : ℕ) : ℝ) ^ 9 * (L + 1) ≤ ((δ + 2 : ℕ) : ℝ) ^ 16 * (H + logarithmic_field_height K) := by
    have prime_bound_le : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hq : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := by nlinarith
    have hX : 0 ≤ H + logarithmic_field_height K := by linarith
    have coefficient_norm_4 : L + 1 ≤ 3 * ((δ : ℝ) + 1) ^ 2 * (H + logarithmic_field_height K) := by
      have h1 : ((δ : ℝ) + 1) ^ 2 * H ≤ 3 * ((δ : ℝ) + 1) ^ 2 * H := by nlinarith
      have h2 : 3 * logarithmic_field_height K ≤ 3 * ((δ : ℝ) + 1) ^ 2 * logarithmic_field_height K := by nlinarith
      rw [h_loc_21268]
      linarith
    have h2 : (2 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have h_lt_382 : (16 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ ((δ : ℝ) + 2) ^ 4 := by gcongr
    have h1 : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have hc : 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 7 := by
      have hs : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
      have hp : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
      calc 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 4 * ((δ : ℝ) + 2) ^ 2 := by
            gcongr
            linarith
        _ = ((δ : ℝ) + 2) ^ 6 := by ring
        _ ≤ ((δ : ℝ) + 2) ^ 7 := hp
    have hp : (0 : ℝ) ≤ ((δ : ℝ) + 2) ^ 9 := by positivity
    push_cast
    calc 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * ((δ : ℝ) + 1) ^ 2 * (H + logarithmic_field_height K)) := by
          gcongr
      _ = ((δ : ℝ) + 2) ^ 9 * (15 * ((δ : ℝ) + 1) ^ 2) * (H + logarithmic_field_height K) := by ring
      _ ≤ ((δ : ℝ) + 2) ^ 9 * ((δ : ℝ) + 2) ^ 7 * (H + logarithmic_field_height K) := by gcongr
      _ = ((δ : ℝ) + 2) ^ 16 * (H + logarithmic_field_height K) := by ring
  push_cast at hsize
  have h_loc_18392 : (indexed_presentation_estimate hsize M).DifferentialCoordinateSystem i C y' := hgen
  exact ⟨indexed_presentation_estimate hsize M, Ω, ‹_›, ‹_›, C, y', g, h_loc_18392, h_mem_573, hg, h_loc_17065, h_mem_1423⟩

end w_arith.AllDegreesForm_1
