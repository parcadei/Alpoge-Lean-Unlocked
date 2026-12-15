module
public import P.BoundedProjectiveMap_M62262
public import P.EvalSmulOfHomogeneousTernary_M67440
public import P.FiniteCoordinateEstimate_M49423

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 ProjectiveLineMap

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_eval_le_one_of_coeff_le_one {v : HeightOneSpectrum (𝓞 F)} {p : F[X]} {a : F}
    (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (p.eval a) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp k) (pow_le_one' ha k)

private lemma valuation_polynomial_combination_le_one {v : HeightOneSpectrum (𝓞 F)} {A B u w : F[X]} {a : F}
    (h_loc_9115 : u * A + w * B = 1) (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (ha : v.valuation F a ≤ 1) (hA : v.valuation F (A.eval a) < 1) :
    v.valuation F (B.eval a) = 1 := by
  have h₁ : u.eval a * A.eval a + w.eval a * B.eval a = 1 := by
    simpa using congrArg (Polynomial.eval a) h_loc_9115
  have hlt : v.valuation F (u.eval a * A.eval a) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valuation_eval_le_one_of_coeff_le_one hu ha)).trans_lt hA
  have h₂ : v.valuation F (w.eval a * B.eval a) = 1 := by
    rw [← Valuation.map_one_sub_of_lt _ hlt, ← h₁, add_sub_cancel_left]
  rw [map_mul] at h₂
  exact le_antisymm (valuation_eval_le_one_of_coeff_le_one hB ha)
    (h₂.symm.le.trans (mul_le_of_le_one_left' (valuation_eval_le_one_of_coeff_le_one hw ha)))

private lemma lift_lower_bound {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (6 * (G^[4] g + 1)) * G^[4] g ≤ G' g := by
  have hG := hL.1
  have h₆ : 6 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.thousand_le_majorant g)) (by norm_num)
  have h₁ : G^[4] g + 1 ≤ G^[5] g := hG.lev_100 le_rfl (by omega)
  have h₂ : 6 * (G^[4] g + 1) ≤ G^[6] g := hG.mat_101 (hG.up h₆ (by norm_num)) h₁
  have h₃ : 2 * (6 * (G^[4] g + 1)) ≤ G^[7] g :=
    hG.mat_101 (hG.up (show 2 ≤ G^[4] g by omega) (by norm_num)) h₂
  exact hL.le (hG.mat_101 h₃ (hG.up le_rfl (by norm_num))) (by norm_num)

theorem dedekind_field_estimate_3 : dedekind_prime_condition_18 := by
  classical
  intro G G' hL h_loc_24408 hNe h_arg_12386 hDiv h_loc_12193 h_arg_4676 g F _ _ d f β i P Q hd hf hβ hi h_loc_542 hPQ hcop
  have hG := hL.1
  set T := exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) with h_arg_13751
  set B := exists_nonzero_integer_specialization (f.iterate_forms i 1) with h_arg_8588
  obtain ⟨hle_123, h_loc_7283⟩ := h_arg_12386 g F d f β i hf hβ hi
  have hPb : polynomial_growth_in_rational_combinations (G (G g)) P := hDiv (G g) F T P (hNe F d f β i hd) hle_123 h_loc_542 ⟨Q, hPQ⟩
  have hQb : polynomial_growth_in_rational_combinations (G (G (G g))) Q :=
    h_arg_4676 (G (G g)) F P Q h_loc_542.ne_zero hPb (hPQ ▸ hle_123.mono (hG.le_iterate_of_growth 1 (G g)))
  obtain ⟨u₁, w₁, hu₁, hw₁, hb₁⟩ :=
    h_loc_12193 (G (G (G g))) F P Q (hPb.mono (hG.le_iterate_of_growth 1 _)) hQb hcop
  obtain ⟨finite_index_system_data, w₂, hu₂, hw₂, hb₂⟩ := h_loc_12193 (G g) F T B hle_123 h_loc_7283 (coprime_auxiliary_iterate f β i)
  set K := G^[4] g with hK
  have hle (j : ℕ) (hj : j ≤ 4) : G^[j] g ≤ K := hG.iterate_le_size_add_mul hj le_rfl
  let p : Fin 6 → F[X] := ![Q, B, u₁, w₁, finite_index_system_data, w₂]
  have hp : ∀ j, polynomial_growth_in_rational_combinations K (p j) := by
    intro j
    fin_cases j
    · exact hQb.mono (hle 3 (by norm_num))
    · exact h_loc_7283.mono (hle 1 (by norm_num))
    · exact hu₁
    · exact hw₁
    · exact hu₂.mono (hle 2 (by norm_num))
    · exact hw₂.mono (hle 2 (by norm_num))
  let Y : Finset F := (Finset.univ ×ˢ Finset.range (K + 1)).image fun jacobian_matrix_identity => (p jacobian_matrix_identity.1).coeff jacobian_matrix_identity.2
  have h_le_4342 : Y.card ≤ 6 * (K + 1) :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have h_le_3852 : ∀ y ∈ Y, ht y ≤ (K : ℝ) := by
    intro y hy
    obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hp j).2 k
  obtain ⟨S, hS, h_arg_5820⟩ := h_loc_24408 F Y K h_le_3852
  refine ⟨S, ?_, fun v wed_100 a ha hPa h_arg_508 => ?_⟩
  · calc finite_prime_weight S ≤ 2 * Y.card * (K : ℝ) := hS
      _ ≤ 2 * ((6 * (K + 1) : ℕ) : ℝ) * K := by gcongr
      _ = ((2 * (6 * (K + 1)) * K : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast lift_lower_bound hL g
  have hint (j : Fin 6) (k : ℕ) : v.valuation F ((p j).coeff k) ≤ 1 := by
    by_cases h0 : (p j).coeff k = 0
    · simp [h0]
    refine (h_arg_5820 v wed_100 _ (Finset.mem_image.2 ⟨(j, k), ?_, rfl⟩) h0).le
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
      (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero h0).trans (hp j).1))⟩
  have hQa : v.valuation F (Q.eval a) = 1 :=
    valuation_polynomial_combination_le_one hb₁ (hint 2) (hint 3) (hint 0) ha hPa
  have h_le_4924 : v.valuation F (T.eval a) = v.valuation F (P.eval a) := by
    rw [hPQ, eval_mul, map_mul, hQa, mul_one]
  have h_le_6021 : v.valuation F (B.eval a) = 1 :=
    valuation_polynomial_combination_le_one hb₂ (hint 4) (hint 5) (hint 1) ha (h_le_4924 ▸ hPa)
  have hx := finite_coordinate_estimate_1 F d f i ![a, 1]
  have h₁ : (f.apply^[i] ![a, 1]) 1 = B.eval a := by
    rw [hx, h_arg_8588, eval_specialization_eq_eval]
  have h₀ : (f.apply^[i] ![a, 1]) 0 - β * (f.apply^[i] ![a, 1]) 1 = T.eval a := by
    rw [hx, h_arg_13751, eval_specialization_eq_eval]
    simp [binary_auxiliary_polynomial_1]
  have hx₁ : (f.apply^[i] ![a, 1]) 1 ≠ 0 := fun h => by simp [h₁ ▸ h] at h_le_6021
  refine ⟨by rw [ideal_relation_condition, h₀, h₁, h_le_6021, h_le_4924]; exact hPa, fun y hy => ?_⟩
  rw [← mul_div_cancel_right₀ β hx₁, ← sub_div, map_div₀, h₀, h₁, h_le_6021, div_one, h_le_4924]
  exact h_arg_508 y hy

end Corollaries_1.NumberFieldPolynomials_4
