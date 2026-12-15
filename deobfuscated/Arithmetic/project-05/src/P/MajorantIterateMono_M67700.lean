module
public import P.FinsetSumDerivationsApply_M50162
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.is_integral_at_place
open w_arith.MonotoneChainCompleteness w_arith.V.EffectiveForm_1

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((le_self_pow (by omega) (by omega)).trans (hG.2 b))

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (prime_power_window_bounds_1 hG) h b

private theorem alg_of_size_mono_1 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem smooth_presentation_descent {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    {aev_100 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (τ a) = if a = b then 1 else 0)
    (D : Derivation ℚ K K) (x : K) : D x = ∑ j, aev_100 j x * D (τ j) := by
  conv_lhs => rw [derivation_eq_sum_log_derivatives has_deriv_at_radial_eval D]
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem radial_contraction_basis_estimate {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {K : Type} [Field K]
    [CharZero K] {n g : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ g)
    {aev_100 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (τ a) = if a = b then 1 else 0)
    {y : Fin n → K} (hy : ∀ i, Alg_102 g τ (y i)) (d : Fin n → Derivation ℚ K K)
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l j : Fin n) :
    Alg_102 (G^[6] g) τ (d l (τ j)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | form_nonneg_of_mem
  · exact l.elim0
  let E : FinitelyIndexedField := { K := K, τ := Fin n, y := τ, indep := hτ }
  have continuous_matrix_eq : ∀ b, b ≤ G b := prime_power_window_bounds_1 hG
  have hng : ∀ i, n ≤ G^[i] g := fun i => hn.trans (maj_100 hG (Nat.zero_le i) g)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → Alg_102 (G g) τ (m : K) := fun m hm =>
    (hL.1 E g _ _ (hy ⟨0, form_nonneg_of_mem⟩) (hy ⟨0, form_nonneg_of_mem⟩)).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  have h0 : Alg_102 (G g) τ (0 : K) := by simpa using hconst 0 (by norm_num)
  have h1 : Alg_102 (G g) τ (1 : K) := by simpa using hconst 1 (by norm_num)
  have h_loc_576 : ∀ i k, Alg_102 (G (G g)) τ (aev_100 k (y i)) := by
    intro i k
    have extended_function_family : E.Inv_100 (G g) (fun a => aev_100 k (E.y a)) := by
      refine ⟨?_, ?_, fun a => ?_⟩
      · change Fintype.card (Fin n) ≤ G g
        rw [Fintype.card_fin]; exact hng 1
      · rw [Fintype.card_fin]; exact hng 1
      · change Alg_102 (G g) τ (aev_100 k (τ a))
        rw [has_deriv_at_radial_eval a k]
        split_ifs
        exacts [h1, h0]
    exact hL.2.2.2.2.2.2.2.1 E (G g) (aev_100 k) (y i) extended_function_family (alg_of_size_mono_1 (continuous_matrix_eq g) (hy i))
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => aev_100 k (y i)
  have hMN : M * Matrix.of (fun k l => d l (τ k)) = 1 := by
    ext i l'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hd i l', smooth_presentation_descent has_deriv_at_radial_eval (d l') (y i)]
    rfl
  have com_102 : d l (τ j) = (M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det := by
    have h := congrFun (congrFun (Matrix.inv_eq_right_inv hMN) j) l
    rw [Matrix.of_apply] at h
    rw [← h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  have dif_105 : Alg_102 (G (G (G g))) τ M.det :=
    (hL.2.1 E (G (G g)) (Fin n)).2 M (by rw [Fintype.card_fin]; exact hng 2) fun i k => h_loc_576 i k
  have h_loc_12675 : Alg_102 (G (G (G g))) τ (M.updateRow l (Pi.single j 1)).det := by
    refine (hL.2.1 E (G (G g)) (Fin n)).2 _ (by rw [Fintype.card_fin]; exact hng 2) fun i k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [alg_of_size_mono_1 (continuous_matrix_eq _) h1, alg_of_size_mono_1 (continuous_matrix_eq _) h0]
    · exact h_loc_576 i k
  have hinv : Alg_102 (G (G (G (G g)))) τ (M.det)⁻¹ := (hL.1 E _ _ _ dif_105 dif_105).2.2.2.1
  have height_bound_prod :
      Alg_102 (G (G (G (G (G g))))) τ ((M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det) :=
    (hL.1 E _ _ _ hinv (alg_of_size_mono_1 (continuous_matrix_eq _) h_loc_12675)).2.1
  rw [com_102]
  exact alg_of_size_mono_1 (maj_100 hG (by norm_num : 5 ≤ 6) g) height_bound_prod

end w_arith.MonotoneChainCompleteness.is_integral_at_place
