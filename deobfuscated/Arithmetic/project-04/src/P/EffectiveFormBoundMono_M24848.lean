import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Module w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition DenseRationalPlaceSystem

private theorem prime_window_strictly_increases {G : ℕ → ℕ} (h : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h.2 b)

private theorem mul_le_of_prime_power_window {G : ℕ → ℕ} (h : w_arith.V.EffectiveForm_1.Num_100 G) {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y ≤ G b :=
  calc x * y ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

private theorem iterate_mono_of_prime_power_window_1 {G : ℕ → ℕ} (h : w_arith.V.EffectiveForm_1.Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (Function.id_le_iterate_of_id_le (fun c => (prime_window_strictly_increases h c).le) k b)

private theorem effective_form_bound_mono {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem exceptional_mono_1 {e e' : ℕ} {σ K : Type} [CommRing K] {t : σ → K} (h : Exceptional_1 e t)
    (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, ht⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb he, ht⟩

private theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x :=
  exceptional_mono_1 h hg

private theorem polynomial_size_bounds_mono_2 {Q : System} {g g' : ℕ} (h : Q.Pol_100 g) (hg : g ≤ g') : Q.Pol_100 g' :=
  ⟨h.1.trans hg, fun i => ⟨effective_form_bound_mono (h.2 i).1 hg, fun S => ⟨effective_form_bound_mono ((h.2 i).2 S).1 hg,
    effective_form_bound_mono ((h.2 i).2 S).2 hg⟩⟩⟩

private theorem system_condition_mono {n g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : polynomial_direction_condition_1 g z) (hg : g ≤ g') :
    polynomial_direction_condition_1 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => alg_111 (hw l) hg, hgen⟩

private theorem invariant_siegel_family_mono_2 {n r s s' : ℕ} {X : Mie_100 n} {e : Fin r → X.K} (h : X.Inv_100 s e) (hs : s ≤ s') :
    X.Inv_100 s' e :=
  ⟨h.1.trans hs, fun i => alg_111 (h.2 i) hs⟩

private theorem arithmetic_scale_of_bound_le {Q : System} {n s s' : ℕ} {X : Mie_100 n} {x : Fin Q.N → X.K} (h : Q.ArithmeticScaleConditions X s x)
    (hs : s ≤ s') : Q.ArithmeticScaleConditions X s' x := by
  obtain ⟨hQ, commuting_matrix_polynomial_relation, ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_18939, hc, hp₀, hτ⟩, hz⟩ := h
  refine ⟨polynomial_size_bounds_mono_2 hQ hs, system_condition_mono commuting_matrix_polynomial_relation hs, ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_18939, hc.trans (by exact_mod_cast hs), hp₀, hτ⟩,
    fun z hz' => ⟨invariant_siegel_family_mono_2 (hz z hz').1 hs, fun p hp => ?_⟩⟩
  obtain ⟨a, ha, ten_101⟩ := (hz z hz').2 p hp
  exact ⟨a, alg_111 ha hs, ten_101⟩

private theorem over_mono {n s s' : ℕ} {X : Mie_100 n} {E F : Type} [Field E] [Field F] [Algebra F E] {z : AbsoluteValueExtensionPoint X.K E}
    (h : X.Over z F s) (hs : s ≤ s') : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := h
  exact ⟨hn.trans hs, hτ, r, w, invariant_siegel_family_mono_2 hw hs, hgen, hadj⟩

theorem number_field_polynomial_bound_99 : number_field_polynomial_condition_165 := by
  intro hP h_loc_3028 hSM G G' hG h_mem_2065 h_le_5382 h_le_5751 g Q hQ hL hF F _ _ exists_weighted_homogeneous_monic_relation x S exists_ad_nilpotent_eigenvector_of_row_pairings hS hlo_168
  obtain ⟨hbase, -, hnz, -⟩ := hL.point F x exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨p₀, hp₀, hx₀⟩ := hnz _ hbase
  have hwt : 0 < Q.wt p₀ := hL.weights.2.2 p₀ hp₀
  have hN : Q.N ≤ g := by have := hQ.1; omega
  obtain ⟨s, n, T, hgs, hnN, h_arg_3630, h_loc_16384, halg⟩ :=
    h_mem_2065 g Q.N F (fun p => Q.pow x p / Q.pow x p₀) hN
  have hs1 : s ≤ G s := (prime_window_strictly_increases hG s).le
  have h_loc_17761 : ¬ Exceptional_1 (G (G^[3] s)) fun l => Q.pow x (T l) / Q.pow x p₀ := fun h =>
    h_loc_16384 (exceptional_mono_1 h (by
      rw [← Function.iterate_succ_apply' G 3 s]
      exact iterate_mono_of_prime_power_window_1 hG (by norm_num) s))
  obtain ⟨X, E, _, _, _, z, x', h_loc_22745, h_loc_13957, h_loc_24236, h_loc_8050, h_arg_11099, h_arg_14534, h_loc_17562⟩ :=
    h_le_5382 s (G^[3] s) n Q F x p₀ T (polynomial_size_bounds_mono_2 hQ hgs) hL exists_ad_nilpotent_eigenvector_of_row_pairings hwt hx₀ (hnN.trans (hN.trans hgs))
      (hs1.trans ((prime_window_strictly_increases hG _).le.trans (prime_window_strictly_increases hG _).le)) h_loc_17761 halg
  have := h_loc_22745
  have det_eq_weight_two_minor : G s ≤ G (G s) := (prime_window_strictly_increases hG (G s)).le
  have h_le_7968 : finrank ℚ E ≤ G (G s) := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    exact mul_le_of_prime_power_window hG (exists_weighted_homogeneous_monic_relation.trans (hgs.trans hs1)) h_loc_13957
  obtain ⟨a, b, ha, hb, hfin, hle⟩ := h_le_5751 (G (G s)) n Q X F E z x' S hL hF (arithmetic_scale_of_bound_le h_arg_11099 det_eq_weight_two_minor)
    (over_mono h_loc_24236 det_eq_weight_two_minor) h_le_7968 h_loc_8050 hS h_loc_17562 fun v wed_100 hW => h_loc_3028 Q F E x (z.val ∘ x') S hL h_arg_14534 hlo_168 v wed_100 hW
  obtain ⟨E₁, _, _, _, a₁, b₁, ha₁, hb₁, h_loc_14115, hle₁⟩ := hSM Q F E x (z.val ∘ x') _ hL h_arg_14534 ⟨a, b, ha, hb, hfin, hle⟩
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, a₁, b₁, ha₁, hb₁, h_loc_14115, hle₁.trans ?_⟩
  have hprime : 0 ≤ finite_place_set_weight S := (hP.1 F S S).1
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_le_7478 : (g : ℝ) ≤ (G (G s) : ℝ) := by exact_mod_cast hgs.trans (hs1.trans det_eq_weight_two_minor)
  have hε : (1 : ℝ) / ((G (G s) : ℕ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB : (G (G (G s)) : ℝ) ≤ (G' g : ℝ) := by
    have : G (G (G s)) ≤ G^[99] s := by
      show G^[3] s ≤ _
      exact iterate_mono_of_prime_power_window_1 hG (by norm_num) s
    exact_mod_cast this.trans h_arg_3630
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr

end w_arith.PolynomialLinearAlgebra_1.Cone
