module
public import P.ExistsPrimeMeasureThreshold_M92190
public import P.CardCarryPairsLe_M60505
public import P.FinsetSumMemCone_M52545
public import P.UniformizationCoord_M01095
public import P.ConeOfNonnegativeFamily_M90789
public import P.PairedIntegralEqWeightIntegral_M81353

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureIntegral

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1

section h_arg_3484

theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun o ho => h o ho)

theorem frame_matrix_apply_add (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B := by
  unfold thi_100
  have : {o | A o ∨ B o} = {o | A o} ∪ {o | B o} := by ext; simp
  rw [this]
  exact measureReal_union_le _ _

theorem frame_mass_union_le_sum {ι : Type} (s : Finset ι) (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i ∈ s, A i o) ≤ ∑ i ∈ s, thi_100 (A i) := by
  unfold thi_100
  have : {o | ∃ i ∈ s, A i o} = ⋃ i ∈ s, {o | A i o} := by ext; simp
  rw [this]
  exact measureReal_biUnion_finset_le _ _

end h_arg_3484

section invariant_pair_family

variable {Pl h_arg_11590 σ : Type} (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem cast_zmod_val_of_lt {n : ℕ} [NeZero n] (s : ℤ) (h0 : 0 ≤ s) (h1 : s < n) (q : ℕ) :
    ((((s : ZMod n)).val : ℕ) : ZMod q) = ((s : ℤ) : ZMod q) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < n := by exact_mod_cast h1
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hk, Int.cast_natCast]

theorem cast_pair_linear_combination {N : σ → ℕ} [∀ α, NeZero (N α)] (v : ℤ) (z : Box N) (π : Pl)
    (h : box_place_test e v z π = false) (q : ℕ) :
    ((((e.finite_polynomial_system_estimate v z (e.up π)).val : ℕ) : ZMod q)) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod q) := by
  rw [endpoint_order_condition.system_estimate_up]
  have hw : 0 ≤ ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) ∧
      ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) < (N (e.up π) : ℤ) := by
    simp only [box_place_test, decide_eq_false_iff_not, not_or, not_lt, not_le] at h
    exact h
  have hcast : z (e.up π) + (((v * ((z (e.lo π)).val : ℤ) : ℤ)) : ZMod (N (e.up π))) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod (N (e.up π))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, cast_zmod_val_of_lt _ hw.1 hw.2]

theorem up_injective_1 : Function.Injective e.up := by
  intro a b h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact this.1

theorem upper_ne_lower (π π' : Pl) : e.up π ≠ e.lo π' := by
  intro h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact absurd this.2 (by decide)

theorem pair_linear_map_condition [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (m : ℕ) [NeZero m]
    (s : ZMod m) : padic_coefficient_condition (fun E : σ → ZMod m => fun π => E (e.up π) + s * E (e.lo π)) := by
  classical
  let f : (σ → ZMod m) →+ (Pl → ZMod m) :=
    { toFun := fun E π => E (e.up π) + s * E (e.lo π)
      map_zero' := by funext π; simp
      map_add' := by intro E E'; funext π; simp only [Pi.add_apply]; ring }
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨fun α => if h : ∃ π, e.up π = α then t h.choose else 0, ?_⟩
    funext π
    have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
    have hch : hex.choose = π := up_injective_1 e hex.choose_spec
    have hlo : ¬ ∃ π', e.up π' = e.lo π := fun ⟨π', h⟩ => upper_ne_lower e π' π h
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dif_pos hex, dif_neg hlo, mul_zero, add_zero, hch]
  exact prime_condition_of_surjective f hsurj

end invariant_pair_family


section prime_power_residue_condition_1

variable {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)

open Classical in
theorem residue_family_error_estimate_1 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (B : characteristic_locus → Box Q) (hB : siegel_uniformization_1 B) (v : ℤ) {h_finite_1 : ℝ}
    (h_lt_806 : 0 < h_finite_1) (weight_difference_bound : multiplicity_scale_condition e Q (|v| * h_finite_1) 1) {m : ℕ} [NeZero m] (E : σ → characteristic_locus → ZMod m) {τ : ℝ}
    (hE : prime_power_residue_condition_1 τ E (fun α => exists_uniform_adjoint_residual_bound fun o => B o α)) :
    thi_100 (fun o => (fun π => ((((shift_box_coordinates e v B o π)).val : ℕ) : ZMod m)) ≠
             fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) ≤ Fintype.card Pl * (1 / h_finite_1 + 2 * τ) := by
  have hsub : ∀ o, (fun π => ((((shift_box_coordinates e v B o π)).val : ℕ) : ZMod m)) ≠
      (fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) →
      ∃ π ∈ Finset.univ, (box_place_test e v (B o) π = true ∨
        (E (e.up π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.lo π)) o)) := by
    intro o eva_108
    by_contra szp_100
    push_neg at szp_100
    apply eva_108
    funext π
    obtain ⟨hw, hu, hl⟩ := szp_100 π (Finset.mem_univ _)
    have hw' : box_place_test e v (B o) π = false := by simpa using hw
    show ((((e.finite_polynomial_system_estimate v (B o) (e.up π))).val : ℕ) : ZMod m) = _
    rw [cast_pair_linear_combination e v (B o) π hw' m, hu, hl]
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound]
    push_cast
    ring
  have hπ : ∀ π : Pl, thi_100 (fun o => box_place_test e v (B o) π = true ∨
      (E (e.up π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.lo π)) o)) ≤
        1 / h_finite_1 + 2 * τ := by
    intro π
    have h1 := box_place_test_measure_bound e v hB h_lt_806 weight_difference_bound π
    have h2 := hE.2 (e.up π)
    have h3 := hE.2 (e.lo π)
    have h4 := frame_matrix_apply_add (fun o => E (e.up π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.up π)) o)
      (fun o => E (e.lo π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.lo π)) o)
    have h5 := frame_matrix_apply_add (fun o => box_place_test e v (B o) π = true)
      (fun o => E (e.up π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => B o (e.lo π)) o)
    linarith
  calc _ ≤ _ := frame_matrix_mul_apply_mono_1 hsub
    _ ≤ _ := frame_mass_union_le_sum _ _
    _ ≤ ∑ h_arg_6281 : Pl, (1 / h_finite_1 + 2 * τ) := Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end prime_power_residue_condition_1

section Target

theorem uniform_pair_linear_combination (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    (E₁ E₂ : characteristic_locus → ZMod ((P : ℕ) ^ n)) (h₂ : siegel_uniformization_1 E₂) (s : ZMod (P : ℕ))
    (hL : siegel_uniformization_1 fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) :
    (w.core P).exi_102 (projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ))))) =
      witt_lift_matrix_condition (w.A.res P) fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := by
  have outside_exceptional_primes : projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ)))) =
      sum_filtration_increments (w.sys P h_le_1176) n (pri_103 n 1) (fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) ⊞₂
        sum_filtration_increments (w.sys P h_le_1176) n 0 E₂ := rfl
  rw [outside_exceptional_primes, sum_filtration_increments_zero_1 (w.sys P h_le_1176) h₂, box_zero_eq_top, rare_error_matrix_condition (w.sys P h_le_1176) w.exists_int_of_linear_tests le_rfl hL]
  have h_loc_10644 : (dist_le_of_rare_residue_error (P : ℕ) n ∘ fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) =
      fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := funext fun o => residue_comp_self _
  rw [h_loc_10644, (w.core P).map_valuation_matrix_of_loc hL.1]

theorem endpoint_residue_estimate_1 (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    {Pl h_arg_11590 σ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o α => E α o) (s : ZMod (P : ℕ)) {Γ : Type} (R : characteristic_locus → Γ)
    (hR : Loc R) :
    (w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => 1) 0 (E (e.up π))
        (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ))))) ⊞₂ witt_lift_matrix_condition (w.core P).W' R) =
      witt_lift_matrix_condition (w.A.res P) (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) ⊞₂
        witt_lift_matrix_condition (w.A.res P) R := by
  classical
  have hΛ : siegel_uniformization_1 (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    hE.comp (pair_linear_map_condition e _ _)
  have h_loc_10279 : ∀ π, siegel_uniformization_1 (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    fun π => uniformization_coord (E := fun π o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) hΛ π
  rw [(w.core P).map_pair_add, (w.core P).map_valuation_matrix_of_loc hR, com_125.Core.map_finset_sum_2]
  congr 1
  have h_loc_24996 : (fun π => (w.core P).exi_102 (projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => 1) 0 (E (e.up π))
      (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ)))))) =
      fun π => witt_lift_matrix_condition (w.A.res P) (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    funext fun π => uniform_pair_linear_combination w P h_le_1176 n _ _ (uniformization_coord hE (e.lo π)) s (h_loc_10279 π)
  rw [h_loc_24996]
  have h1 := com_125.first_iterate_eq_joint_value (w.A.res P) (joint_observable_of_uniformization hΛ) (fun π => (h_loc_10279 π).1)
  simpa [com_125.exists_iterate_close_to_constant] using h1

end Target


section h_arg_4400

variable {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem exists_box_extend {q : σ → ℕ} [∀ α, NeZero (q α)] (t : ∀ π, ZMod (q (e.up π))) : ∃ b : Box q, ∀ π, b (e.up π) = t π := by
  classical
  refine ⟨fun α => if h : ∃ π, e.up π = α then ((t h.choose).val : ZMod (q α)) else 0, fun π => ?_⟩
  have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
  have key : ∀ π' : Pl, π' = π → ((t π').val : ZMod (q (e.up π))) = t π := by
    rintro π' rfl
    exact ZMod.natCast_zmod_val _
  simp only
  rw [dif_pos hex]
  exact key _ (up_injective_1 e hex.choose_spec)

theorem padic_condition_reindex_product {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    padic_coefficient_condition (fun p : Box Q × Box N => ((fun π => p.1 (e.up π) : ∀ π, ZMod (Q (e.up π))),
      (fun π => p.2 (e.up π) : ∀ π, ZMod (N (e.up π))))) := by
  classical
  let f : Box Q × Box N →+ (∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))) :=
    { toFun := fun p => (fun π => p.1 (e.up π), fun π => p.2 (e.up π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    rintro ⟨t₁, t₂⟩
    obtain ⟨b₁, h₁⟩ := exists_box_extend e t₁
    obtain ⟨b₂, h₂⟩ := exists_box_extend e t₂
    refine ⟨(b₁, b₂), ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact Prod.ext (funext h₁) (funext h₂)
  exact prime_condition_of_surjective f hsurj

end h_arg_4400

section Num

theorem approximation_exponent_le_inv_pow {T : ℝ} (hT : 100 ≤ T) {c c₁ : ℕ} (hc : 8 * c₁ + 64 ≤ c) {τ₀ : ℝ} (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ 3 * T * (T ^ c)⁻¹) : τ₀ ≤ 1 / 2 ∧ exists_uniform_approximation_exponent τ₀ (T ^ 2) ≤ 2 * (T ^ (c₁ + 4))⁻¹ := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have ten_101 : T ^ (4 * c₁ + 18) ≤ T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have hsplit : T ^ (4 * c₁ + 18) = T * T * T ^ (4 * c₁ + 16) := by ring
  have hA : 0 < T ^ (4 * c₁ + 16) := by positivity
  have hb : 3 * T * (T ^ c)⁻¹ ≤ (T ^ (4 * c₁ + 16))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hA]
    have h3 : 3 * T * T ^ (4 * c₁ + 16) ≤ T * T * T ^ (4 * c₁ + 16) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA.le
    linarith
  have hA1 : (1 : ℝ) ≤ T ^ (4 * c₁ + 16) := one_le_pow₀ pol_110
  refine ⟨?_, ?_⟩
  · have : (T ^ (4 * c₁ + 16))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by nlinarith) (le_self_pow₀ pol_110 (by omega)))
    linarith
  · have he : (0 : ℝ) < (T ^ (c₁ + 2))⁻¹ := by positivity
    have he1 : (T ^ (c₁ + 2))⁻¹ ≤ 1 / T ^ 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
    have polynomial_relation_iff : (100 : ℝ) ≤ T ^ 2 := by nlinarith
    have heq : ((T ^ (c₁ + 2))⁻¹ / T ^ 2) ^ 4 = (T ^ (4 * c₁ + 16))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
      congr 2
      ring
    have h := approximation_exponent_le_2 polynomial_relation_iff he he1 h0 (by     rw [heq]; linarith)
    have heq2 : 2 * (T ^ (c₁ + 2))⁻¹ / T ^ 2 = 2 * (T ^ (c₁ + 4))⁻¹ := by
      rw [mul_div_assoc, div_eq_mul_inv, ← mul_inv, ← pow_add]
    rw [heq2] at h
    exact h

end Num


section Final

theorem dist_pair_right_le {K : Type} [Field K] (W : NormalizedMeasureAction K) (x x' y : W.M.F) {b : ℝ}
    (h : dist x x' ≤ b) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ b := by
  have h1 := dist_translate_scaled_sum x y x' y
  rw [dist_self, add_zero] at h1
  exact h1.trans h

theorem four_le_theta_of_log_bound {T Θ q n : ℝ} (hT : 100 ≤ T) {c : ℕ} (hc : 64 ≤ c) (hn : 1 ≤ n) (hq : n * T ^ c ≤ q)
    (hΘ : Real.log q ≤ Θ) : 4 ≤ Θ := by
  have adj_101 : 0 < T := by linarith
  have hme_102 : 0 < T ^ c := pow_pos adj_101 c
  have hq' : T ^ c ≤ q := le_trans (le_mul_of_one_le_left hme_102.le hn) hq
  have exh_100 : Real.log (T ^ c) ≤ Real.log q := Real.log_le_log hme_102 hq'
  rw [Real.log_pow] at exh_100
  have exc_100 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_loc_11107 := Real.log_two_gt_d9
  have h_loc_22084 : (64 : ℝ) ≤ c := by exact_mod_cast hc
  have h_loc_4601 : (0.69 : ℝ) ≤ Real.log T := by linarith
  have : (64 : ℝ) * 0.69 ≤ (c : ℝ) * Real.log T := mul_le_mul h_loc_22084 h_loc_4601 (by norm_num) (by linarith)
  linarith

theorem mul_four_le_mul_of_zero_or_le {s Θ x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (h : s = 0 ∨ 4 ≤ Θ) : s * (4 * x) ≤ s * Θ * x := by
  rcases h with h | h
  · simp [h]
  · have := mul_le_mul_of_nonneg_left h (mul_nonneg hs hx)
    nlinarith

theorem local_model_size_bound {T s x Θ f₁ f₂ : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (hs0 : 0 ≤ s) (hs : s ≤ T)
    (hA : s * (4 * x) ≤ s * Θ * x) (hf₁ : f₁ ≤ 2 * (T ^ (c₁ + 4))⁻¹) (hf₂ : f₂ ≤ 2 * (T ^ (c₁ + 4))⁻¹) :
    s * (4 * x + 4 / T ^ (c₁ + 2)) + (4 * f₁ + 2 * f₂) ≤ s * Θ * x + (T ^ c₁)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_loc_17881 : s * (4 / T ^ (c₁ + 2)) ≤ T * (4 / T ^ (c₁ + 2)) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have hu : 0 < (T ^ c₁)⁻¹ := by positivity
  have e2 : T * (4 / T ^ (c₁ + 2)) = 4 * ((T ^ c₁)⁻¹ * T⁻¹) := by
    rw [pow_add]; field_simp
  have finite_prime_condition_of_max_valuation_diff : (T ^ (c₁ + 4))⁻¹ = (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ := by rw [pow_add, mul_inv]
  have hTi : T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_le_357 : (T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans hT (le_self_pow₀ pol_110 (by norm_num)))
  have shifted_commutator_sandwich_eq_zero : (T ^ c₁)⁻¹ * T⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hTi hu.le
  have mul_106 : (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left h_le_357 hu.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : s * (4 * x + 4 / T ^ (c₁ + 2)) = s * (4 * x) + s * (4 / T ^ (c₁ + 2)) := mul_add _ _ _
  rw [finite_prime_condition_of_max_valuation_diff] at hf₁ hf₂
  linarith

end Final

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureIntegral
