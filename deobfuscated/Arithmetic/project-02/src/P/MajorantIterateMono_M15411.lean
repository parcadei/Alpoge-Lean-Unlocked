import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.EffectiveFormBoundMono_M70824
import P.NormalizedWeightEstimate_M94025
import P.MatrixMeasureMulLe_M62403

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition


section
variable {n : ℕ}

private theorem alg_of_size_mono_2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, ⟨hB.1.trans h, hB.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem polynomial_direction_mono {g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : g ≤ g')
    (hz : polynomial_direction_condition_1 g z) : polynomial_direction_condition_1 g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => alg_of_size_mono_2 h (hw l), hgen⟩

private theorem invariant_siegel_family_mono {X : Mie_100 n} {r g g' : ℕ} {e : Fin r → X.K} (h : g ≤ g') (he : X.Inv_100 g e) :
    X.Inv_100 g' e := ⟨he.1.trans h, fun i => alg_of_size_mono_2 h (he.2 i)⟩

private theorem map_aeval_int_7 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : f (aeval v P) = aeval (f ∘ v) P := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem exists_preimage_of_range_eq {A C : Type} [Field A] [Field C] [CharZero C] (f : A →+* C)
    {K : IntermediateField ℚ C} (h : Set.range f = (K : Set C)) {y : C} (hy : y ∈ K) : ∃ b, f b = y := by
  have : y ∈ Set.range f := by rw [h]; exact hy
  exact this

private theorem self_le_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h := hG.2 b
  have : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)
  omega

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (self_le_of_prime_power_window_1 hG b).trans (ih (G b))

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j b : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact le_iterate_of_growth hG d _

end


theorem number_field_polynomial_bound_67 : arithmetic_polynomial_condition_33 := by
  intro h_arg_6218 h_loc_8485 h_arg_4412 G G' h_le_8207 h_loc_7044 hSub h_loc_9701 h_loc_5159 s n Q X x h_loc_2020 h_loc_2306 h_arg_11099
  have hG := h_le_8207.1
  obtain ⟨hQs, h_arg_13967, h_loc_7240, h_loc_21359⟩ := id h_arg_11099
  obtain ⟨h_loc_11712, -, -, ⟨p₀, hp₀, hx₀⟩, hτ⟩ := id h_loc_7240
  have hxF : X.Inv_100 s x := (h_loc_21359 _ (h_loc_2020.point X.K x h_loc_11712).1).1
  have h_ne_zero_699 : 0 < Q.W := h_loc_2020.weights.1
  have hWs : Q.W ≤ s := by have := hQs.1; omega
  have h_mem_1729 : Q.N + 1 ≤ s := by have := hQs.1; omega
  have hns : n ≤ s := h_arg_13967.2.1
  obtain ⟨i, F, hi, hF0, h_arg_11226, h_arg_6922⟩ := h_arg_4412 Q n s (s * ((n + 5) * Q.E + 1)) X x h_loc_2020 h_loc_2306 h_loc_7240
  obtain ⟨first_period_eq, he0, h_le_2281, h_arg_10511, h_arg_13189, hsum⟩ := NatArithmetic.exists_positive_weight_bound hG (i := i) hQs hns hi h_ne_zero_699
  set M := (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + (n + 5) * Q.E + 1) * Q.W with hM
  set e := (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + i) * Q.W with he
  set s₁ := G^[10] s with hs₁
  have h_le_3485 : ∀ k ≤ 10, G^[k] s ≤ s₁ := fun k hk => maj_100 hG hk
  have h_loc_4964 : Q.pow x p₀ = 1 := by simp [System.pow, hp₀, hx₀]
  let K₀ : IntermediateField ℚ X.K := ⨅ a : {a : X.K // a ≠ 0}, gen (Q.eval_weighted_homogeneous_scale (a : X.K)⁻¹ x)
  have h_loc_24626 : ∀ y, (∀ a : X.K, a ≠ 0 → y ∈ gen (Q.eval_weighted_homogeneous_scale a⁻¹ x)) → y ∈ K₀ := fun y hy => by
    show y ∈ (K₀ : Set X.K)
    rw [IntermediateField.coe_iInf]
    exact Set.mem_iInter.2 fun a => hy a a.2
  have h_mem_2077 : ∀ y ∈ K₀, ∀ a : X.K, a ≠ 0 → y ∈ gen (Q.eval_weighted_homogeneous_scale a⁻¹ x) := fun y hy a ha => by
    have : y ∈ (K₀ : Set X.K) := hy
    rw [IntermediateField.coe_iInf] at this
    exact Set.mem_iInter.1 this ⟨a, ha⟩
  have h_loc_2726 : ∀ a : X.K, a ≠ 0 → ∀ p k, Q.pow x p * a ^ (k * Q.W) ∈ gen (Q.eval_weighted_homogeneous_scale a⁻¹ x) :=
    fun a ha p k => IntermediateFieldEvaluation.normalized_weight_estimate h_loc_8485 h_loc_2020 h_loc_11712 hp₀ hx₀ ha p k
  have h_mem_1296 : ∀ p, Q.pow x p ∈ K₀ := fun p => h_loc_24626 _ fun a ha => by
    simpa using h_loc_2726 a ha p 0
  have h_mem_1767 : ∀ l, X.τ l ∈ K₀ := fun l => by
    obtain ⟨p, hp⟩ := hτ l; rw [← hp]; exact h_mem_1296 p
  obtain ⟨B, ιB, h_mem_510, h_subset_119⟩ := (h_arg_6218 n X).2 K₀ h_mem_1767
  choose shifted_entries_eq_blocks h_mem_824 using fun p => exists_preimage_of_range_eq ιB h_subset_119 (h_mem_1296 p)
  obtain ⟨ComplexMatrixHypotheses, h_le_6850⟩ := exists_preimage_of_range_eq ιB h_subset_119 (h_loc_24626 F fun a ha => h_arg_11226 a ha)
  have h_loc_17789 : ∀ g b, Alg_102 g B.τ b ↔ Alg_102 g X.τ (ιB b) := fun g b =>
    (((h_arg_6218 n X).1 B ιB h_mem_510).2.2.1 g b).symm
  have h_loc_10399 : ∀ p, Alg_102 (G s) X.τ (Q.pow x p) := PolynomialInterpolation_1.algebraic_size_pow h_loc_7044 hWs hxF.2
  have haS : ∀ a, Alg_102 s X.τ a → ∀ p, Alg_102 s₁ X.τ (Q.pow x p * a ^ e) := fun a ha p =>
    alg_of_size_mono_2 h_arg_13189 (PolynomialInterpolation_1.alg_size_pow_bound h_loc_7044 hWs hxF.2 ha p e)
  let induced_index_set : Set (AnalyticLocalSection B) := {C | polynomial_direction_condition_1 s₁ C.Y.τ ∧ C.Y.Inv_100 s₁ C.t ∧ Alg_102 s₁ C.Y.τ C.a ∧ C.a ≠ 0 ∧
    ∀ i, C.Y.valuation_subring_derivation_condition C.t M (C.a * C.ι (shifted_entries_eq_blocks i * ComplexMatrixHypotheses))}
  let h_loc_9246 : Set (AnalyticLocalSection B) := {C | C ∈ induced_index_set ∧ ∀ i, C.Y.bounded_frame_representation C.t M (C.a * C.ι (shifted_entries_eq_blocks i * ComplexMatrixHypotheses))}
  have h_loc_9758 : ∀ p a (r : ℕ) (t : Fin r → X.K), Q.pow x p ≠ 0 → a ≠ 0 → Alg_102 s X.τ a →
      X.Inv_100 (G s) t → (∀ O, rationals_and_tuple_mem_valuation_subring O t → Q.rooted_direction_relation x O a) →
      (⟨X, ιB, h_mem_510, r, t, Q.pow x p * a ^ e⟩ : AnalyticLocalSection B) ∈ induced_index_set := by
    intro p a r t hp ha is_unit_of_invertible_change ht h_subset_130
    refine ⟨polynomial_direction_mono (h_le_3485 0 (by norm_num)) h_arg_13967, invariant_siegel_family_mono (h_le_3485 1 (by norm_num)) ht, haS a is_unit_of_invertible_change p,
      mul_ne_zero hp (pow_ne_zero _ ha), fun i' O hO hc => ?_⟩
    obtain ⟨u, hu⟩ := (h_arg_6922 p i').1 O a ha hO (h_subset_130 O hc)
    refine ⟨u, ?_⟩
    have : Q.pow x p * a ^ e * ιB (shifted_entries_eq_blocks i' * ComplexMatrixHypotheses) =
        Q.pow x p * Q.pow x i' * a ^ ((s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + i) * Q.W) * F := by
      rw [map_mul, h_mem_824, h_le_6850]; ring
    show X.Le O M _ u
    rw [this]; exact hu

  have h_loc_12315 : ∀ p a (z : Fin Q.r × (Fin Q.N → X.K)) l, Q.pow x p ≠ 0 → a ≠ 0 → Alg_102 s X.τ a →
      z ∈ Q.filtered_piece_le_homogeneous_image x → aeval (Q.eval_weighted_homogeneous_scale a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : Mie_100 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (κ : B.K →+* Y.K) (hκ : κ ∘ B.τ = Y.τ) (coordinate_local_weight : Y.K),
        Q.system_coordinate_compatibility ι x a z l x' z' ∧ gen (Fin.append x' z') = ⊤ ∧ (∀ b, ι (κ b) = ιB b) ∧
        ι coordinate_local_weight = Q.pow x p * a ^ e ∧
        (⟨Y, κ, hκ, Q.N + 1, Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z', coordinate_local_weight⟩ : AnalyticLocalSection B) ∈ h_loc_9246 := by
    intro p a z l hp ha is_unit_of_invertible_change hz hδ
    have hsub : ∀ y ∈ gen (Q.eval_weighted_homogeneous_scale a⁻¹ x), y ∈ gen (Fin.append (Q.eval_weighted_homogeneous_scale a⁻¹ x) (Q.eval_weighted_homogeneous_scale a⁻¹ z.2)) := by
      intro y hy
      refine IntermediateField.adjoin.mono _ _ _ ?_ hy
      rintro _ ⟨q, rfl⟩
      exact ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩
    have hτ₁ : ∀ l, X.τ l ∈ gen (Fin.append (Q.eval_weighted_homogeneous_scale a⁻¹ x) (Q.eval_weighted_homogeneous_scale a⁻¹ z.2)) := fun l =>
      hsub _ (h_mem_2077 _ (h_mem_1767 l) a ha)
    obtain ⟨Y, ι, h_loc_15583, h_loc_23723⟩ := (h_arg_6218 n X).2 _ hτ₁
    have h_exists_75 : ∀ q, ∃ b, ι b = Q.eval_weighted_homogeneous_scale a⁻¹ x q := fun q => exists_preimage_of_range_eq ι h_loc_23723
      (IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩)
    have h_exists_59 : ∀ q, ∃ b, ι b = Q.eval_weighted_homogeneous_scale a⁻¹ z.2 q := fun q => exists_preimage_of_range_eq ι h_loc_23723
      (IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ q, Fin.append_right _ _ q⟩)
    choose x' hx' using h_exists_75
    choose z' hz' using h_exists_59
    obtain ⟨coordinate_local_weight, h_le_8482⟩ := exists_preimage_of_range_eq ι h_loc_23723 (hsub _ (h_loc_2726 a ha p (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + i)))
    obtain ⟨κ, h_le_2181⟩ := IntermediateFieldEvaluation.exists_ring_hom_lift_3 ιB ι (by
      rintro _ ⟨b, rfl⟩
      have : ιB b ∈ K₀ := by
        have : ιB b ∈ Set.range ιB := ⟨b, rfl⟩
        rw [h_subset_119] at this; exact this
      rw [h_loc_23723]; exact hsub _ (h_mem_2077 _ this a ha))
    have hκ : κ ∘ B.τ = Y.τ := funext fun l => ι.injective (by
      rw [Function.comp_apply, h_le_2181]
      exact (congrFun h_mem_510 l).trans (congrFun h_loc_15583 l).symm)
    have h_loc_3624 : ι ∘ x' = Q.eval_weighted_homogeneous_scale a⁻¹ x := funext hx'
    have h_loc_6059 : ι ∘ z' = Q.eval_weighted_homogeneous_scale a⁻¹ z.2 := funext hz'
    have prime_measure_eq_3 : ι (aeval z' (Q.δ z.1 l)) = aeval (Q.eval_weighted_homogeneous_scale a⁻¹ z.2) (Q.δ z.1 l) := by
      rw [map_aeval_int_7, h_loc_6059]
    have hlo_168 : Q.system_coordinate_compatibility ι x a z l x' z' := ⟨h_loc_15583, ha, hz, h_loc_3624, h_loc_6059, fun h => hδ (by rw [← prime_measure_eq_3, h, map_zero])⟩
    have hTY : ∀ g b, Alg_102 g Y.τ b ↔ Alg_102 g X.τ (ι b) := fun g b =>
      (((h_arg_6218 n X).1 Y ι h_loc_15583).2.2.1 g b).symm
    obtain ⟨h_mem_158, h_le_3439⟩ := PolynomialInterpolation_1.polynomial_size_specialization hG h_loc_7044 h_loc_2020 hQs (h_loc_21359 z hz).1.2 is_unit_of_invertible_change
    have hreg : ∀ i', Y.bounded_frame_representation (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') M (coordinate_local_weight * κ (shifted_entries_eq_blocks i' * ComplexMatrixHypotheses)) := by
      intro i'
      refine (h_arg_6922 p i').2 Y ι a z l x' z' _ hlo_168 ?_
      rw [map_mul, h_le_8482, h_le_2181, map_mul, h_mem_824, h_le_6850, he]
      ring
    refine ⟨Y, ι, x', z', κ, hκ, coordinate_local_weight, hlo_168, IntermediateFieldEvaluation.gen_append_preimage ι _ _ x' z' h_loc_23723 h_loc_3624 h_loc_6059, h_le_2181, h_le_8482, ⟨?_, ?_, ?_, ?_, ?_⟩, hreg⟩
    · exact polynomial_direction_mono (h_le_3485 1 (by norm_num)) (hSub s n Y X ι h_loc_15583 h_arg_13967)
    · refine ⟨h_mem_1729.trans (h_le_3485 0 (by norm_num)), fun q => ?_⟩
      dsimp only
      refine Fin.cases ?_ (fun q => ?_) q
      · rw [Fin.cons_zero, hTY, map_inv₀, prime_measure_eq_3]
        exact alg_of_size_mono_2 (h_le_3485 4 (by norm_num)) (h_le_3439 _ _)
      · rw [Fin.cons_succ, hTY, hz' q]
        exact alg_of_size_mono_2 (h_le_3485 4 (by norm_num)) (h_mem_158 q)
    · rw [hTY, h_le_8482]; exact haS a is_unit_of_invertible_change p
    · intro h
      exact mul_ne_zero hp (pow_ne_zero e ha) (by rw [← h_le_8482]; exact (congrArg ι (show coordinate_local_weight = 0 from h)).trans (map_zero ι))
    · intro i' O hO hc
      obtain ⟨u, -, hu⟩ := hreg i' O hO hc
      exact ⟨u, hu⟩

  have bounded_field_representation_one : Alg_102 s X.τ 1 := hx₀ ▸ hxF.2 p₀
  obtain ⟨l₀, hl₀⟩ := h_loc_11712.2
  have h_loc_1292 : Q.eval_weighted_homogeneous_scale (1 : X.K)⁻¹ x = x := funext fun q => by simp [System.eval_weighted_homogeneous_scale]
  have eva_108 : h_loc_9246.Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := h_loc_12315 p₀ 1 (Q.base, x) l₀ (by rw [h_loc_4964]; exact one_ne_zero)
      one_ne_zero bounded_field_representation_one (h_loc_2020.point X.K x h_loc_11712).1 (by rw [h_loc_1292]; exact hl₀)
    exact ⟨_, hC⟩
  let P : LieWordEvaluationData n :=
    { B := B, N := Q.N, y := shifted_entries_eq_blocks, m := M, log := induced_index_set, reg := h_loc_9246
      one := ⟨p₀, ιB.injective (by rw [h_mem_824, h_loc_4964, map_one])⟩
      basis := fun l => by
        obtain ⟨p, hp⟩ := hτ l
        exact ⟨p, ιB.injective (by rw [h_mem_824, hp]; exact (congrFun h_mem_510 l).symm)⟩
      sub := fun C hC => hC.1
      nonempty := eva_108
      ne := fun C hC => hC.2.2.2.1
      cover := fun O hO => by
        obtain ⟨O', h_loc_12522⟩ := ((h_arg_6218 n X).1 B ιB h_mem_510).2.2.2 O
        obtain ⟨a, r, c, ha0, is_unit_of_invertible_change, -, h_arg_6164, wed_100, h_subset_130, -⟩ :=
          h_loc_9701 s n Q X x O'.ValueGroup (fun y => O'.valuation y) h_loc_2020 h_arg_11099
        refine ⟨_, h_loc_9758 p₀ a r _ (by rw [h_loc_4964]; exact one_ne_zero) ha0 is_unit_of_invertible_change h_arg_6164 h_subset_130, O', ⟨fun q => ?_, fun k => ?_⟩, h_loc_12522⟩
        · have : ((q : B.K)) ∈ O.comap (RingHom.id _) := hO q
          rw [← h_loc_12522] at this
          simpa using this
        · show a / c k ∈ O'
          rw [← O'.valuation_le_one_iff, map_div₀]
          have hc : O'.valuation (c k) ≠ 0 := (Valuation.ne_zero_iff _).2 (wed_100 k).1
          exact (div_le_one₀ (zero_lt_iff.2 hc)).2 (wed_100 k).2 }
  have h_loc_32 : P.Pol_100 s₁ := ⟨polynomial_direction_mono (h_le_3485 1 (by norm_num)) (hSub s n B X ιB h_mem_510 h_arg_13967),
    ⟨(Nat.le_succ _).trans (h_mem_1729.trans (h_le_3485 0 (by norm_num))),
      fun p => (h_loc_17789 _ _).2 (by rw [h_mem_824]; exact alg_of_size_mono_2 (h_le_3485 1 (by norm_num)) (h_loc_10399 p))⟩,
    h_arg_10511, fun C hC => ⟨hC.1, hC.2.1, hC.2.2.1⟩⟩
  have h_ne_zero_361 : ComplexMatrixHypotheses ≠ 0 := fun h => hF0 (by rw [← h_le_6850, h, map_zero])
  have h_loc_17499 : ∀ k, P.pair_decomposition_compatible_1 1 (P.y k * ComplexMatrixHypotheses) := fun k =>
    ⟨fun C hC => by simpa only [mul_one, pow_one] using hC.2.2.2.2 k,
      fun C hC => by simpa only [mul_one, pow_one] using hC.2 k⟩
  obtain ⟨L, F', h_lt_325, h_le_5738, h_ne_zero_224, h_arg_9453, h_arg_13026⟩ := h_loc_5159 s₁ n P ComplexMatrixHypotheses h_loc_32 h_ne_zero_361 h_loc_17499
  have polynomial_matrix_data_4 : L ≤ G^[11] s := by
    have : G^[11] s = G s₁ := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact h_le_5738
  refine ⟨M * L, e * L, L, ιB F', Nat.mul_pos first_period_eq h_lt_325, Nat.mul_pos he0 h_lt_325, h_lt_325, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsum L polynomial_matrix_data_4).trans ((maj_100 hG (by norm_num : 14 ≤ 99)).trans (h_le_8207.2 s))
  · calc s * (M * L) = s * M * L := by ring
      _ ≤ (s + 1) * e * L := Nat.mul_le_mul_right _ h_le_2281
      _ = (s + 1) * (e * L) := by ring
  · exact fun h => h_ne_zero_224 (ιB.injective (by rw [h, map_zero]))
  · refine alg_of_size_mono_2 ?_ ((h_loc_17789 _ _).1 h_arg_9453)
    have : G s₁ = G^[11] s := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact (maj_100 hG (by norm_num : 11 ≤ 99)).trans (h_le_8207.2 s)
  · intro p a ha hp is_unit_of_invertible_change
    refine ⟨fun r t ht h_subset_130 => ?_, fun z hz l hδ => ?_⟩
    · have hC := h_loc_9758 p a r t hp ha is_unit_of_invertible_change (invariant_siegel_family_mono (self_le_of_prime_power_window_1 hG s) ht) h_subset_130
      have h := h_arg_13026.1 _ hC
      have : (Q.pow x p * a ^ e) ^ L * ιB F' = Q.pow x p ^ L * a ^ (e * L) * ιB F' := by ring
      rw [← this]; exact h
    · obtain ⟨Y, ι, x', z', κ, hκ, coordinate_local_weight, hlo_168, hgen, h_le_2181, h_le_8482, hC⟩ := h_loc_12315 p a z l hp ha is_unit_of_invertible_change hz hδ
      refine ⟨Y, ι, x', z', coordinate_local_weight ^ L * κ F', hlo_168, hgen, ?_, h_arg_13026.2 _ hC⟩
      rw [map_mul, map_pow, h_le_8482, h_le_2181]; ring

end w_arith.PolynomialLinearAlgebra_1.Cone
