import Mathlib
import P.WittCoordinateLift_M28223
import P.IntegralMatrixWitness_M45796
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ExistsIntegralAdjointSeparator_M11158
import P.ExistsQuarticDuplicationMatrix_M72940
import P.IntegralMulShiftBound_M05344
import P.CardDivisorsPrimePow_M15608

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.DedekindWeierstrass

open NumberField IsDedekindDomain

noncomputable section

section MarkedSubalgebraFamily

variable {F : Type} [Field F] [NumberField F]

theorem sum_log_norm_over_prime_divisors (m : ℕ) (hm : 0 < m) (s : Finset (HeightOneSpectrum (𝓞 F)))
    (hs : ∀ v ∈ s, (m : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ v' _ eva_108
      rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne v.isMaximal v'.isMaximal
        (fun h => eva_108 (HeightOneSpectrum.ext h))
    · intro v wed_100
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
      exact hs v wed_100
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h2
  have h3 := Nat.le_of_dvd (pow_pos hm _) h2
  have hpos : ∀ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    intro v _
    exact_mod_cast (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
  rw [← Real.log_prod hpos, ← Real.log_pow]
  apply Real.log_le_log
  · exact Finset.prod_pos (fun v wed_100 => lt_of_le_of_ne (Nat.cast_nonneg _) (hpos v wed_100).symm)
  · exact_mod_cast h3

theorem local_log_norm_eq_valuation_log_norm (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ((FinitePlace.mk v) x)⁻¹ =
      ((-(WithZero.log (v.valuation F x)) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have wed_100 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ wed_100]
  have : (WithZero.unzero wed_100).toAdd = WithZero.log (v.valuation F x) := by
    revert wed_100
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this]
  push_cast
  rw [Real.log_inv, Real.log_zpow]
  ring

end MarkedSubalgebraFamily

section Cyclic

theorem subgroup_eq_multiples_of_index {G : Type*} [AddCommGroup G] (g : G) (N : ℕ) (hg : addOrderOf g = N)
    (hN : 0 < N) (H : AddSubgroup G) (hH : H ≤ AddSubgroup.zmultiples g) :
    H = AddSubgroup.zmultiples ((N / Nat.card H) • g) := by
  have hcg : Nat.card (AddSubgroup.zmultiples g) = N := by rw [Nat.card_zmultiples, hg]
  have : Finite (AddSubgroup.zmultiples g) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := Finite.of_injective _ (AddSubgroup.inclusion_injective hH)
  have hdvd : Nat.card H ∣ N := hcg ▸ AddSubgroup.card_dvd_of_le hH
  obtain ⟨k, hk⟩ := hdvd
  have hα : 0 < Nat.card H := Nat.card_pos
  have h_lt_380 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have h_loc_15795 : N / Nat.card H = k := by rw [hk, Nat.mul_div_cancel_left _ hα]
  rw [h_loc_15795]
  have hcard : Nat.card (AddSubgroup.zmultiples (k • g)) = Nat.card H := by
    rw [Nat.card_zmultiples, addOrderOf_nsmul' g h_lt_380.ne', hg, hk,
      Nat.gcd_eq_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ h_lt_380]
  have : Finite (AddSubgroup.zmultiples (k • g)) := Nat.finite_of_card_ne_zero (by omega)
  refine AddSubgroup.eq_of_le_of_card_ge (H := H) ?_ hcard.le
  intro x hx
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hH hx)
  have h0 : (Nat.card H) • (j • g) = 0 := by
    have := card_nsmul_eq_zero' (G := H) (x := ⟨j • g, hx⟩)
    exact congrArg Subtype.val this
  have h1 : ((Nat.card H : ℤ) * j) • g = 0 := by
    rw [mul_zsmul, natCast_zsmul]; exact h0
  have h2 : ((Nat.card H : ℤ) * (k : ℤ)) ∣ (Nat.card H : ℤ) * j := by
    have := (addOrderOf_dvd_iff_zsmul_eq_zero).mpr h1
    rw [hg, hk] at this
    exact_mod_cast this
  have h3 : (k : ℤ) ∣ j := (mul_dvd_mul_iff_left (by exact_mod_cast hα.ne')).mp h2
  obtain ⟨t, rfl⟩ := h3
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨t, by rw [mul_comm, mul_zsmul, natCast_zsmul]⟩

end Cyclic

end

end residue_matrix_condition_6.F.DedekindWeierstrass

namespace residue_matrix_condition_6.F.DedekindWeierstrass
open residue_matrix_condition_6

open NumberField IsDedekindDomain

noncomputable section

theorem log_abs_norm_nonneg {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem valuation_trichotomy_at_two {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (t : F)
    (h : v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1) :
    v.valuation F t < 1 ∨ v.valuation F (1 - t) < 1 ∨ v.valuation F t⁻¹ < 1 := by
  rcases lt_trichotomy (v.valuation F t) 1 with h1 | h1 | h1
  · exact Or.inl h1
  · right; left
    have h2 : v.valuation F (1 - t) ≠ 1 := by
      rcases h with h | h
      · exact absurd h1 h
      · exact h
    have h3 : v.valuation F (1 - t) ≤ 1 := by
      have := (v.valuation F).map_sub 1 t
      rw [map_one, h1, max_self] at this
      exact this
    exact lt_of_le_of_ne h3 h2
  · right; right
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1

theorem sum_log_norm_of_small_places (F : Type) [Field F] [NumberField F] (t : F) (m : ℕ) (hm : 0 < m)
    (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F t < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B)
    (hB1 : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F (1 - t) < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B)
    (hC : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F t⁻¹ < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B) :
    number_field_height_1 F t ≤ Real.log m + 3 * B / (Module.finrank ℚ F : ℝ) := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_4430 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  unfold number_field_height_1 weierstrass_height
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v =>
    if v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1
    with hf
  by_cases hfin : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hfin.toFinset) (by simp)]
    set s := hfin.toFinset with hs
    have h_loc_9509 : ∀ v ∈ s, v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1 := by
      intro v wed_100
      rw [hs, Set.Finite.mem_toFinset, Function.mem_mulSupport] at wed_100
      by_contra hcon
      exact wed_100 (by rw [hf]; simp only [hcon, if_false])
    have height_bound_prod : ∏ v ∈ s, f v = ∏ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.prod_congr rfl (fun v wed_100 => by rw [hf]; simp only [h_loc_9509 v wed_100, if_true])
    have eva_108 : ∀ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
      intro v _
      exact_mod_cast
        (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
    rw [height_bound_prod, Real.log_prod eva_108]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v => (m : 𝓞 F) ∈ v.asIdeal)]
    set s2 := s.filter (fun v => ¬ (m : 𝓞 F) ∈ v.asIdeal) with det_eq_weight_two_minor
    have h1 := sum_log_norm_over_prime_divisors m hm (s.filter (fun v => (m : 𝓞 F) ∈ v.asIdeal))
      (fun v wed_100 => (Finset.mem_filter.mp wed_100).2)
    have hsA := hA (s2.filter (fun v => v.valuation F t < 1))
      (fun v wed_100 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp wed_100).1).2, (Finset.mem_filter.mp wed_100).2⟩)
    have hsB := hB1 (s2.filter (fun v => v.valuation F (1 - t) < 1))
      (fun v wed_100 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp wed_100).1).2, (Finset.mem_filter.mp wed_100).2⟩)
    have hsC := hC (s2.filter (fun v => v.valuation F t⁻¹ < 1))
      (fun v wed_100 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp wed_100).1).2, (Finset.mem_filter.mp wed_100).2⟩)
    rw [Finset.sum_filter] at hsA hsB hsC
    have h2 : ∑ v ∈ s2, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ s2, ((if v.valuation F t < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
          (if v.valuation F (1 - t) < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
          (if v.valuation F t⁻¹ < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro v wed_100
      have hb := valuation_trichotomy_at_two v t (h_loc_9509 v (Finset.mem_filter.mp wed_100).1)
      have h0 := log_abs_norm_nonneg v
      rcases hb with h | h | h
      · simp only [h, if_true]
        split_ifs <;> linarith
      · simp only [h, if_true]
        split_ifs <;> linarith
      · simp only [h, if_true]
        split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    rw [div_le_iff₀ hd]
    have : (Real.log m + 3 * B / (Module.finrank ℚ F : ℝ)) * (Module.finrank ℚ F : ℝ) =
        (Module.finrank ℚ F : ℝ) * Real.log m + 3 * B := by
      field_simp
    rw [this]
    linarith
  · rw [finprod_of_infinite_mulSupport hfin, Real.log_one, zero_div]
    have : 0 ≤ 3 * B / (Module.finrank ℚ F : ℝ) := by positivity
    linarith

end

end residue_matrix_condition_6.F.DedekindWeierstrass

namespace residue_matrix_condition_6.F.DedekindWeierstrass

open residue_matrix_condition_6 residue_matrix_condition_6.F NumberField IsDedekindDomain

noncomputable section

section Frames

variable {K : Type} [Field K] {W : WeierstrassCurve K}

theorem frame_difference_ne_zero_1 [CharZero K] (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_lambda_complement [CharZero K] (fr : Frame W) : fr.source_frame.lam = 1 - fr.lam := by
  have h1 := frame_difference_ne_zero_1 fr
  have h_loc_21736 : fr.e 0 - fr.e 1 ≠ 0 := fun h => h1 (by linear_combination -h)
  have he : fr.source_frame.e = ![fr.e 1, fr.e 0, fr.e 2] := by
    funext i
    fin_cases i <;> simp [Frame.source_frame, Frame.reorder, Equiv.swap_apply_def]
  unfold Frame.lam
  rw [he]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem frame_lambda_inverse [CharZero K] (fr : Frame W) : fr.target_frame.lam = fr.lam⁻¹ := by
  have he : fr.target_frame.e = ![fr.e 0, fr.e 2, fr.e 1] := by
    funext i
    fin_cases i <;> simp [Frame.target_frame, Frame.reorder, Equiv.swap_apply_def]
  unfold Frame.lam
  rw [he]
  simp

variable [NumberField K]

theorem frame_map_complement (fr : Frame W) : fr.source_frame.frame_polynomial_map = 1 - fr.frame_polynomial_map :=
  Subtype.ext (by simp [Frame.frame_polynomial_map, frame_lambda_complement])

theorem frame_map_inverse (fr : Frame W) : fr.target_frame.frame_polynomial_map = fr.frame_polynomial_map⁻¹ :=
  Subtype.ext (by simp [Frame.frame_polynomial_map, frame_lambda_inverse])

theorem frame_affine_height_eq (fr : Frame W) : affineHeight_1 fr.frame_polynomial_map = affineHeight_1 fr.lam :=
  (residue_matrix_condition_6.G.affine_height_map (preserves_product_and_polynomial W) (AlgebraicClosure K) (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K))
    fr.frame_polynomial_map).symm

end Frames

theorem affine_height_one_sub_le {F : Type} [Field F] [NumberField F] (x : F) :
    affineHeight_1 (1 - x) ≤ affineHeight_1 x + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) x
  rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank, residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height,
    residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height] at h
  nlinarith

theorem affine_height_inv {F : Type} [Field F] [NumberField F] (x : F) : affineHeight_1 x⁻¹ = affineHeight_1 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_inv x
  rw [residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height, residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height] at h
  exact mul_left_cancel₀ hd.ne' h

theorem exists_finite_bad_places
    (h_loc_17506 : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
      (T : WittCoordinateLift W), SmoothHomogeneousPresentation W N T → ∀ (fr : Frame W) (s : Finset (HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W)))),
        (∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (preserves_product_and_polynomial W)) ∉ v.asIdeal ∧ v.valuation (preserves_product_and_polynomial W) fr.frame_polynomial_map < 1) →
          ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
            8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) *
              (2 * affineHeight_1 fr.lam + 20 * Real.log (2 * N))) :
    dedekind_weierstrass_condition_1 := by
  intro K _ _ W _ N T hS fr
  have hN : 0 < N := hS.1
  have hd : (0 : ℝ) < Module.finrank ℚ (preserves_product_and_polynomial W) := by exact_mod_cast Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have log_size_le : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h_le_2406 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ affineHeight_1 fr.lam := by
    rw [← frame_affine_height_eq, affineHeight_1]
    unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
    split_ifs with h
    · apply Real.log_nonneg
      exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
    · simp
  have h_loc_5194 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set B : ℝ := 8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) *
    (2 * fr.H + 20 * Real.log (2 * N)) with h_arg_4920
  have h_le_2196 : ∀ x : ℝ, x ≤ 2 * fr.H →
      8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * (x + 20 * Real.log (2 * N)) ≤ B := by
    intro x hx
    rw [h_arg_4920]
    apply mul_le_mul_of_nonneg_left (by linarith)
    positivity
  have hB0 : 0 ≤ B := by
    rw [h_arg_4920]; unfold Frame.H; positivity
  have key := sum_log_norm_of_small_places (preserves_product_and_polynomial W) fr.frame_polynomial_map (2 * N) (by omega) B hB0 ?_ ?_ ?_
  · have : Real.log ((2 * N : ℕ) : ℝ) = Real.log (2 * N) := by push_cast; rfl
    rw [this] at key
    refine le_trans key (le_of_eq ?_)
    rw [h_arg_4920]
    field_simp
    ring
  · intro s hs
    refine le_trans (h_loc_17506 K W N T hS fr s hs) (h_le_2196 _ ?_)
    unfold Frame.H; linarith
  · intro s hs
    have hs' : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (preserves_product_and_polynomial W)) ∉ v.asIdeal ∧
        v.valuation (preserves_product_and_polynomial W) fr.source_frame.frame_polynomial_map < 1 := by
      intro v wed_100; rw [frame_map_complement]; exact hs v wed_100
    refine le_trans (h_loc_17506 K W N T hS fr.source_frame s hs') (h_le_2196 _ ?_)
    have h1 : affineHeight_1 fr.source_frame.lam ≤ affineHeight_1 fr.lam + Real.log 2 := by
      rw [← frame_affine_height_eq, ← frame_affine_height_eq, frame_map_complement]; exact affine_height_one_sub_le _
    unfold Frame.H; linarith
  · intro s hs
    have hs' : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (preserves_product_and_polynomial W)) ∉ v.asIdeal ∧
        v.valuation (preserves_product_and_polynomial W) fr.target_frame.frame_polynomial_map < 1 := by
      intro v wed_100; rw [frame_map_inverse]; exact hs v wed_100
    refine le_trans (h_loc_17506 K W N T hS fr.target_frame s hs') (h_le_2196 _ ?_)
    have h1 : affineHeight_1 fr.target_frame.lam = affineHeight_1 fr.lam := by
      rw [← frame_affine_height_eq, ← frame_affine_height_eq, frame_map_inverse]; exact affine_height_inv _
    unfold Frame.H; linarith

end

end residue_matrix_condition_6.F.DedekindWeierstrass

namespace residue_matrix_condition_6.F.DedekindWeierstrass

open residue_matrix_condition_6 residue_matrix_condition_6.F NumberField IsDedekindDomain

noncomputable section

section h_arg_2978

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_absolute_value_eq (v : HeightOneSpectrum (𝓞 F)) (x : F) : Core.finite_place_absolute_value v x = (FinitePlace.mk v) x := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]

theorem finite_abs_lt_one_of_valuation_lt_one (v : HeightOneSpectrum (𝓞 F)) {x : F} (h : v.valuation F x < 1) :
    Core.finite_place_absolute_value v x < 1 := by
  have h1 := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) h
  rw [map_one] at h1
  show (NumberField.HeightOneSpectrum.adicAbv F v) x < 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem finite_abs_nat_eq_one (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (h : (m : 𝓞 F) ∉ v.asIdeal) :
    Core.finite_place_absolute_value v (m : F) = 1 := by
  have h1 : v.valuation F (m : F) = 1 := by
    have : (m : F) = algebraMap (𝓞 F) F (m : 𝓞 F) := by simp
    rw [this, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  show (NumberField.HeightOneSpectrum.adicAbv F v) (m : F) = 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def, h1, map_one]
  rfl

theorem sum_log_norm_le_1 (s : Finset (HeightOneSpectrum (𝓞 F))) (γ : F) (hγ : γ ≠ 0) (c : ℝ)
    (hc : 0 < c) (h : ∀ v ∈ s, Core.finite_place_absolute_value v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c)) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (1 / c) * ((Module.finrank ℚ F : ℝ) * affineHeight_1 γ) := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v ∈ s, c * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      Real.log ((FinitePlace.mk v) γ)⁻¹ := by
    intro v wed_100
    have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.pos_of_ne_zero this
    have hpos : 0 < (FinitePlace.mk v) γ := FinitePlace.pos_iff.mpr hγ
    have h1 := h v wed_100
    rw [finite_place_absolute_value_eq] at h1
    rw [Real.log_inv]
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_rpow hN] at h2
    linarith
  have hsum : c * ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ v ∈ s, Real.log ((FinitePlace.mk v) γ)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_loc_6245 : Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
    fun a b hab => FinitePlace.mk_eq_iff.mp hab
  have hG := residue_matrix_condition_6.G.modular_finite_set_bound F (s.map ⟨FinitePlace.mk, h_loc_6245⟩) γ
  rw [Finset.sum_map] at hG
  simp only [Function.Embedding.coeFn_mk] at hG
  rw [residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height] at hG
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

theorem filtered_log_norm_cover_bound (s : Finset (HeightOneSpectrum (𝓞 F))) (D : Finset ℕ)
    (P : HeightOneSpectrum (𝓞 F) → ℕ → Prop) [∀ v a, Decidable (P v a)]
    (hP : ∀ v ∈ s, ∃ a ∈ D, P v a) (X : ℝ)
    (hX : ∀ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ X) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ D.card * X := by
  have h1 : ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v wed_100
    obtain ⟨a, ha, hPa⟩ := hP v wed_100
    have hnn : ∀ b ∈ D, 0 ≤ (if P v b then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
      intro b _; split_ifs
      · exact log_abs_norm_nonneg v
      · exact le_refl 0
    have := Finset.single_le_sum hnn ha
    simp only [hPa, if_true] at this
    exact this
  have h2 : ∑ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ _a ∈ D, X := Finset.sum_le_sum hX
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end h_arg_2978

theorem divisor_count_cubic_root_bound (N : ℕ) (hN : 0 < N) :
    (N.divisors.card : ℝ) ≤ 4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
  have hu : 0 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have abv_100 : ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = N := by
    have := Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 6) (Nat.cast_nonneg _) (by norm_num)
    rw [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at this
    exact this
  have hG : (N.divisors.card : ℝ) ^ 3 ≤ 64 * N := by exact_mod_cast residue_matrix_condition_6.G.divisor_count_cube_bound N
  rw [← abv_100] at hG
  have : (N.divisors.card : ℝ) ^ 3 ≤ (4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 3 := by
    calc (N.divisors.card : ℝ) ^ 3 ≤ 64 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := hG
      _ = (4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this

theorem finite_place_bound_twice_level
    (h_arg_1470 : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
      (T : WittCoordinateLift W), SmoothHomogeneousPresentation W N T → ∀ fr : Frame W, ∀ v : HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W)),
        Core.finite_place_absolute_value v (2 * (N : preserves_product_and_polynomial W)) = 1 → Core.finite_place_absolute_value v fr.frame_polynomial_map < 1 →
        ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T α) ∈ preserves_product_and_polynomial W,
          V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T α) ≠ 0 ∧
          Core.finite_place_absolute_value v (⟨V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T α), hγ⟩ : preserves_product_and_polynomial W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            affineHeight_1 (V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T α)) ≤ 2 * affineHeight_1 fr.lam + 20 * Real.log (2 * N))
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : WittCoordinateLift W) (hS : SmoothHomogeneousPresentation W N T) (fr : Frame W) (s : Finset (HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W))))
    (hs : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (preserves_product_and_polynomial W)) ∉ v.asIdeal ∧ v.valuation (preserves_product_and_polynomial W) fr.frame_polynomial_map < 1) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) *
        (2 * affineHeight_1 fr.lam + 20 * Real.log (2 * N)) := by
  classical
  have hN : 0 < N := hS.1
  set u : ℝ := (N : ℝ) ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have abv_100 : u ^ 6 = N := by
    have := Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 6) (Nat.cast_nonneg _) (by norm_num)
    rw [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at this
    exact this
  have hsq : Real.sqrt N = u ^ 3 := by
    rw [← abv_100, show u ^ 6 = (u ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hneg : (N : ℝ) ^ (-(1 / 6 : ℝ)) = u⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg _)]
  have hd : (0 : ℝ) < Module.finrank ℚ (preserves_product_and_polynomial W) := by exact_mod_cast Module.finrank_pos
  set Y : ℝ := 2 * affineHeight_1 fr.lam + 20 * Real.log (2 * N) with hY
  set X : ℝ := (1 / (u ^ 3 / 2)) * ((Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * Y) with hX
  let P : HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W)) → ℕ → Prop := fun v α =>
    α ∣ N ∧ ∃ hγ : V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T α) ∈ preserves_product_and_polynomial W,
          V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T α) ≠ 0 ∧
          Core.finite_place_absolute_value v (⟨V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T α), hγ⟩ : preserves_product_and_polynomial W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            affineHeight_1 (V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T α)) ≤ 2 * affineHeight_1 fr.lam + 20 * Real.log (2 * N)
  have hP : ∀ v ∈ s, ∃ a ∈ N.divisors, P v a := by
    intro v wed_100
    have h_loc_7281 : Core.finite_place_absolute_value v (2 * (N : preserves_product_and_polynomial W)) = 1 := by
      have := finite_abs_nat_eq_one v (2 * N) (hs v wed_100).1
      push_cast at this
      exact this
    obtain ⟨α, h_le_8731, h_mem_588⟩ := h_arg_1470 K W N T hS fr v h_loc_7281 (finite_abs_lt_one_of_valuation_lt_one v (hs v wed_100).2)
    exact ⟨α, Nat.mem_divisors.mpr ⟨h_le_8731, hN.ne'⟩, h_le_8731, h_mem_588⟩
  have h_le_6741 : ∀ a ∈ N.divisors,
      ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ X := by
    intro a _
    by_cases eva_108 : (s.filter (fun v => P v a)).Nonempty
    · obtain ⟨v0, height_cons_one_le_sum⟩ := eva_108
      obtain ⟨_, hγ, h_ne_zero_669, _, hh⟩ := (Finset.mem_filter.mp height_cons_one_le_sum).2
      have h_loc_16408 : (⟨V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T a), hγ⟩ : preserves_product_and_polynomial W) ≠ 0 := by
        intro h; apply h_ne_zero_669; exact congrArg Subtype.val h
      have hfb := sum_log_norm_le_1 (s.filter (fun v => P v a)) ⟨V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T a), hγ⟩ h_loc_16408
        (u ^ 3 / 2) (by positivity) (by
          intro v wed_100
          obtain ⟨_, hγ', _, hb, _⟩ := (Finset.mem_filter.mp wed_100).2
          rw [← hsq]; exact hb)
      have hh' : affineHeight_1 (⟨V.recursive_weight_bound fr.lam (fr.PeriodGrowthBounds N T a), hγ⟩ : preserves_product_and_polynomial W) ≤ Y := by
        rw [← residue_matrix_condition_6.G.affine_height_map (preserves_product_and_polynomial W) (AlgebraicClosure K) (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K))]
        exact hh
      refine le_trans hfb ?_
      rw [hX]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hh' hd.le
    · rw [Finset.not_nonempty_iff_eq_empty] at eva_108
      rw [eva_108, Finset.sum_empty, hX]
      have h_mem_1528 : 0 ≤ Y := by
        have hh : 0 ≤ affineHeight_1 fr.lam := by
          rw [← frame_affine_height_eq, affineHeight_1]
          unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
          split_ifs with h
          · apply Real.log_nonneg
            exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
          · simp
        have : 0 ≤ Real.log (2 * N) :=
          Real.log_nonneg (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                              linarith)
        rw [hY]; positivity
      positivity
  have hg := filtered_log_norm_cover_bound s N.divisors P hP X h_le_6741
  have ht := divisor_count_cubic_root_bound N hN
  rw [← hu] at ht
  refine le_trans hg ?_
  have h_loc_24386 : 0 ≤ X := by
    have := h_le_6741 1 (Nat.mem_divisors.mpr ⟨one_dvd N, hN.ne'⟩)
    exact le_trans (Finset.sum_nonneg (fun v _ => log_abs_norm_nonneg v)) this
  calc (N.divisors.card : ℝ) * X ≤ 4 * u ^ 2 * X := mul_le_mul_of_nonneg_right ht h_loc_24386
    _ = 8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * Y := by
      rw [hneg, hX]
      field_simp
      ring

end

end residue_matrix_condition_6.F.DedekindWeierstrass
