import P.LogWeightedRatio_M75102
import P.ValuationProductPrimePowers_M87233
import P.LogHeightNatCastLeFinrankMulLog_M05112

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module _root_.AbcStatement_1 Height

theorem height_nat_and_inv_le_log (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := ExplicitBounds_1.MarkedSubalgebraFamily.log_height_nat_cast_le_finrank_mul_log F m hm
  refine ⟨?_, ?_⟩ <;> simp only [AbcStatement_1.ht, Height.logHeight₁_inv] <;>
    rw [div_le_iff₀ hd] <;> linarith

variable {Φ F : Type} [Field F]

private theorem one_le_maximal_weight (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (wed_100 : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) : 1 ≤ w (v f) := by
  have h1 : w (v f) * w (v (inv f)) = 1 := by rw [← map_mul, wed_100, map_one]
  have h2 := hf (inv f)
  by_contra h
  push Not at h
  nlinarith [w.nonneg (v f), w.nonneg (v (inv f))]

private theorem abs_eq_one_of_inverse_and_max (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (wed_100 : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) (h1 : w (v f) ≤ 1)
    (g : Φ) : w (v g) = 1 := by
  have h2 : w (v g) * w (v (inv g)) = 1 := by rw [← map_mul, wed_100, map_one]
  have h3 := (hf (inv g)).trans h1
  apply le_antisymm ((hf g).trans h1)
  nlinarith [mul_le_mul_of_nonneg_left h3 (w.nonneg (v g))]

private theorem nat_cast_le_one_of_nonarchimedean_2 [NumberField F] (w : FinitePlace F) (m : ℕ) :
    w (m : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w) fun x y => w.add_le x y

private theorem pos_log_eq_zero_or_ge_log_norm [NumberField F] (w : FinitePlace F) {x : F}
    (hx : x ≠ 0) :
    Real.posLog (w x) = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) := by
  obtain ⟨h2, com_102⟩ := ExplicitBounds_1.MarkedSubalgebraFamily.finite_place_value_group F w
  obtain ⟨e, he⟩ := com_102 x hx
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by exact_mod_cast h2
  have h_le_5243 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Real.log_nonneg (by linarith)
  rcases le_or_gt (-e) 0 with h | h
  · left
    have hle : w x ≤ 1 := by rw [he]; exact zpow_le_one_of_nonpos₀ (by linarith) h
    exact max_eq_left (Real.log_nonpos (apply_nonneg w x) hle)
  · right
    have h_loc_21736 : (1 : ℝ) ≤ ((-e : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -e)
    have exh_100 : Real.log (w x) =
        ((-e : ℤ) : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      rw [he, Real.log_zpow]
    have hnn : 0 ≤ Real.log (w x) := by rw [exh_100]; exact mul_nonneg (by linarith) h_le_5243
    rw [show Real.posLog (w x) = Real.log (w x) from max_eq_right hnn, exh_100]
    nlinarith

theorem archimedean_estimate_4 : archimedean_bound_4 := by
  intro γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b wed_100
  classical
  have : Nonempty Φ := ⟨𝓜.normalized_coordinate_ratio 𝓜.root⟩
  have height_cons_one_le_sum : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using wed_100 g
  choose fa period_pairing_add_left_1 using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have h_loc_2119 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    one_le_maximal_weight w.1 𝓜.inv v wed_100 (period_pairing_add_left_1 w)
  have h_loc_22799 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    one_le_maximal_weight w.1 𝓜.inv v wed_100 (hfb w)
  obtain ⟨hsupp, hsum⟩ := ExplicitBounds_1.MarkedSubalgebraFamily.finite_pos_log_support_and_place_sum F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have h_loc_24556 : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have h_loc_25213 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact Real.posLog_eq_log ((h_loc_22799 w).trans (le_abs_self _))
  have form_nonneg_of_mem : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  have h_loc_21594 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_loc_12523 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg form_nonneg_of_mem
  set H := ∑ f, logHeight₁ (v f) with hH
  have h_le_2403 : ∑ᶠ w, n w ≤ H := by linarith
  have h_ne_zero_173 : 0 ≤ H := by linarith
  have h_loc_3032 : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← h_loc_25213 w, h0] at this
      exact lt_irrefl _ this
    exact abs_eq_one_of_inverse_and_max w.1 𝓜.inv v wed_100 (hfb w) h1 g
  have h_loc_24454 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact pos_log_eq_zero_or_ge_log_norm w (height_cons_one_le_sum _)
  obtain ⟨m, S, hm0, h_le_4430, hS, hnS, h_mem_2436⟩ := ExplicitBounds_1.MarkedSubalgebraFamily.exists_finite_place_bound F n A hA h_loc_24556 h_loc_24454
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA1 : (1 : ℝ) ≤ A := Nat.one_le_cast.mpr hA
  have h_ne_zero_861 : (0 : ℝ) < A := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊H / (A * Real.log 2)⌋₊ + 1 := ⟨_, rfl⟩
  have matrix_comparison_of_local_data : k ≠ 0 := by rw [hk]; exact Nat.succ_ne_zero _
  have h_cont_126 : (k : ℝ) = (⌊H / (A * Real.log 2)⌋₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
  have hkle : k * Real.log 2 ≤ H / A + 1 := by
    have h1 := Nat.floor_le (div_nonneg h_ne_zero_173 (by positivity : (0 : ℝ) ≤ A * Real.log 2))
    have h3 : H / (A * Real.log 2) * Real.log 2 = H / A := by field_simp
    have h_le_8428 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
    have h4 := mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ H / (A * Real.log 2) + 1 by linarith) h_loc_5194.le
    linarith
  have h_loc_24250 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let u : Bool → Fˣ := fun j =>
    cond j ((Units.mk0 (2 : F) two_ne_zero)⁻¹ ^ k) (Units.mk0 (m : F) h_loc_24250)
  have h_loc_1774 : ((u true : Fˣ) : F) = ((2 ^ k : ℕ) : F)⁻¹ := by simp [u]
  have h_loc_19600 : ∀ j, ht (u j : F) ≤ 2 * H + 1 := by
    intro j
    cases j
    · have := (height_nat_and_inv_le_log F m hm0).1
      change ht (m : F) ≤ 2 * H + 1
      linarith
    · rw [h_loc_1774]
      have h1 := (height_nat_and_inv_le_log F (2 ^ k) (pow_ne_zero _ two_ne_zero)).2
      have h2 : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
        push_cast; exact Real.log_pow 2 k
      have h3 : H / A ≤ H := div_le_self h_ne_zero_173 hA1
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : FramedExponentData Φ B s, κ.BoundedAdjointLattice l c W A ∧
      (∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.normalized_coordinate_ratio (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (k * Real.log 2) := by
    intro w
    have hw : w ((u true : Fˣ) : F) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [h_loc_1774, map_inv₀, w.map_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have h_loc_4741 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two matrix_comparison_of_local_data
    have hlt : w ((u true : Fˣ) : F) < 1 := by rw [hw]; exact inv_lt_one_of_one_lt₀ h_loc_4741
    have h_loc_5751 : -Real.log (w ((u true : Fˣ) : F)) = k * Real.log 2 := by
      rw [hw, Real.log_inv, neg_neg, Real.log_pow]
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) :=
      Real.posLog_eq_log ((h_loc_2119 w).trans (le_abs_self _))
    have hle : Real.posLog (w (v (fa w))) ≤ H := by
      have h1 : (w.mult : ℝ) * Real.posLog (w (v (fa w))) ≤
          ∑ w' : InfinitePlace F, (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))) :=
        Finset.single_le_sum
          (f := fun w' : InfinitePlace F => (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))))
          (fun w' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
      have h2 : Real.posLog (w (v (fa w))) ≤ (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
        le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      linarith
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w ((u true : Fˣ) : F))
      rw [h_loc_5751, ← hp]
      have h_loc_3057 : H < A * (k * Real.log 2) := by
        have h1 := Nat.lt_floor_add_one (H / (A * Real.log 2))
        rw [← h_cont_126, div_lt_iff₀ (by positivity)] at h1
        linarith
      linarith
    obtain ⟨κ, hadm, h_le_893, hg⟩ := (FramedExponentData.paired_weight_inverse_identity γ Φ B s 𝓜 l D c W A F w.1
      v u (a w) (fa w) true wed_100 (period_pairing_add_left_1 w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, h_le_893, ?_⟩
    have hg' : Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.normalized_coordinate_ratio (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w ((u true : Fˣ) : F)) := hg
    rw [h_loc_5751, ← hp] at hg'
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    linarith
  obtain ⟨residue_parameter_endomorphism, htS⟩ : ∃ residue_parameter_endomorphism : FinitePlace F → ℝ,
      ∀ w, residue_parameter_endomorphism w = if w ∈ S then -Real.log (w (m : F)) else 0 := ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : FramedExponentData Φ B s, κ.BoundedAdjointLattice l c W A ∧
      (∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.normalized_coordinate_ratio (b w)))⁻¹)) - r) - (D + c + s) * n w - W * residue_parameter_endomorphism w ≤
          -Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, com_102⟩ := ExplicitBounds_1.MarkedSubalgebraFamily.finite_place_value_group F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := nat_cast_le_one_of_nonarchimedean_2 w m
    have h_loc_20707 : Real.log (w ((v (𝓜.normalized_coordinate_ratio (b w)))⁻¹)) = -Real.log (w (v (𝓜.normalized_coordinate_ratio (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (form_nonneg_of_mem w)
    have hloc := FramedExponentData.paired_weight_inverse_identity γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w)
      false wed_100 (hfb w) hm1
    by_cases h_loc_23872 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w h_loc_23872
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← h_loc_25213 w]; exact hnA
      obtain ⟨κ, hadm, h_le_893, hg⟩ := hloc.1 hlt hA'
      refine ⟨κ, hadm, h_le_893, fun r hr0 _ => ?_, fun h _ => absurd h_loc_23872 h⟩
      have hg' : Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.normalized_coordinate_ratio (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← h_loc_25213 w] at hg'
      rw [htS w, ite_eq_left h_loc_23872, h_loc_20707]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, h_le_893, hg⟩ := hloc.2.1 hunit
        have hg' : Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) = l * Real.log (w (v (𝓜.normalized_coordinate_ratio (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, h_le_893, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← h_loc_25213 w] at hg'
          rw [htS w, ite_eq_right h_loc_23872, h_loc_20707]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := h_loc_3032 w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (h_loc_3032 w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w h_loc_23872).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have h_loc_5751 : -Real.log (w (m : F)) =
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← h_loc_25213 w, h_loc_5751]; exact hnA
        have ten_101 : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e :=
          fun i => by
            obtain ⟨e, he⟩ := com_102 _ (height_cons_one_le_sum (𝓜.fr (b w) i))
            exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, h_le_893, hg⟩ := hloc.2.2 hlt hA' ten_101
        refine ⟨κ, hadm, h_le_893, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.normalized_coordinate_ratio (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← h_loc_25213 w, h_loc_5751] at hg'
        rw [htS w, ite_eq_right h_loc_23872, h_loc_20707, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', h_loc_19600, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = h_loc_24556.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or,
      not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold w_arith.V.adelic_height place_selection_height
  beta_reduce
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; first
    | exact (hb' w).2.2.2 h1 h0
    | have hu := h_loc_3032 w h0
      rw [ite_eq_right (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one,
        sub_zero])
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hI : ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).local_exponent_sum_sub_correction 𝓜 l D v u)) ≤
      -(l * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((v (𝓜.normalized_coordinate_ratio (a x)))⁻¹))) +
        (D + c + s) * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
        W * (finrank ℚ F * (k * Real.log 2)) := by
    rw [hd, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv]
    linarith
  have hF : ∑ w ∈ T, Real.log (w ((b' w).local_exponent_sum_sub_correction 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.normalized_coordinate_ratio (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, residue_parameter_endomorphism w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => ite_eq_left h
    linarith
  have h_le_4595 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, residue_parameter_endomorphism w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, ite_eq_right hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, ite_eq_left hw]
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_ne_zero_699 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h_loc_6768 : (0 : ℝ) ≤ D + c + s := by positivity
  have h2n : 2 * (∑ᶠ w, n w) / A ≤ 2 * H / A := div_le_div_of_nonneg_right (by linarith) h_ne_zero_861.le
  have h_loc_10516 : ∑ w ∈ T, residue_parameter_endomorphism w ≤ finrank ℚ F * (2 * H / A + Real.log |(discr F : ℝ)|) := by
    rw [htT]
    exact h_mem_2436.trans (mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio)
  have polynomial_condition_6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkle has_matrix_derivative_at_ratio) h_ne_zero_699
  have polynomial_compatibility_6 := mul_le_mul_of_nonneg_left h_loc_10516 h_ne_zero_699
  have h_loc_19178 : (D + c + s) * (∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
      ∑ w ∈ T, n w) ≤ (D + c + s) * H := mul_le_mul_of_nonneg_left (by linarith) h_loc_6768
  have spe_100 : 3 * H / A = H / A + 2 * H / A := by ring
  rw [spe_100]
  linarith

end ExplicitBounds_1.height_bound_with_error

end
