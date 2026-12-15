import P.CompactChartDensityGluing_M89898

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1
open scoped Classical

namespace arithmetic_height_of_global_bound

variable {K : Type} [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]

theorem local_bound_const_mul_1 (hC : Bou_101) (Q : Place_1 base_field K) {n : ℤ} (c : base_field) {a : K} (h : Q.finrank_le_sum_local_contributions n a) :
    Q.finrank_le_sum_local_contributions n (algebraMap base_field K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap base_field K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [hC.intermediate_field_polynomial_condition_holds_6 base_field K Q _ _ hc' ha, hC.field_algebra_condition base_field K Q c hc, zero_add]
  exact h

theorem local_bound_sub (hC : Bou_101) (Q : Place_1 base_field K) {n : ℤ} {a b : K} (ha : Q.finrank_le_sum_local_contributions n a)
    (hb : Q.finrank_le_sum_local_contributions n b) : Q.finrank_le_sum_local_contributions n (a - b) := by
  have hb' : Q.finrank_le_sum_local_contributions n (-b) := by simpa using local_bound_const_mul_1 hC Q (-1) hb
  rw [sub_eq_add_neg]
  exact hC.to_add_valuation_1 base_field K Q n a (-b) ha hb'

theorem local_bound_sum (hC : Bou_101) (Q : Place_1 base_field K) {n : ℤ} {ι : Type} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, Q.finrank_le_sum_local_contributions n (g i)) : Q.finrank_le_sum_local_contributions n (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hC.to_add_valuation_1 base_field K Q n _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem transfer_of_surjective_reindexing (hC : Bou_101) (Q : Place_1 base_field K) {a : K} {c : base_field}
    (h : Q.finrank_le_sum_local_contributions 1 (a - algebraMap base_field K c)) : Q.val a = c := by
  have hex : ∃ c : base_field, Q.finrank_le_sum_local_contributions 1 (a - algebraMap base_field K c) := ⟨c, h⟩
  have hspec := Classical.choose_spec hex
  have wed_100 : Q.val a = Classical.choose hex := by
    unfold Place_1.val
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [wed_100]
  by_contra eva_108
  have hcd : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm eva_108)
  have h2 : Q.finrank_le_sum_local_contributions 1 (algebraMap base_field K (c - Classical.choose hex)) := by
    have h3 := local_bound_sub hC Q hspec h
    rwa [show a - algebraMap base_field K (Classical.choose hex) - (a - algebraMap base_field K c) =
      algebraMap base_field K (c - Classical.choose hex) by rw [map_sub]; ring] at h3
  rcases h2 with h2 | h2
  · exact hcd ((map_eq_zero _).mp h2)
  · rw [hC.field_algebra_condition base_field K Q _ hcd] at h2
    norm_num at h2

theorem place_val_linear_combination (hC : Bou_101) (Q : Place_1 base_field K) {r : ℕ} (f : Fin r → K) (a : Fin r → base_field)
    (hf : ∀ k, Q.finrank_le_sum_local_contributions 0 (f k)) : Q.val (∑ k, a k • f k) = ∑ k, a k * Q.val (f k) := by
  apply transfer_of_surjective_reindexing hC
  have e : ∑ k, a k • f k - algebraMap base_field K (∑ k, a k * Q.val (f k)) =
      ∑ k, algebraMap base_field K (a k) * (f k - algebraMap base_field K (Q.val (f k))) := by
    simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact local_bound_sum hC Q _ _ fun k _ => local_bound_const_mul_1 hC Q _ (hC.field_extension_condition_31 base_field K Q _ (hf k))

theorem valuation_sum_le_of_forall_le_2 (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) {ι : Type} (s : Finset ι)
    (g : ι → base_field) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (wed_100 _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

end arithmetic_height_of_global_bound

theorem arithmetic_height_of_global_bound : arithmetic_height_condition_18 := by
  intro hC h_ne_zero_828 K _ _ _ X s b hb v m r f γ A hm hA hf hbound Q hQ
  have h_lt_505 : ∀ j, 0 ≤ ⨅ l, v ((Q j).val X.x - b l) :=
    fun j => Real.iInf_nonneg fun l => v.nonneg _
  have h_le_1071 : ∀ j l, (⨅ l, v ((Q j).val X.x - b l)) ≤ v ((Q j).val X.x - b l) :=
    fun j l => ciInf_le (Set.finite_range _).bddBelow l
  have hfac : (0 : ℝ) ≤ r.factorial * A ^ r := by positivity
  by_cases hpos : ∀ j, 0 < ⨅ l, v ((Q j).val X.x - b l)
  swap
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hj0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm hj (h_lt_505 j)
    have hz : frame_local_height v X b m f Q = 0 := by
      unfold frame_local_height
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0]; exact zero_pow hm.ne'), mul_zero]
    rw [hz, mul_zero]
    exact ⟨hfac, fun _ => by positivity⟩
  have has_independent_restrictions : ∀ j k, (Q j).finrank_le_sum_local_contributions 0 (f k) := by
    intro j k
    have hnot : (Q j).val X.x ∉ Set.range b := by
      rintro ⟨l, hl⟩
      have h1 := (hpos j).trans_le (h_le_1071 j l)
      rw [hl, sub_self, map_zero] at h1
      exact lt_irrefl _ h1
    exact (h_ne_zero_828 K X s b hb m (f k) (hf k) (Q j) (hQ j) hnot).1
  set ρ : Fin r → ℝ := fun j => ⨅ l, v ((Q j).val X.x - b l) with hρ
  set N : Matrix (Fin r) (Fin r) base_field := Matrix.of fun i j => (Q j).val (∑ k, γ i k • f k) with hN
  have hmul : γ * Matrix.of (fun i j => (Q j).val (f i)) = N := by
    ext i j
    rw [Matrix.mul_apply, hN, Matrix.of_apply, arithmetic_height_of_global_bound.place_val_linear_combination hC (Q j) f (γ i) (fun k => has_independent_restrictions j k)]
    simp
  have hP : 0 < ∏ j, ρ j ^ m := Finset.prod_pos fun j _ => pow_pos (hpos j) m
  have heq : v γ.det * frame_local_height v X b m f Q = v N.det * ∏ j, ρ j ^ m := by
    unfold frame_local_height
    rw [← mul_assoc, ← map_mul, ← Matrix.det_mul, hmul]
  have h_loc_5629 : ∀ σ : Equiv.Perm (Fin r),
      v (((Equiv.Perm.sign σ : ℤ) : base_field) * ∏ i, N (σ i) i) * ∏ j, ρ j ^ m ≤ A ^ r := by
    intro σ
    have hs : v (((Equiv.Perm.sign σ : ℤ) : base_field) * ∏ i, N (σ i) i) = v (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, map_prod, ← Finset.prod_mul_distrib]
    calc ∏ i, v (N (σ i) i) * ρ i ^ m ≤ ∏ _i : Fin r, A :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg (h_lt_505 i) m))
            fun i _ => hbound (σ i) (Q i) (hQ i) (ρ i) (hpos i) (h_le_1071 i)
      _ = A ^ r := by simp
  rw [heq, Matrix.det_apply']
  refine ⟨?_, fun wed_100 => ?_⟩
  · calc v (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : base_field) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m
        ≤ (∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : base_field) * ∏ i, N (σ i) i)) *
          ∏ j, ρ j ^ m := mul_le_mul_of_nonneg_right (v.sum_le _ _) hP.le
      _ = ∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : base_field) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), A ^ r := Finset.sum_le_sum fun σ _ => h_loc_5629 σ
      _ = r.factorial * A ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [← le_div_iff₀ hP]
    exact arithmetic_height_of_global_bound.valuation_sum_le_of_forall_le_2 v wed_100 _ _ _ (div_nonneg (by positivity) hP.le)
      fun σ _ => (le_div_iff₀ hP).mpr (h_loc_5629 σ)

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
