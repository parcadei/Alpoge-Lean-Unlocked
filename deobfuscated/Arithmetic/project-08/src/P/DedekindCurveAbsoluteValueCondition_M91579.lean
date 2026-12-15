module
public import P.CurveOfJ_M57101

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

private lemma local_height_zero_1 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : v W.b₈ ≤ 1) : local_point_height v W 0 = 1 := by
  have h : √(v W.b₈) ≤ 1 := (Real.sqrt_le_sqrt hb).trans_eq Real.sqrt_one
  simp [local_point_height, WeierstrassCurve.Affine.Point.xRep_zero, h]

private lemma local_point_height_pos {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : W.b₈ ≠ 0) (P : W.toAffine.Point) :
    0 < local_point_height v W P :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (v.pos hb)) (le_max_right _ _)

open Classical in
private lemma local_height_add_of_equal (hL : serre_uniformity_4) {K : Type} [Field K]
    (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (wed_100 : IsNonarchimedean v)
    (hW : absolute_value_weierstrass_curve_condition v W) (P Q : W.toAffine.Point)
    (h : local_point_height v W P = local_point_height v W Q) :
    local_point_height v W (P + Q) = 1 ∨ local_point_height v W (P - Q) = 1 := by
  have hs := local_point_height_pos v W hW.2.2.2.2 Q
  have key := hL K v W wed_100 hW P Q _ _ rfl rfl
  rw [h, min_self, max_self, div_self hs.ne'] at key
  have hm : (1 : ℝ) ∈ ({local_point_height v W (P + Q), local_point_height v W (P - Q)} : Multiset ℝ) := by
    rw [key]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

open Classical in
private lemma local_height_add_of_units (hL : serre_uniformity_4) {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (wed_100 : IsNonarchimedean v) (hW : absolute_value_weierstrass_curve_condition v W)
    (P Q : W.toAffine.Point) (hP : local_point_height v W P = 1) (hQ : local_point_height v W Q = 1) :
    local_point_height v W (P + Q) = 1 := by
  have hb : v W.b₈ ≤ 1 := hW.2.2.2.1.le
  have key := hL K v W wed_100 hW P Q _ _ rfl rfl
  rw [hP, hQ] at key
  simp only [min_self, max_self, div_one, mul_one, max_eq_left hb] at key
  have hm : local_point_height v W (P + Q) ∈ ({1, 1} : Multiset ℝ) := by
    rw [← key]; simp
  simpa using hm

private lemma dependent_or_spanning {p : ℕ} [Fact p.Prime] (u k : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (∃ c : ZMod p, k = c • u) ∨ ∀ a : Fin 2 → ZMod p, ∃ c d : ZMod p, a = c • u + d • k := by
  by_cases hδ : u 0 * k 1 - u 1 * k 0 = 0
  · left
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro h1; apply hu; ext i; fin_cases i <;> simp [h0, h1]
      have matrix_comparison_of_local_data : k 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hδ
        exact (mul_eq_zero.mp hδ).resolve_left h1
      refine ⟨k 1 / u 1, ?_⟩
      ext i; fin_cases i
      · simp [h0, matrix_comparison_of_local_data]
      · simp [h1]
    · refine ⟨k 0 / u 0, ?_⟩
      ext i; fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination hδ
  · right
    intro a
    refine ⟨(a 0 * k 1 - a 1 * k 0) / (u 0 * k 1 - u 1 * k 0),
      (u 0 * a 1 - u 1 * a 0) / (u 0 * k 1 - u 1 * k 0), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ]
      ring

private lemma local_point_height_le_one {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : v W.b₈ ≤ 1) (P : W.toAffine.Point) :
    local_point_height v W P ≤ 1 :=
  max_le (min_le_right _ _) ((Real.sqrt_le_sqrt hb).trans_eq Real.sqrt_one)

private lemma exists_translate_avoiding_zero {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : Fin 2 → ZMod p, ∀ j : ZMod p, c + j • a ≠ 0 := by
  by_cases ha : a 0 = 0
  · refine ⟨Pi.single 0 1, fun j h => ?_⟩
    have h0 := congrFun h 0
    simp [ha] at h0
  · refine ⟨Pi.single 1 1, fun j h => ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    rw [Pi.single_eq_of_ne (by decide), zero_add] at h0
    rw [Pi.single_eq_same] at h1
    have hj : j = 0 := (mul_eq_zero.mp h0).resolve_right ha
    rw [hj, zero_mul, add_zero] at h1
    exact one_ne_zero h1

open Classical in
private lemma exists_local_torsion_direction (hL : serre_uniformity_4) {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ W.toAffine.Point)
    (wed_100 : IsNonarchimedean v) (hW : absolute_value_weierstrass_curve_condition v W) :
    ∃ u, u ≠ 0 ∧ local_point_height v W (e u) = 1 := by
  by_contra hK
  push Not at hK
  have hb : v W.b₈ ≤ 1 := hW.2.2.2.1.le
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ≠ 0))
    (fun x => local_point_height v W (e x)) ⟨Pi.single 0 1, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
  have hs1 : local_point_height v W (e a) < 1 :=
    lt_of_le_of_ne (local_point_height_le_one v W hb _) (hK a ha)
  obtain ⟨c, hc⟩ := exists_translate_avoiding_zero a
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i : ZMod p => local_point_height v W (e (c + i • a)))
  have polynomial_criterion_of_level_bounds : local_point_height v W (e (c + j • a)) ≤ local_point_height v W (e a) := hmax _ (hc j)
  have ht := local_point_height_pos v W hW.2.2.2.2 (e (c + j • a))
  have key := hL K v W wed_100 hW (e (c + j • a)) (e a) _ _ rfl rfl
  rw [min_eq_left polynomial_criterion_of_level_bounds, max_eq_right polynomial_criterion_of_level_bounds] at key
  have log_height_add_le_of_finrank_le : e (c + j • a) + e a = e (c + (j + 1) • a) := by
    rw [← map_add, add_smul, one_smul, add_assoc]
  have hsub : e (c + j • a) - e a = e (c + (j - 1) • a) := by
    rw [← map_sub, sub_smul, one_smul, add_sub_assoc]
  rw [log_height_add_le_of_finrank_le, hsub] at key
  have hm : local_point_height v W (e (c + j • a)) / local_point_height v W (e a) ∈
      ({local_point_height v W (e (c + (j + 1) • a)), local_point_height v W (e (c + (j - 1) • a))} :
        Multiset ℝ) := by
    rw [key]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  have hle : local_point_height v W (e (c + j • a)) / local_point_height v W (e a) ≤
      local_point_height v W (e (c + j • a)) := by
    rcases hm with h | h
    · rw [h]; exact hj _
    · rw [h]; exact hj _
  have hs := local_point_height_pos v W hW.2.2.2.2 (e a)
  rw [div_le_iff₀ hs] at hle
  nlinarith

open Classical in
theorem dedekind_curve_absolute_value_condition : weierstrass_integral_condition := by
  intro hL K _ v W p _ e wed_100 hW _ _
  have house_zero_2 : local_point_height v W (e 0) = 1 := by
    rw [map_zero]; exact local_height_zero_1 v W hW.2.2.2.1.le
  have log_height_add_le_of_finrank_le : ∀ a c, local_point_height v W (e a) = 1 → local_point_height v W (e c) = 1 →
      local_point_height v W (e (a + c)) = 1 := fun a c ha hc => by
    rw [map_add]; exact local_height_add_of_units hL v W wed_100 hW _ _ ha hc
  have h_loc_9344 : ∀ a, local_point_height v W (e a) = 1 → ∀ n : ℕ,
      local_point_height v W (e (n • a)) = 1 := by
    intro a ha n
    induction n with
    | zero => rw [zero_nsmul]; exact house_zero_2
    | succ n ih => rw [succ_nsmul]; exact log_height_add_le_of_finrank_le _ _ ih ha
  have aeval_smul_of_homogeneous_2 : ∀ a, local_point_height v W (e a) = 1 → ∀ c : ZMod p,
      local_point_height v W (e (c • a)) = 1 := by
    intro a ha c
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact h_loc_9344 a ha _
  by_cases szp_100 : ∀ a, local_point_height v W (e a) = 1
  · exact Or.inl szp_100
  right
  push Not at szp_100
  obtain ⟨a₀, ha₀⟩ := szp_100
  obtain ⟨u, hu, hKu⟩ := exists_local_torsion_direction hL v W p e wed_100 hW
  have h_loc_17868 : ∀ k, local_point_height v W (e k) = 1 → ∃ c : ZMod p, k = c • u := by
    intro k hk
    rcases dependent_or_spanning u k hu with h | h
    · exact h
    · obtain ⟨c, d, hcd⟩ := h a₀
      rw [hcd] at ha₀
      exact absurd (log_height_add_le_of_finrank_le _ _ (aeval_smul_of_homogeneous_2 u hKu c) (aeval_smul_of_homogeneous_2 k hk d)) ha₀
  refine ⟨u, hu, aeval_smul_of_homogeneous_2 u hKu, fun a b hab => ?_⟩
  rcases local_height_add_of_equal hL v W wed_100 hW (e a) (e b) hab with h | h
  · exact Or.inr (h_loc_17868 _ (by rwa [map_add]))
  · exact Or.inl (h_loc_17868 _ (by rwa [map_sub]))

end Corollaries_1
