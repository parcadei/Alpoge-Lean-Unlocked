import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace absolute_value_integrality

theorem root_eq_zero_or_mem {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (c : ℕ → K) (y : K)
    (hc0 : c 0 = 1) (hc : ∀ j ≤ n, c j ∈ V)
    (h : ∑ j ∈ Finset.range (n + 1), c j * y ^ (n - j) = 0) : y ∈ V := by
  by_contra hy
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ V.zero_mem)
  have hinv : y⁻¹ ∈ V := (V.mem_or_inv_mem y).resolve_left hy
  rcases n with _ | n
  · simp [hc0] at h
  rw [Finset.sum_range_succ', hc0] at h
  simp only [Nat.sub_zero, one_mul] at h
  have key : y = -∑ j ∈ Finset.range (n + 1), c (j + 1) * y⁻¹ ^ j := by
    have ten_101 : y ^ n ≠ 0 := pow_ne_zero _ hy0
    apply mul_left_cancel₀ ten_101
    have e1 : ∀ j ∈ Finset.range (n + 1), y ^ n * (c (j + 1) * y⁻¹ ^ j) =
        c (j + 1) * y ^ (n + 1 - (j + 1)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - (j + 1) = n - j by omega, pow_sub₀ _ hy0 hj', inv_pow]
      ring
    rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl e1, ← pow_succ]
    linear_combination h
  apply hy
  rw [key]
  refine V.neg_mem _ (V.sum_mem fun j hj => V.mul_mem _ _ (hc _ ?_) (V.pow_mem hinv _))
  have := Finset.mem_range.mp hj
  omega

theorem newton_recurrence_integrality {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (a : K) (E T : ℕ → K)
    (ha : a ∈ V) (h_loc_1940 : E 0 = 1)
    (hrec : ∀ j : ℕ, (j : K) * E j = -∑ i ∈ Finset.range j, E i * T (j - i))
    (hT : ∀ t, 0 < t → t ≤ n → a * T t ∈ V) :
    ∀ j ≤ n, a ^ j * (j.factorial : K) * E j ∈ V := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rcases j with _ | j
  · simp [h_loc_1940, V.one_mem]
  have eq : a ^ (j + 1) * ((j + 1).factorial : K) * E (j + 1) =
      -∑ i ∈ Finset.range (j + 1), ((j.factorial / i.factorial : ℕ) : K) *
        (a ^ i * (i.factorial : K) * E i) * a ^ (j - i) * (a * T (j + 1 - i)) := by
    have h1 : a ^ (j + 1) * ((j + 1).factorial : K) * E (j + 1) =
        a ^ (j + 1) * (j.factorial : K) * (((j + 1 : ℕ) : K) * E (j + 1)) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, hrec, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hf : (j.factorial : K) = ((j.factorial / i.factorial : ℕ) : K) * (i.factorial : K) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')]
    have hp : a ^ (j + 1) = a ^ i * a ^ (j - i) * a := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hf, hp]; ring
  rw [eq]
  refine V.neg_mem _ (V.sum_mem fun i hi => ?_)
  have hi' : i < j + 1 := Finset.mem_range.mp hi
  refine V.mul_mem _ _ (V.mul_mem _ _ (V.mul_mem _ _ (natCast_mem V _) (ih i hi' (by omega)))
    (V.pow_mem ha _)) (hT _ (by omega) (by omega))

theorem newton_recurrence_valuation_bound {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (θ a : K) (E T : ℕ → K)
    (ha : a ∈ V) (h_loc_1940 : E 0 = 1)
    (hrec : ∀ j : ℕ, (j : K) * E j = -∑ i ∈ Finset.range j, E i * T (j - i))
    (hsum : ∑ j ∈ Finset.range (n + 1), E j * θ ^ (n - j) = 0)
    (hT : ∀ t, 0 < t → t ≤ n → a * T t ∈ V) : (n.factorial : K) * a * θ ∈ V := by
  have hs := newton_recurrence_integrality V n a E T ha h_loc_1940 hrec hT
  refine root_eq_zero_or_mem V n (fun j => E j * ((n.factorial : K) * a) ^ j) _ (by simp [h_loc_1940]) ?_ ?_
  · intro j hj
    have hd : j.factorial ∣ n.factorial ^ j := by
      rcases j with _ | j
      · simp
      · exact dvd_pow (Nat.factorial_dvd_factorial hj) (by omega)
    have : E j * ((n.factorial : K) * a) ^ j =
        (a ^ j * (j.factorial : K) * E j) * ((n.factorial ^ j / j.factorial : ℕ) : K) := by
      have hc : ((n.factorial ^ j : ℕ) : K) =
          (j.factorial : K) * ((n.factorial ^ j / j.factorial : ℕ) : K) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
      rw [mul_pow, ← Nat.cast_pow, hc]; ring
    rw [this]
    exact V.mul_mem _ _ (hs j hj) (natCast_mem V _)
  · have e : ∀ j ∈ Finset.range (n + 1), E j * ((n.factorial : K) * a) ^ j *
        ((n.factorial : K) * a * θ) ^ (n - j) =
          ((n.factorial : K) * a) ^ n * (E j * θ ^ (n - j)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow _ θ, show ((n.factorial : K) * a) ^ n = ((n.factorial : K) * a) ^ j *
        ((n.factorial : K) * a) ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hj']]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hsum, mul_zero]

end absolute_value_integrality

namespace absolute_value_integrality

theorem weighted_pow_eq_aeval {K : Type} [Field K] (φ d q : K) (hq : q ≠ 0) (w t : ℕ) :
    (φ * d ^ w) ^ t = (q ^ (w * t))⁻¹ * (φ * (d * q) ^ w) ^ t := by
  field_simp
  ring

end absolute_value_integrality

theorem absolute_value_integrality : place_comparison_of_nonarchimedean_bound := by
  intro hL hML h_loc_8922 N₀ N w K _ _ _ X s b hB exists_weighted_homogeneous_monic_relation hN hw v wed_100 φ hφ h_loc_11712 V hV
  obtain ⟨A, hA⟩ := h_loc_8922 N₀ N w
  have h_loc_6071 := hA K X s b hB exists_weighted_homogeneous_monic_relation hN hw v φ hφ h_loc_11712
  obtain ⟨β, h_ne_zero_795⟩ := hL.valuation_compatibility_16 base_field v fun n => wed_100.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨trace_bound_of_entry_bounds, hfd, -⟩ := hL.relation_of_nonmembership base_field K X s b hB
  have det_eq_weight_two_minor := hB.two
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap base_field K (b j)))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hx : ∀ c, X.x ≠ algebraMap base_field K c := fun c h => trace_bound_of_entry_bounds (h ▸ isAlgebraic_algebraMap c)
  have : FiniteDimensional base_field⟮X.x⟯ K := hfd
  set θ := φ * (X.x - algebraMap base_field K (b i)) ^ w with hθ
  set q := ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap base_field K (b l)) with hq
  set q' : base_field⟮X.x⟯ :=
    ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen base_field X.x - algebraMap base_field base_field⟮X.x⟯ (b l))
  have hlo_172 : algebraMap base_field⟮X.x⟯ K q' = q := by
    simp only [q', q, map_prod, map_sub, AdjoinSimple.algebraMap_gen,
      ← IsScalarTower.algebraMap_apply]
  have tan_101 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx _)
  have h_loc_11417 : exists_real_invertible_intertwiner X b = (X.x - algebraMap base_field K (b i)) * q :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  obtain ⟨e, he0, hrec, hsum⟩ := hL.exists_lift_of_jacobian_ne_zero base_field⟮X.x⟯ K θ
  set n := finrank base_field⟮X.x⟯ K with hn
  have hnN : n ≤ N := by
    have : n = finrank_adjoin_le_card_of_galois_labels X := rfl
    nlinarith
  set a : K := (N.factorial : K) ^ N with ha
  have key := absolute_value_integrality.newton_recurrence_valuation_bound V n θ a (fun j => algebraMap base_field⟮X.x⟯ K (e j))
    (fun t => algebraMap base_field⟮X.x⟯ K (Algebra.trace base_field⟮X.x⟯ K (θ ^ t)))
    (V.pow_mem (natCast_mem V _) _)
    (by simp [he0]) ?_ ?_ ?_
  · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hnN
    have : (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap base_field K (b i)) ^ w =
        (c : K) * ((n.factorial : K) * a * θ) := by
      have hc' : (N.factorial : K) = (n.factorial : K) * c := by rw [hc, Nat.cast_mul]
      rw [hθ, ha, pow_succ]
      linear_combination ((N.factorial : K) ^ N * φ * (X.x - algebraMap base_field K (b i)) ^ w) * hc'
    refine ⟨i, ?_⟩
    rw [this]
    exact V.mul_mem _ _ (natCast_mem V c) key
  · intro j
    have := congrArg (algebraMap base_field⟮X.x⟯ K) (hrec j)
    simpa only [map_neg, map_sum, map_mul, map_natCast] using this
  · simpa only [Algebra.smul_def] using hsum
  · intro t ht height_comparison_of_auxiliary_hypotheses
    have hnd : n = finrank_adjoin_le_card_of_galois_labels X := rfl
    have hC := (h_loc_6071 t ht (by omega)).1 wed_100
    obtain ⟨hIs, con_105⟩ := hL.extend_atlas_at_index base_field K X s b hB w φ hφ t
    set p := trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ t) with hp
    have hM := hML base_field K β V X.x s (w * t) b i (C ((N.factorial : base_field) ^ N) * p) ?_ hB.inj det_eq_weight_two_minor
      hx ?_
      (fun j => hi j (Finset.mem_univ j)) ?_
    · convert hM using 1
      have exi_115 : aeval X.x p = algebraMap base_field⟮X.x⟯ K (aeval (AdjoinSimple.gen base_field X.x) p) := by
        rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      have h_loc_9489 : θ ^ t = (q' ^ (w * t))⁻¹ • ((φ * exists_real_invertible_intertwiner X b ^ w) ^ t) := by
        rw [Algebra.smul_def, map_inv₀, map_pow, hlo_172, h_loc_11417, hθ]
        exact absolute_value_integrality.weighted_pow_eq_aeval φ _ q tan_101 w t
      have h_loc_13864 : aeval (AdjoinSimple.gen base_field X.x) p =
          Algebra.trace base_field⟮X.x⟯ K ((φ * exists_real_invertible_intertwiner X b ^ w) ^ t) := hIs
      rw [aeval_mul, aeval_C, exi_115, h_loc_13864, h_loc_9489, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀,
        map_pow (algebraMap base_field⟮X.x⟯ K), hlo_172, ha, map_pow (algebraMap base_field K),
        map_natCast (algebraMap base_field K)]
      ring
    · intro c
      rw [hV c, h_ne_zero_795]
      exact NNReal.coe_le_one
    · calc (C ((N.factorial : base_field) ^ N) * p).natDegree ≤ p.natDegree := natDegree_C_mul_le _ _
        _ ≤ (s - 2) * w * t := con_105
        _ ≤ (s - 1) * (w * t) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · intro j hj
      have eva_108 : b i - b j ≠ 0 := sub_ne_zero.mpr (hB.inj.ne hj.symm)
      have hρ : (0 : ℝ) < β (b i - b j) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr eva_108))
      have hP := hL.poly base_field β (b i) _ hρ
      rw [hP.mul, hP.const]
      have h1 := hC i j hj
      rw [h_ne_zero_795] at h1
      push_cast [map_pow, one_mul] at h1 ⊢
      exact h1

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
