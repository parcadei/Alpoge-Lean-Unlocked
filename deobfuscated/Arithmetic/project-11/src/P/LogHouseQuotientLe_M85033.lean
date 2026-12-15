import P.Value_M39105

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K]

private lemma ht_le_log_max_house {x : K} (hx : IsIntegral ℤ x) :
    AbcStatement_1.ht x ≤ Real.log (max 1 (house x)) := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := ⟨⟨x, hx⟩, rfl⟩
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [AbcStatement_1.ht, div_le_iff₀ hd, NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (algebraMap (𝓞 K) K a)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    have h1 : v (algebraMap (𝓞 K) K a) ≤ 1 := by
      rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
      exact FinitePlace.norm_le_one K (FinitePlace.maximalIdeal v) a
    rw [Real.posLog_def]
    exact max_eq_left (Real.log_nonpos (by positivity) h1)
  rw [hfin, add_zero]
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (algebraMap (𝓞 K) K a))
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (house (algebraMap (𝓞 K) K a))) := by
        refine Finset.sum_le_sum fun v _ => ?_
        gcongr
        rw [← Real.posLog_eq_log_max_one (house_nonneg _)]
        rw [← InfinitePlace.norm_embedding_eq]
        refine Real.posLog_le_posLog ?_ ?_
        · linarith [norm_nonneg (v.embedding (algebraMap (𝓞 K) K a))]
        exact norm_embedding_le_house _ _
    _ = Real.log (max 1 (house (algebraMap (𝓞 K) K a))) * finrank ℚ K := by
        rw [← Finset.sum_mul, mul_comm, ← InfinitePlace.sum_mult_eq]
        push_cast
        ring

omit [NumberField K] in
private lemma coeff_mul_sum_right (F G : K[X]) (m : ℕ) :
    (F * G).coeff m =
      ∑ b ∈ Finset.range (G.natDegree + 1), (if b ≤ m then F.coeff (m - b) else 0) * G.coeff b := by
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  split_ifs <;> simp

private lemma house_coeff_mul_le (F G : K[X]) {A B : ℝ} (hF : ∀ j, house (F.coeff j) ≤ A)
    (hG : ∀ j, house (G.coeff j) ≤ B) (m : ℕ) :
    house ((F * G).coeff m) ≤ (G.natDegree + 1) * (A * B) := by
  have hA : 0 ≤ A := (house_nonneg _).trans (hF 0)
  rw [coeff_mul_sum_right]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ b ∈ Finset.range (G.natDegree + 1),
        house ((if b ≤ m then F.coeff (m - b) else 0) * G.coeff b)
      ≤ ∑ b ∈ Finset.range (G.natDegree + 1), A * B := by
        refine Finset.sum_le_sum fun b _ => (house_mul_le _ _).trans ?_
        refine mul_le_mul ?_ (hG b) (house_nonneg _) hA
        split_ifs
        · exact hF _
        · simpa [house] using hA
    _ = (G.natDegree + 1) * (A * B) := by simp

private lemma house_coeff_pow_le (G : K[X]) {B : ℝ} (hG : ∀ j, house (G.coeff j) ≤ B)
    (k m : ℕ) : house ((G ^ k).coeff m) ≤ ((G.natDegree + 1) * B) ^ k := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs
    · simpa using (house_intCast (K := K) 1).le
    · have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
      rw [h0]
      exact zero_le_one
  | succ k ih =>
    rw [pow_succ]
    refine (house_coeff_mul_le _ _ ih hG m).trans (le_of_eq ?_)
    ring

private lemma house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  have hneg : house (-y) = house y := by simp [house]
  rw [sub_eq_add_neg, ← hneg]
  exact house_add_le _ _

private lemma house_coeff_quotient_le (Q E : K[X]) {H M : ℝ} (hH : 0 ≤ H) (hM : 1 ≤ M)
    (hPi : ∀ j, IsIntegral ℤ ((Q * E).coeff j)) (h_loc_24041 : ∀ j, IsIntegral ℤ (E.coeff j))
    (h_loc_15897 : ∀ j, house ((Q * E).coeff j) ≤ H) (h_loc_13119 : ∀ j, house (E.coeff j) ≤ M) (r : ℕ)
    (hr : r ≤ Q.natDegree) :
    IsIntegral ℤ (E.leadingCoeff ^ (r + 1) * Q.coeff (Q.natDegree - r)) ∧
      house (E.leadingCoeff ^ (r + 1) * Q.coeff (Q.natDegree - r)) ≤
        H * ((E.natDegree + 1) * M) ^ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  set n := Q.natDegree with hn
  set e := E.natDegree with he
  set c := E.leadingCoeff with hc
  have hc' : c = E.coeff e := rfl
  have first_period_eq : 0 ≤ M := zero_le_one.trans hM
  have hcM : house c ≤ M := hc' ▸ h_loc_13119 e
  have key : c ^ (r + 1) * Q.coeff (n - r) = c ^ r * (Q * E).coeff (n - r + e) -
      ∑ b ∈ Finset.range e, c ^ r * Q.coeff (n - r + e - b) * E.coeff b := by
    rw [coeff_mul_sum_right, Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_left (by simp only [Finset.mem_range] at hb; omega)], Finset.sum_range_succ,
      Nat.add_sub_cancel, ← hc', ← he, mul_add, Finset.mul_sum]
    simp only [← mul_assoc]
    ring
  set T : ℝ := if r = 0 then 0 else H * M ^ r * (e + 1) ^ (r - 1) with hT
  have adj_101 : 0 ≤ T := by rw [hT]; split_ifs <;> positivity
  have h_loc_5629 : ∀ b ∈ Finset.range e, IsIntegral ℤ (c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ∧
      house (c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ≤ T := by
    intro b hb
    simp only [Finset.mem_range] at hb
    by_cases hs : r < e - b
    · have hz : Q.coeff (n - r + e - b) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
      rw [hz, mul_zero, zero_mul, h0]
      exact ⟨isIntegral_zero, adj_101⟩
    · rw [not_lt] at hs
      obtain ⟨hu, h_le_3400⟩ := ih (r - (e - b)) (by omega) (by omega)
      have hidx : n - r + e - b = n - (r - (e - b)) := by omega
      have hsplit : c ^ r * Q.coeff (n - r + e - b) * E.coeff b =
          c ^ (e - b - 1) * (c ^ (r - (e - b) + 1) * Q.coeff (n - (r - (e - b)))) * E.coeff b := by
        rw [hidx, ← mul_assoc, ← pow_add]
        congr 3
        omega
      rw [hsplit]
      refine ⟨((h_loc_24041 e).pow _ |>.mul hu).mul (h_loc_24041 b), ?_⟩
      have hr0 : r ≠ 0 := by omega
      rw [hT, ite_eq_right hr0]
      calc house (c ^ (e - b - 1) * (c ^ (r - (e - b) + 1) * Q.coeff (n - (r - (e - b)))) *
            E.coeff b)
          ≤ M ^ (e - b - 1) * (H * ((e + 1) * M) ^ (r - (e - b))) * M := by
            refine (house_mul_le _ _).trans (mul_le_mul ?_ (h_loc_13119 b) (house_nonneg _) (by positivity))
            refine (house_mul_le _ _).trans (mul_le_mul ?_ h_le_3400 (house_nonneg _) (by positivity))
            exact (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) hcM _)
        _ = H * M ^ r * (e + 1) ^ (r - (e - b)) := by
            have : M ^ (e - b - 1) * M ^ (r - (e - b)) * M = M ^ r := by
              rw [← pow_add, ← pow_succ]
              congr 1
              omega
            rw [mul_pow, ← this]
            ring
        _ ≤ H * M ^ r * (e + 1) ^ (r - 1) := by
            gcongr
            · linarith
            · omega
  refine ⟨?_, ?_⟩
  · rw [key]
    exact ((h_loc_24041 e).pow _ |>.mul (hPi _)).sub (IsIntegral.sum _ fun b hb => (h_loc_5629 b hb).1)
  · rw [key]
    refine (house_sub_le _ _).trans ?_
    have h1 : house (c ^ r * (Q * E).coeff (n - r + e)) ≤ M ^ r * H :=
      (house_mul_le _ _).trans (mul_le_mul ((house_pow _ _).le.trans
        (pow_le_pow_left₀ (house_nonneg _) hcM _)) (h_loc_15897 _) (house_nonneg _) (by positivity))
    have h2 : house (∑ b ∈ Finset.range e, c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ≤ e * T :=
      (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun b hb => (h_loc_5629 b hb).2).trans
        (by simp))
    refine (add_le_add h1 h2).trans ?_
    rw [hT]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · rw [ite_eq_right h.ne']
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have h1 : (1 : ℝ) ≤ (e + 1) ^ r' :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
      have h_loc_13571 : 0 ≤ H * M ^ (r' + 1) := by positivity
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ (_ + 1 : ℝ) r']
      nlinarith [mul_le_mul_of_nonneg_left h1 h_loc_13571, (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

theorem log_house_quotient_le {P D : (𝓞 K)[X]} (k : ℕ) {ℓ : ℝ} (hD : D ≠ 0)
    (hdvd : D.map (algebraMap (𝓞 K) K) ^ k ∣ P.map (algebraMap (𝓞 K) K))
    (hP : ∀ j, Real.log (max 1 (house ((P.coeff j : 𝓞 K) : K))) ≤ ℓ)
    (hD' : ∀ j, Real.log (max 1 (house ((D.coeff j : 𝓞 K) : K))) ≤ ℓ) (j : ℕ) :
    AbcStatement_1.ht ((P.map (algebraMap (𝓞 K) K) / D.map (algebraMap (𝓞 K) K) ^ k).coeff j) ≤
      (4 * P.natDegree + 4) * ((k + 1) * (ℓ + Real.log (D.natDegree + 2)) + Real.log
          (P.natDegree + 2) + 1) := by
  have hinj := RingOfIntegers.coe_injective (K := K)
  have hℓ : 0 ≤ ℓ := (Real.log_nonneg (le_max_left _ _)).trans (hP 0)
  have hp0 : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ D.natDegree := Nat.cast_nonneg _
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_le_7154 : 0 ≤ Real.log (P.natDegree + 2) := Real.log_nonneg (by linarith)
  have h_le_6383 : 0 ≤ Real.log (D.natDegree + 2) := Real.log_nonneg (by linarith)
  have h_le_8326 : 0 ≤ Real.log (D.natDegree + 1) := Real.log_nonneg (by linarith)
  have h_le_1889 : Real.log (D.natDegree + 1) ≤ Real.log (D.natDegree + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  set CoordinateComplexityBounds := P.map (algebraMap (𝓞 K) K) with h_loc_6280
  set bidegree_component_1 := D.map (algebraMap (𝓞 K) K) with h_loc_18474
  set E := bidegree_component_1 ^ k with hE
  set Q := CoordinateComplexityBounds / E with hQ
  have h_loc_1940 : E ≠ 0 := pow_ne_zero _ ((Polynomial.map_ne_zero_iff hinj).mpr hD)
  have h_loc_379 : Q * E = CoordinateComplexityBounds := by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' h_loc_1940 hdvd
  by_cases hj : Q = 0 ∨ Q.natDegree < j
  · have hz : Q.coeff j = 0 := by
      rcases hj with h | h
      · rw [h, coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt h
    rw [hz, AbcStatement_1.ht, Height.logHeight₁_zero, zero_div]
    positivity
  rw [not_or, not_lt] at hj
  obtain ⟨h_ne_zero_368, hj⟩ := hj
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x : 𝓞 K, Real.log (max 1 (house (x : K))) ≤ ℓ →
      house (algebraMap (𝓞 K) K x) ≤ Real.exp ℓ :=
    fun x hx => (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp hx)
  have h_loc_15897 : ∀ i, house (CoordinateComplexityBounds.coeff i) ≤ Real.exp ℓ := fun i => by rw [coeff_map]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad _ (hP i)
  have h_loc_17854 : ∀ i, house (bidegree_component_1.coeff i) ≤ Real.exp ℓ := fun i => by
    rw [coeff_map]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad _ (hD' i)
  set M := ((D.natDegree + 1) * Real.exp ℓ) ^ k with h_arg_5284
  have h_loc_13119 : ∀ i, house (E.coeff i) ≤ M := fun i => by
    have := house_coeff_pow_le bidegree_component_1 h_loc_17854 k i
    rwa [h_loc_18474, natDegree_map_eq_of_injective hinj] at this
  have h_le_5400 : 1 ≤ Real.exp ℓ := Real.one_le_exp hℓ
  have hM : 1 ≤ M := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) h_le_5400)
  have hPi : ∀ i, IsIntegral ℤ ((Q * E).coeff i) := fun i => by
    rw [h_loc_379, coeff_map]; exact RingOfIntegers.isIntegral_coe _
  have h_loc_24041 : ∀ i, IsIntegral ℤ (E.coeff i) := fun i => by
    rw [hE, h_loc_18474, ← Polynomial.map_pow, coeff_map]; exact RingOfIntegers.isIntegral_coe _
  set n := Q.natDegree with hn
  set e := E.natDegree with he
  have exists_weighted_homogeneous_monic_relation : n + e = P.natDegree := by
    rw [hn, he, ← natDegree_mul h_ne_zero_368 h_loc_1940, h_loc_379, h_loc_6280, natDegree_map_eq_of_injective hinj]
  set r := n - j with hr
  obtain ⟨hu, h_le_3400⟩ := house_coeff_quotient_le Q E (Real.exp_pos ℓ).le hM hPi h_loc_24041
    (by rw [h_loc_379]; exact h_loc_15897) h_loc_13119 r (by omega)
  have hnr : n - r = j := by omega
  rw [← hn, hnr] at hu h_le_3400
  set c := E.leadingCoeff with hc
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr h_loc_1940
  have hcM : house c ≤ M := h_loc_13119 e
  have hsplit : Q.coeff j = (c ^ (r + 1))⁻¹ * (c ^ (r + 1) * Q.coeff j) := by
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ hc0)]
  have h_loc_19600 : AbcStatement_1.ht (Q.coeff j) ≤
      (r + 1) * AbcStatement_1.ht c + AbcStatement_1.ht (c ^ (r + 1) * Q.coeff j) := by
    conv_lhs => rw [hsplit]
    simp only [AbcStatement_1.ht]
    rw [← mul_div_assoc, ← add_div]
    gcongr
    refine (Height.logHeight₁_mul_le _ _).trans (le_of_eq ?_)
    rw [Height.logHeight₁_inv, Height.logHeight₁_pow]
    push_cast
    ring
  have hc1 : AbcStatement_1.ht c ≤ Real.log M :=
    (ht_le_log_max_house (h_loc_24041 e)).trans (Real.log_le_log (by positivity) (max_le hM hcM))
  have hu1 : AbcStatement_1.ht (c ^ (r + 1) * Q.coeff j) ≤ Real.log (Real.exp ℓ * ((e + 1) * M) ^ r) := by
    refine (ht_le_log_max_house hu).trans (Real.log_le_log (by positivity) (max_le ?_ h_le_3400))
    exact one_le_mul_of_one_le_of_one_le h_le_5400 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) hM))
  have h_le_2254 : Real.log M = k * (Real.log (D.natDegree + 1) + ℓ) := by
    rw [h_arg_5284, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have h_loc_5751 : Real.log (Real.exp ℓ * ((e + 1) * M) ^ r) =
      ℓ + r * (Real.log (e + 1) + Real.log M) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
  have hrp : (r : ℝ) ≤ P.natDegree := by exact_mod_cast (show r ≤ P.natDegree by omega)
  have h_le_4297 : Real.log (e + 1) ≤ Real.log (P.natDegree + 2) := by
    refine Real.log_le_log (by positivity) ?_
    have : (e : ℝ) ≤ P.natDegree := by exact_mod_cast (show e ≤ P.natDegree by omega)
    linarith
  have h_le_8846 : 0 ≤ Real.log (e + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  refine h_loc_19600.trans ?_
  rw [h_loc_5751, h_le_2254] at hu1
  rw [h_le_2254] at hc1
  have hX : k * (Real.log (D.natDegree + 1) + ℓ) ≤ (k + 1) * (ℓ + Real.log (D.natDegree + 2)) := by
    nlinarith
  have h_loc_24386 : 0 ≤ k * (Real.log (D.natDegree + 1) + ℓ) := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith [mul_le_mul hrp hX h_loc_24386 hp0, mul_le_mul hrp h_le_4297 h_le_8846 hp0,
    mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ r + 1)]

end ExplicitBounds_1.NumberFieldPlaces_1
