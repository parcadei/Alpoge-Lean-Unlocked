import P.AdjointComponentWeight_M42929

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open scoped ENNReal

private def prime_family_weight (p m : ℕ) (θ c : ℝ) (α : Fin (m + 1) → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * adjoint_component_weight p α / (θ * p ^ m))))

private def finite_set_measure_bound (p m : ℕ) (θ : ℝ) (S : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 * (S : ℝ) / (θ * p ^ m))))

private lemma empty_tuple_sum {β : Type*} : ∀ (n : ℕ) (f : Fin n → β → ℝ≥0∞),
    ∑' a : Fin n → β, ∏ k, f k (a k) = ∏ k, ∑' b, f k b
  | 0, f => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact tsum_eq_single (Fin.elim0 : Fin 0 → β) fun b hb => absurd (funext fun i => i.elim0) hb
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => β).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, empty_tuple_sum n fun k => f k.succ]

private lemma fiber_ncard_eq_tsum {γ : Type*} (D : γ → ℕ) (P : γ → Prop) [DecidablePred P] (S : ℕ)
    (hs : {a | D a = S ∧ P a}.Finite) :
    ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) = ∑' a, if D a = S ∧ P a then 1 else 0 := by
  have hx' : ∀ x ∈ hs.toFinset, D x = S ∧ P x := fun x hx => hs.mem_toFinset.mp hx
  rw [tsum_eq_sum (f := fun a => if D a = S ∧ P a then (1 : ℝ≥0∞) else 0)
      (s := hs.toFinset) fun x hx => if_neg fun h => hx (hs.mem_toFinset.mpr h),
    Set.ncard_eq_toFinset_card _ hs, Finset.sum_ite_of_true hx']
  simp

private lemma coordinate_le_adjoint_weight {p m : ℕ} (hp : 0 < p) (α : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    α j ≤ adjoint_component_weight p α :=
  calc α j ≤ p ^ (j : ℕ) * α j := Nat.le_mul_of_pos_left _ (pow_pos hp _)
    _ ≤ ∑ i : Fin (m + 1), p ^ (i : ℕ) * α i :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) => p ^ (i : ℕ) * α i)
          (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    _ = adjoint_component_weight p α := rfl

private lemma finite_specialized_zero_set_1 (p m N S : ℕ) (hp : 0 < p) :
    {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S}.Finite := by
  refine (Fintype.piFinset fun _ : Fin N =>
    Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (S + 1)).finite_toSet.subset ?_
  intro a ha
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_range]
  refine Nat.lt_succ_of_le ?_
  calc a k j ≤ adjoint_component_weight p (a k) := coordinate_le_adjoint_weight hp _ _
    _ ≤ ∑ k, adjoint_component_weight p (a k) :=
      Finset.single_le_sum (f := fun k => adjoint_component_weight p (a k)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
    _ = S := ha

private lemma prod_weight_eq_exp (p m N : ℕ) (θ c : ℝ) (a : Fin N → Fin (m + 1) → ℕ) :
    ∏ k, prime_family_weight p m θ c (a k) =
      ENNReal.ofReal (Real.exp (-(c * ((∑ k, adjoint_component_weight p (a k) : ℕ) : ℝ) / (θ * p ^ m)))) := by
  have h : -(c * ((∑ k, adjoint_component_weight p (a k) : ℕ) : ℝ) / (θ * p ^ m)) =
      ∑ k, -(c * (adjoint_component_weight p (a k) : ℝ) / (θ * p ^ m)) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [h, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
    (f := fun k => Real.exp (-(c * (adjoint_component_weight p (a k) : ℝ) / (θ * p ^ m)))) fun _ _ =>
        (Real.exp_pos _).le]
  rfl

private lemma prod_weight_eq_weight_sum (p m N : ℕ) (θ : ℝ) (a : Fin N → Fin (m + 1) → ℕ) :
    ∏ k, prime_family_weight p m θ 1 (a k) = finite_set_measure_bound p m θ (∑ k, adjoint_component_weight p (a k)) := by
  rw [prod_weight_eq_exp, finite_set_measure_bound]

private lemma weighted_sum_over_degree_fibers {γ : Type*} (D : γ → ℕ) (P : γ → Prop) [DecidablePred P] (F : γ → ℝ≥0∞)
    (e : ℕ → ℝ≥0∞) (hF : ∀ a, F a = e (D a)) (V : ℕ) (hfin : ∀ S, {a | D a = S ∧ P a}.Finite) :
    ∑ S ∈ Finset.range (V + 1), e S * ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) =
      ∑' a, if D a ≤ V ∧ P a then F a else 0 := by
  calc ∑ S ∈ Finset.range (V + 1), e S * ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) =
        ∑ S ∈ Finset.range (V + 1), ∑' a, if D a = S ∧ P a then F a else 0 :=
        Finset.sum_congr rfl fun S _ => by
          rw [fiber_ncard_eq_tsum D P S (hfin S), ← ENNReal.tsum_mul_left]
          refine tsum_congr fun a => ?_
          split_ifs with h
          · rw [mul_one, hF, h.1]
          · rw [mul_zero]
    _ = ∑' a, ∑ S ∈ Finset.range (V + 1), if D a = S ∧ P a then F a else 0 :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ = ∑' a, if D a ≤ V ∧ P a then F a else 0 := tsum_congr fun a => by
        by_cases hP : P a
        · simp only [hP, and_true]
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_range, Nat.lt_succ_iff]
        · simp [hP]

private lemma exp_product_le_shifted {x n d T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hd : d < n * (1 - x) * T) :
    Real.exp (-(1 * d / T)) ≤ Real.exp (x * (n * (1 - x))) * Real.exp (-((1 + x) * d / T)) := by
  have h : d / T ≤ n * (1 - x) := by
    rw [div_le_iff₀ hT]
    linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : (1 + x) * d / T = d / T + x * (d / T) := by ring
  rw [e, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h hx]

private lemma exp_neg_le_split {x s U T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hs : U ≤ s) :
    Real.exp (-(1 * s / T)) ≤ Real.exp (-(x * U / T)) * Real.exp (-((1 - x) * s / T)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : x * U / T ≤ x * s / T := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hx) hT.le
  have e : (1 - x) * s / T = s / T - x * s / T := by ring
  rw [e, one_mul]
  linarith

private lemma subgradient_estimate_of_antitone {x θ : ℝ} {m b : ℕ} (hx : 0 < x) (hx1 : x ≤ 1 / 16) (hθ : 8 ≤ θ)
    (hb : ((m : ℝ) + 1) * x ^ 2 = 2 * b) :
    Real.exp (x * (((m : ℝ) + 1) * (1 - x))) * (Real.exp (2 * (1 + x) / θ) / (1 + x) ^ (m + 1)) ≤
      2 / 2 ^ b := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x - 5 / 8 * x ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hyx : y ≤ x := by rw [hy]; nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp y ≤ 1 + x := by
    have h := Real.exp_bound' (n := 3) hy0 (by linarith) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy0 hyx 2
    have h3 : y ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hy0 hyx 3
    have h4 : x ^ 3 ≤ x ^ 2 / 16 := by nlinarith
    nlinarith [sq_nonneg x]
  have ten_101 : Real.exp (((m : ℝ) + 1) * y) ≤ (1 + x) ^ (m + 1) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos y).le parabolic_lie_automorphism_exp_of_nilpotent_ad _
  have h_loc_10794 : 2 * (1 + x) / θ ≤ 17 / 64 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have he1 : Real.exp (2 * (1 + x) / θ) ≤ 2 :=
    calc Real.exp (2 * (1 + x) / θ) ≤ Real.exp (17 / 64) := Real.exp_le_exp.mpr h_loc_10794
      _ ≤ 1 / (1 - 17 / 64) := (Real.exp_bound_div_one_sub_of_interval' (by norm_num)
          (by norm_num)).le
      _ ≤ 2 := by norm_num
  have intertwine_transformed_operator : (2 : ℝ) ^ b ≤ Real.exp (3 / 4 * b) := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
    norm_num at this ⊢
    linarith
  have h_loc_4200 : Real.exp (-(3 / 4 * b)) ≤ 1 / 2 ^ b := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) intertwine_transformed_operator
  have hsub : x * (((m : ℝ) + 1) * (1 - x)) - ((m : ℝ) + 1) * y = -(3 / 4 * b) := by
    rw [hy]
    linear_combination (-3 / 8 : ℝ) * hb
  calc Real.exp (x * (((m : ℝ) + 1) * (1 - x))) * (Real.exp (2 * (1 + x) / θ) / (1 + x) ^ (m + 1)) =
        Real.exp (2 * (1 + x) / θ) * Real.exp
            (x * (((m : ℝ) + 1) * (1 - x))) / (1 + x) ^ (m + 1) := by
        ring
    _ ≤ Real.exp (2 * (1 + x) / θ) * Real.exp (x * (((m : ℝ) + 1) * (1 - x))) /
        Real.exp (((m : ℝ) + 1) * y) := div_le_div_of_nonneg_left (by positivity)
            (Real.exp_pos _) ten_101
    _ = Real.exp (2 * (1 + x) / θ) * Real.exp (-(3 / 4 * b)) := by
        rw [mul_div_assoc, ← Real.exp_sub, hsub]
    _ ≤ 2 * (1 / 2 ^ b) := mul_le_mul he1 h_loc_4200 (Real.exp_pos _).le (by norm_num)
    _ = 2 / 2 ^ b := by ring

private lemma lintegral_weighted_measure_le {x θ : ℝ} {m b N : ℕ} (hx : 0 < x) (hx1 : x ≤ 1 / 16) (hθ : 8 ≤ θ)
    (hb : ((m : ℝ) + 1) * x ^ 2 = 2 * b) (h_mem_2364 : 3 ≤ b) (hN : 1 ≤ N) :
    Real.exp (-(x * (N * ((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ^ N ≤ 1 / 4 := by
  have h1x : 0 < 1 - x := by linarith
  have bounded_field_representation_one : 1 ≤ (1 - x) * Real.exp (x + 16 / 15 * x ^ 2) := by
    have h := Real.add_one_le_exp (x / (1 - x))
    have hq : x / (1 - x) ≤ x + 16 / 15 * x ^ 2 := by
      rw [div_le_iff₀ h1x]
      nlinarith
    have e : (1 - x) * (x / (1 - x) + 1) = 1 := by field_simp; ring
    calc (1 : ℝ) = (1 - x) * (x / (1 - x) + 1) := e.symm
      _ ≤ (1 - x) * Real.exp (x / (1 - x)) := mul_le_mul_of_nonneg_left h h1x.le
      _ ≤ (1 - x) * Real.exp (x + 16 / 15 * x ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) h1x.le
  have hρ : Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1) ≤
      Real.exp (1 / 4) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2)) := by
    rw [div_le_iff₀ (pow_pos h1x _)]
    have ten_101 : 1 ≤ (1 - x) ^ (m + 1) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2)) := by
      rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
      exact one_le_pow₀ bounded_field_representation_one
    have he : Real.exp (2 * (1 - x) / θ) ≤ Real.exp (1 / 4) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ten_101 (Real.exp_pos (1 / 4)).le]
  have hA : Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ≤ 1 / 4 :=
    calc Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
          (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ≤
          Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
            (Real.exp (1 / 4) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2))) :=
          mul_le_mul_of_nonneg_left hρ (Real.exp_pos _).le
      _ = Real.exp (1 / 4 - 28 / 15 * b) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          linear_combination (-14 / 15 : ℝ) * hb
      _ ≤ Real.exp (-5) := by
          apply Real.exp_le_exp.mpr
          have : (3 : ℝ) ≤ b := by exact_mod_cast h_mem_2364
          linarith
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 5])
  have h_ne_zero_861 : 0 ≤ Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (pow_pos h1x _).le)
  rw [show -(x * (N * ((m : ℝ) + 1) * (1 + 2 * x))) =
      (N : ℝ) * -(x * (((m : ℝ) + 1) * (1 + 2 * x))) by ring,
    Real.exp_nat_mul, ← mul_pow]
  exact (pow_le_of_le_one h_ne_zero_861 (by linarith) (by omega)).trans hA

private lemma weighted_sum_comm_mul {ι κ : Type*} (s : Finset κ) (t : Finset ι) (e : κ → ℝ≥0∞) (c : ℝ≥0∞)
    (B : ι → κ → ℝ≥0∞) :
    ∑ S ∈ s, e S * (c * ∑ i ∈ t, B i S) = c * ∑ i ∈ t, ∑ S ∈ s, e S * B i S := by
  calc ∑ S ∈ s, e S * (c * ∑ i ∈ t, B i S) = ∑ S ∈ s, ∑ i ∈ t, c * (e S * B i S) :=
        Finset.sum_congr rfl fun S _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = c * ∑ i ∈ t, ∑ S ∈ s, e S * B i S := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

private lemma prime_weight_tsum_bound (p m N : ℕ) (θ c L : ℝ) (K R : ℝ≥0∞) (i : Fin N)
    (hw : ∀ α : Fin (m + 1) → ℕ, (adjoint_component_weight p α : ℝ) < L → prime_family_weight p m θ 1 α ≤
        K * prime_family_weight p m θ c α)
    (h_loc_10337 : ennreal_weight_bound p m θ c ≤ R * ennreal_weight_bound p m θ 1) :
    ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if (adjoint_component_weight p (a i) : ℝ) < L then ∏ k, prime_family_weight p m θ 1 (a k) else 0) ≤
      K * R * ennreal_weight_bound p m θ 1 ^ N := by
  calc ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if (adjoint_component_weight p (a i) : ℝ) < L then ∏ k, prime_family_weight p m θ 1 (a k) else 0) ≤
      ∑' a : Fin N → Fin (m + 1) → ℕ,
        K * ∏ k, (if k = i then prime_family_weight p m θ c else prime_family_weight p m θ 1) (a k) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with h
          · calc ∏ k, prime_family_weight p m θ 1 (a k) ≤
                ∏ k, ((if k = i then K else 1) *
                  (if k = i then prime_family_weight p m θ c else prime_family_weight p m θ 1) (a k)) :=
                Finset.prod_le_prod fun k _ => by
                  split_ifs with hk
                  · subst hk
                    exact hw (a k) h
                  · rw [one_mul]
              _ = K * ∏ k, (if k = i then prime_family_weight p m θ c else prime_family_weight p m θ 1) (a k) := by
                rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i)]
          · simp
    _ = K * ∏ k, ∑' α, (if k = i then prime_family_weight p m θ c else prime_family_weight p m θ 1) α := by
        rw [ENNReal.tsum_mul_left, empty_tuple_sum]
    _ ≤ K * ∏ k : Fin N, ((if k = i then R else 1) * ennreal_weight_bound p m θ 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun k _ => ?_) (by simp)
        split_ifs
        · exact h_loc_10337
        · rw [one_mul]
          exact le_rfl
    _ = K * R * ennreal_weight_bound p m θ 1 ^ N := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i),
            Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma prime_weight_tsum_comparison (p m N V : ℕ) (θ c : ℝ) (K R : ℝ≥0∞)
    (hw : ∀ a : Fin N → Fin (m + 1) → ℕ, V < ∑ k, adjoint_component_weight p (a k) →
      ∏ k, prime_family_weight p m θ 1 (a k) ≤ K * ∏ k, prime_family_weight p m θ c (a k))
    (h_loc_10337 : ennreal_weight_bound p m θ c ≤ R * ennreal_weight_bound p m θ 1) :
    ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if ∑ k, adjoint_component_weight p (a k) ≤ V ∧ True then 0 else ∏ k, prime_family_weight p m θ 1 (a k)) ≤
      K * R ^ N * ennreal_weight_bound p m θ 1 ^ N := by
  calc ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if ∑ k, adjoint_component_weight p (a k) ≤ V ∧ True then 0 else ∏ k, prime_family_weight p m θ 1 (a k)) ≤
      ∑' a : Fin N → Fin (m + 1) → ℕ, K * ∏ k, prime_family_weight p m θ c (a k) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with h
          · simp
          · exact hw a (by simpa using h)
    _ = K * ennreal_weight_bound p m θ c ^ N := by
        rw [ENNReal.tsum_mul_left, empty_tuple_sum N (fun _ => prime_family_weight p m θ c), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rfl
    _ ≤ K * (R * ennreal_weight_bound p m θ 1) ^ N := by gcongr
    _ = K * R ^ N * ennreal_weight_bound p m θ 1 ^ N := by rw [mul_pow, mul_assoc]

private lemma sum_weight_le_of_partial_bound (p m N V : ℕ) (θ L : ℝ) (K : ℝ≥0∞) (hp : 0 < p) (i : Fin N)
    (h_loc_13512 : ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (adjoint_component_weight p (a i) : ℝ) < L then ∏ k, prime_family_weight p m θ 1 (a k) else 0) ≤ K) :
    ∑ S ∈ Finset.range (V + 1), finite_set_measure_bound p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧
            (adjoint_component_weight p (a i) : ℝ) < L}.ncard : ℝ≥0∞) ≤
      K := by
  have h := weighted_sum_over_degree_fibers (γ := Fin N → Fin (m + 1) → ℕ) (fun a => ∑ k : Fin N, adjoint_component_weight p (a k))
    (fun a => (adjoint_component_weight p (a i) : ℝ) < L) (fun a => ∏ k : Fin N, prime_family_weight p m θ 1 (a k))
        (finite_set_measure_bound p m θ)
    (fun a => prod_weight_eq_weight_sum p m N θ a) V fun S =>
        (finite_specialized_zero_set_1 p m N S hp).subset fun a ha => ha.1
  refine h.trans_le (le_trans (ENNReal.tsum_le_tsum fun a => ?_) h_loc_13512)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · simp
  · exact le_rfl

private lemma finite_matrix_exponent_estimate (p m N q V : ℕ) (θ L : ℝ) (K : ℝ≥0∞) (hp : 0 < p)
    (hcon : ∀ S ≤ V, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S}.ncard ≤
      q * ∑ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧
        (adjoint_component_weight p (a i) : ℝ) < L}.ncard)
    (h_loc_13512 : ∀ i : Fin N, ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (adjoint_component_weight p (a i) : ℝ) < L then ∏ k, prime_family_weight p m θ 1 (a k) else 0) ≤ K) :
    ∑ S ∈ Finset.range (V + 1), finite_set_measure_bound p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧ True}.ncard : ℝ≥0∞) ≤
      q * (N * K) := by
  have hF : ∀ a : Fin N → Fin (m + 1) → ℕ, ∏ k, prime_family_weight p m θ 1 (a k) =
      finite_set_measure_bound p m θ (∑ k, adjoint_component_weight p (a k)) := prod_weight_eq_weight_sum p m N θ
  calc ∑ S ∈ Finset.range (V + 1), finite_set_measure_bound p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧ True}.ncard : ℝ≥0∞) ≤
      ∑ S ∈ Finset.range (V + 1), finite_set_measure_bound p m θ S * ((q : ℝ≥0∞) * ∑ i : Fin N,
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧
          (adjoint_component_weight p (a i) : ℝ) < L}.ncard : ℝ≥0∞)) := by
        refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (by simp)
        have h := hcon S (Nat.lt_succ_iff.mp (Finset.mem_range.mp hS))
        simp only [and_true]
        exact_mod_cast h
    _ = q * ∑ i : Fin N, ∑ S ∈ Finset.range (V + 1), finite_set_measure_bound p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, adjoint_component_weight p (a k) = S ∧
          (adjoint_component_weight p (a i) : ℝ) < L}.ncard : ℝ≥0∞) := weighted_sum_comm_mul _ _ _ _ _
    _ ≤ q * ∑ _i : Fin N, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            sum_weight_le_of_partial_bound p m N V θ L K hp i (h_loc_13512 i)) (by simp)
    _ = q * (N * K) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem witt_presentation_condition_holds : witt_presentation_condition_1 := by
  intro hM p N q b X m θ hp hN hb hX hm hθ
  have hp0 : 0 < p := by omega
  have h_loc_18163 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_8042 : (8 : ℝ) ≤ θ := by nlinarith
  have h_ne_zero_1249 : 0 < θ := by linarith
  have adj_101 : 0 < θ * (p : ℝ) ^ m := mul_pos h_ne_zero_1249 (pow_pos h_loc_18163 m)
  have h_loc_10108 : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have h_mem_2113 : (X : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hx0 : (0 : ℝ) < 1 / (X : ℝ) := div_pos one_pos (by linarith)
  have hx1 : (1 : ℝ) / (X : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h_loc_10108
  have dedekind_bound_of_eliminant : ((m : ℝ) + 1) * (1 / (X : ℝ)) ^ 2 = 2 * (b : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hm
    push_cast at h
    rw [h]
    calc (X : ℝ) ^ 2 * (2 * (b : ℝ)) * (1 / (X : ℝ)) ^ 2 =
          2 * (b : ℝ) * ((X : ℝ) * (1 / (X : ℝ))) ^ 2 := by
          ring
      _ = 2 * (b : ℝ) := by rw [mul_one_div_cancel h_mem_2113, one_pow, mul_one]
  have h_mem_2364 : 3 ≤ b := by
    have h_loc_9582 : 8 ≤ 2 ^ b := le_trans (by nlinarith) hb
    by_contra h
    push_neg at h
    interval_cases b <;> norm_num at h_loc_9582
  obtain ⟨first_period_eq, h_loc_6215, -⟩ := hM p m θ 1 hp h_ne_zero_1249 one_pos
  have h_mem_252 := (hM p m θ (1 + 1 / (X : ℝ)) hp h_ne_zero_1249 (by linarith)).2.2
  have h_loc_11725 := (hM p m θ (1 - 1 / (X : ℝ)) hp h_ne_zero_1249 (by linarith)).2.2
  by_contra hcon
  push_neg at hcon
  set U : ℝ := (N : ℝ) * ((m : ℝ) + 1) * (1 + 2 / (X : ℝ)) * θ * (p : ℝ) ^ m with hU
  set L : ℝ := ((m : ℝ) + 1) * (1 - 1 / (X : ℝ)) * θ * (p : ℝ) ^ m with hL
  have h_loc_10578 : 0 ≤ U := by rw [hU]; positivity
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = ⌊U⌋₊ := ⟨_, rfl⟩
  obtain ⟨h_loc_23616, h_loc_1907⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal
      (Real.exp (1 / (X : ℝ) * (((m : ℝ) + 1) * (1 - 1 / (X : ℝ))))) :=
    ⟨_, rfl⟩
  obtain ⟨KU, hKU⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal
      (Real.exp (-(1 / (X : ℝ) * U / (θ * (p : ℝ) ^ m)))) := ⟨_, rfl⟩
  obtain ⟨differential_height_family_condition, hRA⟩ : ∃ R : ℝ≥0∞,
      R = ENNReal.ofReal (Real.exp (2 * (1 + 1 / (X : ℝ)) / θ) / (1 + 1 / (X : ℝ)) ^ (m + 1)) :=
          ⟨_, rfl⟩
  obtain ⟨finite_family_index_3, hRT⟩ : ∃ R : ℝ≥0∞,
      R = ENNReal.ofReal (Real.exp (2 * (1 - 1 / (X : ℝ)) / θ) / (1 - 1 / (X : ℝ)) ^ (m + 1)) :=
          ⟨_, rfl⟩
  rw [← hRA] at h_mem_252
  rw [← hRT] at h_loc_11725
  have h_loc_13512 : ∀ i : Fin N, ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (adjoint_component_weight p (a i) : ℝ) < L then ∏ k, prime_family_weight p m θ 1 (a k) else 0) ≤
        h_loc_23616 * differential_height_family_condition * ennreal_weight_bound p m θ 1 ^ N := by
    intro i
    refine prime_weight_tsum_bound p m N θ (1 + 1 / (X : ℝ)) L h_loc_23616 differential_height_family_condition i (fun α h => ?_) h_mem_252
    rw [h_loc_1907]
    unfold prime_family_weight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (exp_product_le_shifted hx0.le adj_101 (lt_of_lt_of_eq h (by rw [hL]; ring)))
  have htail := prime_weight_tsum_comparison p m N V θ (1 - 1 / (X : ℝ)) KU finite_family_index_3 (fun a h => by
      have h_loc_21159 : U ≤ ((∑ k, adjoint_component_weight p (a k) : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one U
        have h2 : (V : ℝ) + 1 ≤ ((∑ k, adjoint_component_weight p (a k) : ℕ) : ℝ) := by
          have h3 := Nat.succ_le_of_lt h
          exact_mod_cast h3
        rw [← hV] at h1
        linarith
      rw [prod_weight_eq_exp, prod_weight_eq_exp, hKU, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (exp_neg_le_split hx0.le adj_101 h_loc_21159)) h_loc_11725
  have h_loc_3471 := finite_matrix_exponent_estimate p m N q V θ L (h_loc_23616 * differential_height_family_condition * ennreal_weight_bound p m θ 1 ^ N) hp0
    (fun S hS => hcon S (by rw [hV] at hS; exact (Nat.le_floor_iff h_loc_10578).mp hS)) h_loc_13512
  have hsplit : ennreal_weight_bound p m θ 1 ^ N ≤ q * (N * (h_loc_23616 * differential_height_family_condition * ennreal_weight_bound p m θ 1 ^ N)) +
      KU * finite_family_index_3 ^ N * ennreal_weight_bound p m θ 1 ^ N := by
    have h_le_3987 : ∑' a : Fin N → Fin (m + 1) → ℕ, ∏ k, prime_family_weight p m θ 1 (a k) =
        ennreal_weight_bound p m θ 1 ^ N := by
      rw [empty_tuple_sum N (fun _ => prime_family_weight p m θ 1), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rfl
    have hlo_133 := weighted_sum_over_degree_fibers (fun a : Fin N → Fin (m + 1) → ℕ => ∑ k, adjoint_component_weight p (a k))
        (fun _ => True)
      (fun a => ∏ k, prime_family_weight p m θ 1 (a k)) (finite_set_measure_bound p m θ)
      (prod_weight_eq_weight_sum p m N θ) V fun S => (finite_specialized_zero_set_1 p m N S hp0).subset fun a ha => ha.1
    rw [← h_le_3987]
    calc ∑' a : Fin N → Fin (m + 1) → ℕ, ∏ k, prime_family_weight p m θ 1 (a k) =
        ∑' a : Fin N → Fin (m + 1) → ℕ,
          (if ∑ k, adjoint_component_weight p (a k) ≤ V ∧ True then ∏ k, prime_family_weight p m θ 1 (a k) else 0) +
        ∑' a : Fin N → Fin (m + 1) → ℕ,
          (if ∑ k, adjoint_component_weight p (a k) ≤ V ∧ True then 0 else ∏ k, prime_family_weight p m θ 1 (a k)) := by
          rw [← ENNReal.tsum_add]
          exact tsum_congr fun a => by split_ifs <;> simp
      _ ≤ _ := by
          rw [h_le_3987]
          exact add_le_add (hlo_133.symm.le.trans h_loc_3471) htail
  have h_le_540 : h_loc_23616 * differential_height_family_condition ≤ ENNReal.ofReal (2 / 2 ^ b) := by
    rw [h_loc_1907, hRA, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (subgradient_estimate_of_antitone hx0 hx1 h_loc_8042 dedekind_bound_of_eliminant)
  have hUT : 1 / (X : ℝ) * U / (θ * (p : ℝ) ^ m) =
      1 / (X : ℝ) * (N * ((m : ℝ) + 1) * (1 + 2 * (1 / (X : ℝ)))) := by
    rw [mul_div_assoc]
    congr 1
    rw [div_eq_iff adj_101.ne', hU]
    ring
  have h_le_3155 : KU * finite_family_index_3 ^ N ≤ ENNReal.ofReal (1 / 4) := by
    have h1x : (0 : ℝ) ≤ 1 - 1 / (X : ℝ) := by linarith
    rw [hKU, hRT, ← ENNReal.ofReal_pow (div_nonneg (Real.exp_pos _).le (pow_nonneg h1x _)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, hUT]
    exact ENNReal.ofReal_le_ofReal (lintegral_weighted_measure_le hx0 hx1 h_loc_8042 dedekind_bound_of_eliminant h_mem_2364 hN)
  have h_loc_10654 : (q : ℝ≥0∞) * N * (h_loc_23616 * differential_height_family_condition) ≤ ENNReal.ofReal (1 / 4) := by
    have h_loc_9582 : (8 : ℝ) * (q + 1) * N ≤ 2 ^ b := by exact_mod_cast hb
    calc (q : ℝ≥0∞) * N * (h_loc_23616 * differential_height_family_condition) ≤ (q : ℝ≥0∞) * N * ENNReal.ofReal (2 / 2 ^ b) := by gcongr
      _ = ENNReal.ofReal (q * N * (2 / 2 ^ b)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 4) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have tan_101 : (0 : ℝ) ≤ q := by positivity
          nlinarith
  have h_loc_16179 : (q : ℝ≥0∞) * N * (h_loc_23616 * differential_height_family_condition) + KU * finite_family_index_3 ^ N < 1 := by
    calc (q : ℝ≥0∞) * N * (h_loc_23616 * differential_height_family_condition) + KU * finite_family_index_3 ^ N ≤
          ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
          add_le_add h_loc_10654 h_le_3155
      _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  have h_ne_zero_913 : ennreal_weight_bound p m θ 1 ^ N ≠ 0 := pow_ne_zero _ first_period_eq
  have h_ne_16 : ennreal_weight_bound p m θ 1 ^ N ≠ ⊤ := ENNReal.pow_ne_top_iff.2 (.inl h_loc_6215)
  have hlt := ENNReal.mul_lt_mul_right h_ne_zero_913 h_ne_16 h_loc_16179
  have heq : (q : ℝ≥0∞) * (N * (h_loc_23616 * differential_height_family_condition * ennreal_weight_bound p m θ 1 ^ N)) + KU * finite_family_index_3 ^ N * ennreal_weight_bound p m
      θ 1 ^ N =
      ((q : ℝ≥0∞) * N * (h_loc_23616 * differential_height_family_condition) + KU * finite_family_index_3 ^ N) * ennreal_weight_bound p m θ 1 ^ N := by ring
  rw [mul_one, mul_comm (ennreal_weight_bound p m θ 1 ^ N), ← heq] at hlt
  exact absurd (lt_of_le_of_lt hsplit hlt) (lt_irrefl _)

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
