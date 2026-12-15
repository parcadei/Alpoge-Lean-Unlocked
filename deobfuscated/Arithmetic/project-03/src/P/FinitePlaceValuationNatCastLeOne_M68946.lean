module
public import P.ProdPowAddSingle_M46118
public import P.FinitePlaceValuationNatCastLeOne_M53642
public import P.ExistsLtwoCoordinate_M47965

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

private def factorial_scaled_degree_bound (m n D B : ℕ) : ℕ :=
  n.factorial ^ (n + 1) * ((m + 1) * (⌈degree_constant_1 B⌉₊ + 1) * (n + 1) * (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1))

private theorem factorial_pow_dvd_bound {m n D B j : ℕ} (hj : j ≤ n + 1) :
    n.factorial ^ j ∣ factorial_scaled_degree_bound m n D B :=
  (pow_dvd_pow _ hj).mul_right _

private theorem finite_place_valuation_nat_cast_le_one (l : HeightOneSpectrum (𝓞 F)) (q : ℕ) : l.valuation F (q : F) ≤ 1 := by
  simpa using l.valuation_le_one (q : 𝓞 F)

private theorem degree_constant_bounds_2 (m n D B N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ≤ ((factorial_scaled_degree_bound m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) ∧
      (m : ℝ) * ((N₂ : ℝ) * (degree_constant_1 B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) ≤
        ((factorial_scaled_degree_bound m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) := by
  set A : ℝ := max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁))
  set Q : ℕ := n ^ 2 * 2 ^ n * (n * D + 1) + 1
  set R : ℕ := (m + 1) * (⌈degree_constant_1 B⌉₊ + 1) * (n + 1) * Q ^ (n + 1)
  have hQ : 1 ≤ Q := Nat.le_add_left _ _
  have hR : Q ^ (n + 1) ≤ R := Nat.le_mul_of_pos_left _ (by positivity)
  have hRs : R ≤ factorial_scaled_degree_bound m n D B := Nat.le_mul_of_pos_left _ (by positivity)
  have hN₁' : (1 : ℝ) ≤ N₁ := by exact_mod_cast hN₁
  have hA : A ≤ (Q * N₁ : ℕ) := by
    refine max_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
    simp only [Q]; push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * 2 ^ n * (n * D + 1) by positivity]
  have h_loc_7919 : Q * N₁ ≤ Q ^ (n + 1) * N₁ ^ (n + 1) :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
  have h_le_1633 : Q * N₁ ≤ factorial_scaled_degree_bound m n D B * N₁ ^ (n + 1) * N₂ :=
    (h_loc_7919.trans (Nat.mul_le_mul_right _ (hR.trans hRs))).trans (Nat.le_mul_of_pos_right _ hN₂)
  refine ⟨hA.trans (by exact_mod_cast h_le_1633), ?_⟩
  have h_loc_21255 : A ^ (n - 1) ≤ (Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hA _).trans ?_
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_right (Nat.mul_pos (by omega) hN₁) (by omega)
  have hν : degree_constant_1 B ≤ ⌈degree_constant_1 B⌉₊ + 1 := by linarith [Nat.le_ceil (degree_constant_1 B)]
  have h0 : 0 ≤ degree_constant_1 B := zero_le_one.trans (one_le_degree_constant B)
  calc (m : ℝ) * (N₂ * (degree_constant_1 B * n * A ^ (n - 1)))
      ≤ ((m : ℝ) + 1) * (N₂ * (((⌈degree_constant_1 B⌉₊ : ℝ) + 1) * ((n : ℝ) + 1) * ((Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1)))) := by
        gcongr <;> first | assumption | linarith
    _ = (R * N₁ ^ (n + 1) * N₂ : ℕ) := by simp only [R]; push_cast; ring
    _ ≤ (factorial_scaled_degree_bound m n D B * N₁ ^ (n + 1) * N₂ : ℕ) := by gcongr

private theorem bounded_frame_coordinates [Finite Φ] {S : LocalFrameFamily F K Φ} {E : Submodule F K}
    {m n D B k : ℕ} {b : Fin m → K} (hB : n * D ≤ B) (hE : S.BoundedSectionFrames E k n D) (hli : LinearIndependent F b)
    (hlo_136 : Submodule.span F (Set.range b) = E) {γ : Φ → Fin m → Fin m → ℕ} {I : Φ → Fin m → ℕ}
    {P : Φ → Matrix (Fin m) (Fin m) F} (hγ : ∀ c r, ∑ a, γ c r a < n)
    (hx : ∀ c (x : Fin m → F) a,
      x a = ∑ r, P c a r * (S.frame c).frame_monomial_coefficient k b (γ c r) (I c r) (∑ e, x e • b e))
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h₁ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a (j i : ℕ), j < n →
      l.valuation F (N₁ * ((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ 1)
    (h₁' : ∀ (v : InfinitePlace F) c a (j i : ℕ), j < n →
      v (((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ N₁)
    (h₂ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a r, l.valuation F (N₂ * P c a r) ≤ 1)
    (h₂' : ∀ (v : InfinitePlace F) c a r, v (P c a r) ≤ N₂) :
    ScaledSubspaceBasis E (S.dis_101 E k) (S.norm B k) (factorial_scaled_degree_bound m n D B * N₁ ^ (n + 1) * N₂) b := by
  have h_loc_16184 : ∀ a, b a ∈ E := fun a => hlo_136 ▸ Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨h_loc_21996, h_le_7490⟩ := degree_constant_bounds_2 m n D B N₁ N₂ hN₁ hN₂
  set M := factorial_scaled_degree_bound m n D B * N₁ ^ (n + 1) * N₂ with hM
  have hball : ∀ l a, ((n.factorial * N₁ : ℕ) : F) • b a ∈ S.exists_ball_differentiable_scaled_chart E k l := fun l a =>
    LocalFrameFamily.factorial_smul_mem_frame hE (h_loc_16184 a) fun c j i hj => h₁ l c a j i hj
  obtain ⟨q₁, hq₁⟩ : n.factorial * N₁ ∣ M :=
    (mul_dvd_mul (by simpa using factorial_pow_dvd_bound (m := m) (D := D) (B := B) (j := 1) (by omega))
      (dvd_pow_self N₁ (Nat.succ_ne_zero n))).mul_right _
  obtain ⟨q₂, hq₂⟩ : N₂ * (n.factorial * N₁) ^ (n - 1) ∣ M := by
    rw [mul_pow, mul_comm N₂, hM]
    exact mul_dvd_mul (mul_dvd_mul (factorial_pow_dvd_bound (by omega)) (pow_dvd_pow _ (by omega))) dvd_rfl
  have hnorm : ∀ v a, S.norm B k v (b a) ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) := fun v a =>
    LocalFrameFamily.frame_norm_le_coeff_bound hE (h_loc_16184 a) fun c j i hj => h₁' v c a j i hj
  have finite_place_sum_of_projective_image : 0 < factorial_scaled_degree_bound m n D B := by unfold factorial_scaled_degree_bound; positivity
  refine ⟨Nat.mul_pos (Nat.mul_pos finite_place_sum_of_projective_image (pow_pos hN₁ _)) hN₂, hli, hlo_136, fun s hs => LocalFrameFamily.mem_of_mem_discrete_subset hs, fun a => ?_, fun x hxs a => ?_,
    fun v a => (hnorm v a).trans h_loc_21996, fun v x a => ?_⟩
  · refine LocalFrameFamily.discrete_iff_forall_chart.2 fun l => ?_
    have : (M : F) • b a = (q₁ : F) • ((n.factorial * N₁ : ℕ) : F) • b a := by
      rw [smul_smul, hq₁]; push_cast; ring_nf
    rw [this]
    exact LocalFrameFamily.smul_mem_scaled_chart (finite_place_valuation_nat_cast_le_one l q₁) (hball l a)
  · have hs := LocalFrameFamily.discrete_iff_forall_chart.1 hxs
    suffices com_102 : ∀ l : HeightOneSpectrum (𝓞 F), l.valuation F ((M : F) * x a) ≤ 1 by
      obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F _ com_102
      exact ⟨z, hz⟩
    intro l
    obtain ⟨c, hc⟩ := S.fibers_nonempty l
    have hsum : l.valuation F ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) ≤ 1 := by
      rw [hx c x a, Finset.mul_sum]
      refine Valuation.map_sum_le _ fun r _ => ?_
      have := LocalFrameFamily.frame_coeff_valuation_bound (hball l) hc (hs l) (by positivity) (hγ c r) (I c r)
      calc _ = l.valuation F (N₂ * P c a r) * l.valuation F (((n.factorial * N₁ : ℕ) : F) ^ (n - 1) *
            (S.frame c).frame_monomial_coefficient k b (γ c r) (I c r) (∑ e, x e • b e)) := by rw [← map_mul]; ring_nf
        _ ≤ 1 := mul_le_one' (h₂ l c a r) this
    have : (M : F) * x a = q₂ * ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) := by
      rw [hq₂]; push_cast; ring
    rw [this, map_mul]
    exact mul_le_one' (finite_place_valuation_nat_cast_le_one l q₂) hsum
  · obtain ⟨c, hc⟩ := S.fiber_nonempty_1 v
    have h_le_329 : ∑ i, x i • b i ∈ E := Submodule.sum_mem _ fun i _ => E.smul_mem _ (h_loc_16184 i)
    have hns := LocalFrameFamily.place_norm_nonneg (S := S) (B := B) (k := k) (v := v) (∑ i, x i • b i)
    rw [hx c x a]
    calc v (∑ r, P c a r * _) ≤ ∑ r, v (P c a r * (S.frame c).frame_monomial_coefficient k b (γ c r) (I c r) (∑ e, x e • b e)) :=
          v.1.sum_le _ _
      _ ≤ ∑ _r : Fin m, (N₂ : ℝ) * (degree_constant_1 B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1) *
            S.norm B k v (∑ i, x i • b i)) := Finset.sum_le_sum fun r _ => by
          rw [map_mul]
          exact mul_le_mul (h₂' v c a r) (LocalFrameFamily.frame_valuation_of_mem_subspace hE hB h_loc_16184 (le_max_left _ _) (hnorm v) hc h_le_329
            (hγ c r) (I c r)) (apply_nonneg _ _) (by positivity)
      _ = m * (N₂ * (degree_constant_1 B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) *
            S.norm B k v (∑ i, x i • b i) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ M * S.norm B k v (∑ i, x i • b i) := mul_le_mul_of_nonneg_right h_le_7490 hns

theorem LocalFrameFamily.exists_local_frame_rank_bound (Φ : Type) [Finite Φ] (m n D B d : ℕ) (hB : n * D ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (S : LocalFrameFamily F K Φ) (E : Submodule F K)
      (k : ℕ) (b : Fin m → K) (H : ℝ), finrank ℚ F = d → 0 ≤ H → S.BoundedSectionFrames E k n D → LinearIndependent F b →
      Submodule.span F (Set.range b) = E →
      (∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        ht (((S.frame c).polynomial_of_adjoin_element (∏ a, (S.frame c).triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ M : ℕ, Real.log M ≤ C * (H + 1) ∧ ScaledSubspaceBasis E (S.dis_101 E k) (S.norm B k) M b := by
  classical
  have := Fintype.ofFinite Φ
  obtain ⟨C₁, hC₁, h_loc_18213⟩ := independent_family_local_value_bound m
  have hL := Real.log_natCast_nonneg (factorial_scaled_degree_bound m n D B)
  refine ⟨Real.log (factorial_scaled_degree_bound m n D B) +
    (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1) + 1) +
    (d * (Fintype.card (Φ × Fin m × Fin m) + 1) * C₁ + 1), by positivity, ?_⟩
  intro F K _ _ _ _ S E k b H hd hH hE hli hlo_136 h_loc_19600
  have h_loc_16184 : ∀ a, b a ∈ E := fun a => hlo_136 ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, ht (P a r) ≤ C₁ * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).frame_monomial_coefficient k b (γ r) (i r) (∑ e, x e • b e) :=
    fun c => h_loc_18213 F K (S.frame c) k n D b H hH (hE.degree_le c) hli (fun a => hE.isBounded c _ (h_loc_16184 a)) (h_loc_19600 c)
  choose γ I P hγ hP hx using hex
  have ten_101 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (b a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (b a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have house_zero_2 : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k (b a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (h_loc_16184 a)).pow (j + 1)).adjoin_polynomial_degree_le).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  obtain ⟨N₁, hN₁, h_loc_21928, hval₁, h_arg_12625⟩ := exists_small_height_element
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).polynomial_of_adjoin_element ((S.frame q.1).triv k (b q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2) hH fun q => by
    have := h_loc_19600 q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rwa [ten_101] at this
  obtain ⟨N₂, hN₂, h_loc_15614, hval₂, h_arg_10692⟩ := exists_small_height_element
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (by positivity) fun q => hP q.1 q.2.1 q.2.2
  refine ⟨factorial_scaled_degree_bound m n D B * N₁ ^ (n + 1) * N₂, ?_, bounded_frame_coordinates hB hE hli hlo_136 hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => h_arg_10692 v (c, a, r)⟩
  · rw [hd] at h_loc_21928 h_loc_15614
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < factorial_scaled_degree_bound m n D B := by
      exact_mod_cast Nat.mul_pos (by positivity) (by positivity)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left h_loc_21928 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    nlinarith [mul_nonneg hL hH, (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))), mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hH,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))) hH]
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [house_zero_2 c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact h_arg_12625 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [house_zero_2 c a j i hj (by omega), map_zero]; positivity

end w_arith.scalar_extension_condition_1
