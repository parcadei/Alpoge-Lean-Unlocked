import P.CoreHypotheses_M83913
import P.ExistsEventualResidueBound_M79773

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.multivariate_abs_estimate.PolynomialIndependence_1
open w_arith.PolynomialLinearAlgebra_1.Genus_1
open w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.multivariate_abs_estimate.PolynomialSubspace

variable {K : Type} [Field K]

theorem laurent_order_and_leading_coeff {k : ℕ} {x : K⸨X⸩} (hx : laurent_series_condition k x) :
    x ≠ 0 ∧ x.order = -(k : ℤ) ∧ x.leadingCoeff = 1 := by
  have h1 : x.coeff (-(k : ℤ)) ≠ 0 := by rw [hx.1]; exact one_ne_zero
  have eva_108 : x ≠ 0 := by rintro rfl; simp at h1
  have ho := order_and_leading_coeff hx.2 h1
  exact ⟨eva_108, ho, by rw [HahnSeries.leadingCoeff_eq, ho, hx.1]⟩

theorem laurent_condition_of_order_leading_coeff_1 {k : ℕ} {x : K⸨X⸩} (ho : x.order = -(k : ℤ))
    (hl : x.leadingCoeff = 1) : laurent_series_condition k x :=
  ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl],
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩

theorem laurent_series_condition_mul {p q : ℕ} {x z : K⸨X⸩} (hx : laurent_series_condition p x) (hz : laurent_series_condition q z) :
    laurent_series_condition (p + q) (x * z) := by
  obtain ⟨hx0, hxo, hxl⟩ := laurent_order_and_leading_coeff hx
  obtain ⟨h_loc_8439, h_ne_208, h_le_1280⟩ := laurent_order_and_leading_coeff hz
  apply laurent_condition_of_order_leading_coeff_1
  · rw [HahnSeries.order_mul hx0 h_loc_8439, hxo, h_ne_208]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, h_le_1280, one_mul]

theorem laurent_series_condition_pow {a : ℕ} {y : K⸨X⸩} (hy : laurent_series_condition a y) (i : ℕ) :
    laurent_series_condition (a * i) (y ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, mul_zero]
    apply laurent_condition_of_order_leading_coeff_1
    · simp
    · simp
  | succ i ih =>
    rw [pow_succ, mul_add, mul_one]
    exact laurent_series_condition_mul ih hy

theorem coeff_aeval_of_total_degree_le {a : ℕ} (ha : 0 < a) {y : K⸨X⸩} (hy : laurent_series_condition a y) (P : K[X]) :
    (∀ n < -((a * P.natDegree : ℕ) : ℤ), (aeval y P).coeff n = 0) ∧
      (aeval y P).coeff (-((a * P.natDegree : ℕ) : ℤ)) = P.leadingCoeff := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [HahnSeries.coeff_sum, Algebra.smul_def, algebra_map_eq_single_zero_3,
    HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul]
  constructor
  · intro n hn
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : a * i ≤ a * P.natDegree :=
      Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hle' : ((a * i : ℕ) : ℤ) ≤ ((a * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hle
    rw [(laurent_series_condition_pow hy i).2 n (by linarith), mul_zero]
  · rw [Finset.sum_eq_single P.natDegree]
    · rw [(laurent_series_condition_pow hy _).1, mul_one]; rfl
    · intro i hi eva_108
      have hlt : a * i < a * P.natDegree := Nat.mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) eva_108) ha
      have hlt' : ((a * i : ℕ) : ℤ) < ((a * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [(laurent_series_condition_pow hy i).2 _ (by linarith), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem eq_zero_of_sum_eq_zero_distinct_orders {ι : Type} (s : Finset ι)
    (z : ι → K⸨X⸩)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, z i ≠ 0 → z j ≠ 0 → (z i).order = (z j).order → i = j)
    (hsum : ∑ i ∈ s, z i = 0) : ∀ i ∈ s, z i = 0 := by
  by_contra hcon
  push Not at hcon
  have ht : (s.filter (fun i => z i ≠ 0)).Nonempty := by
    obtain ⟨i, hi, hz⟩ := hcon
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hz⟩⟩
  obtain ⟨i₀, hi₀, stable_subspace_of_commuting_span⟩ := (s.filter (fun i => z i ≠ 0)).exists_min_image (fun i => (z i).order) ht
  rw [Finset.mem_filter] at hi₀
  have hc := congrArg (fun x : K⸨X⸩ => x.coeff (z i₀).order) hsum
  simp only [HahnSeries.coeff_sum] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · exact (mt HahnSeries.coeff_order_eq_zero.mp hi₀.2) (by simpa using hc)
  · intro j hj hji
    by_cases h_loc_114 : z j = 0
    · simp [h_loc_114]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      refine lt_of_le_of_ne (stable_subspace_of_commuting_span j (Finset.mem_filter.2 ⟨hj, h_loc_114⟩)) ?_
      intro heq
      exact hji (hinj j hj i₀ hi₀.1 h_loc_114 hi₀.2 heq.symm)
  · intro h
    exact absurd hi₀.1 h

theorem finite_over_adjoin_and_finrank_bound {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {M : ℕ} (h_loc_15676 : ∀ k, k ∉ pole_orders A → k ≤ M) {a : ℕ} (y : A) (hy : laurent_series_condition a y.1)
    (ha : 0 < a) : Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a := by
  choose! E hE using exists_pole_order_witness A
  have hex : ∀ r : Fin a, ∃ k, k ∈ pole_orders A ∧ k % a = r := by
    intro r
    refine ⟨r + a * (M + 1), ?_, ?_⟩
    · by_contra hk
      have h1 := h_loc_15676 _ hk
      have h2 : M + 1 ≤ a * (M + 1) := Nat.le_mul_of_pos_left _ ha
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  let h : Fin a → ℕ := fun r => Nat.find (hex r)
  have hmem : ∀ r, h r ∈ pole_orders A := fun r => (Nat.find_spec (hex r)).1
  have orbit_height : ∀ r, h r % a = r := fun r => (Nat.find_spec (hex r)).2
  have hle : ∀ (r : Fin a) k, k ∈ pole_orders A → k % a = r → h r ≤ k :=
    fun r k hk h_le_3296 => Nat.find_min' (hex r) ⟨hk, h_le_3296⟩
  have h_monic_17 : ∀ r, laurent_series_condition (h r) (E (h r)) := fun r => ⟨(hE _ (hmem r)).2.2.1, (hE _ (hmem r)).2.1⟩
  let b : Fin a → A := fun r => ⟨E (h r), (hE _ (hmem r)).1⟩
  set R : Subalgebra K A := Algebra.adjoin K {y} with hR
  have exists_mvpolynomial_of_bivariate : ∀ p : R, ∃ Q : K[X], ((p : A) : K⸨X⸩) = aeval y.1 Q := by
    intro p
    have hp : (p : A) ∈ (aeval (R := K) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact p.2
    obtain ⟨Q, hQ⟩ := hp
    refine ⟨Q, ?_⟩
    rw [← hQ]
    exact (Polynomial.aeval_algHom_apply A.val y Q).symm
  have hli : LinearIndependent R b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ r, ((c r : A) : K⸨X⸩) * E (h r) = 0 := by
      have := congrArg (fun v : A => (v : K⸨X⸩)) hc
      simpa [Subalgebra.smul_def] using this
    have horder : ∀ r, ((c r : A) : K⸨X⸩) * E (h r) ≠ 0 →
        ∃ d : ℕ, (((c r : A) : K⸨X⸩) * E (h r)).order = -((a * d + h r : ℕ) : ℤ) := by
      intro r hr
      obtain ⟨Q, hQ⟩ := exists_mvpolynomial_of_bivariate (c r)
      have hc0 : ((c r : A) : K⸨X⸩) ≠ 0 := left_ne_zero_of_mul hr
      have h_ne_zero_368 : Q ≠ 0 := by rintro rfl; simp [hQ] at hc0
      obtain ⟨hei_109, hlead⟩ := coeff_aeval_of_total_degree_le ha hy Q
      have co_mul_vec_eq_map_of_real_mul_vec : ((c r : A) : K⸨X⸩).order = -((a * Q.natDegree : ℕ) : ℤ) := by
        rw [hQ]
        refine order_and_leading_coeff hei_109 ?_
        rw [hlead]; exact Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_368
      obtain ⟨h_loc_1940, h_loc_22671, -⟩ := laurent_order_and_leading_coeff (h_monic_17 r)
      refine ⟨Q.natDegree, ?_⟩
      rw [HahnSeries.order_mul hc0 h_loc_1940, co_mul_vec_eq_map_of_real_mul_vec, h_loc_22671]
      push_cast; ring
    have house_zero_2 := eq_zero_of_sum_eq_zero_distinct_orders Finset.univ
      (fun r => ((c r : A) : K⸨X⸩) * E (h r)) (by
        intro r _ r' _ hr hr' heq
        obtain ⟨d, hd⟩ := horder r hr
        obtain ⟨d', hd'⟩ := horder r' hr'
        rw [hd, hd'] at heq
        have heq' : h r + a * d = h r' + a * d' := by
          have : ((a * d + h r : ℕ) : ℤ) = ((a * d' + h r' : ℕ) : ℤ) := by linarith
          have := Int.ofNat.inj this
          omega
        have := congrArg (· % a) heq'
        simp only [Nat.add_mul_mod_self_left, orbit_height] at this
        exact Fin.ext this) hc' i (Finset.mem_univ _)
    obtain ⟨h_loc_1940, -, -⟩ := laurent_order_and_leading_coeff (h_monic_17 i)
    have h0 : ((c i : A) : K⸨X⸩) = 0 := (mul_eq_zero.mp house_zero_2).resolve_right h_loc_1940
    exact Subtype.ext (Subtype.ext h0)
  have yR : y ∈ R := Algebra.self_mem_adjoin_singleton K y
  have hlead : ∀ N ∈ pole_orders A, ∃ u ∈ Submodule.span R (Set.range b), laurent_series_condition N (u : K⸨X⸩) := by
    intro N hN
    set r : Fin a := ⟨N % a, Nat.mod_lt _ ha⟩
    have hrN : h r ≤ N := hle r N hN rfl
    have hdvd : a ∣ N - h r := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [orbit_height]))
    set m := (N - h r) / a
    have hm : a * m = N - h r := Nat.mul_div_cancel' hdvd
    refine ⟨(⟨y, yR⟩ : R) ^ m • b r, Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩), ?_⟩
    have hmul := laurent_series_condition_mul (laurent_series_condition_pow hy m) (h_monic_17 r)
    rw [hm, Nat.sub_add_cancel hrN] at hmul
    simpa [Subalgebra.smul_def] using hmul
  have exists_square_parameter_configuration : ∀ N : ℕ, ∀ v : A, (∀ n : ℤ, n < 1 - (N : ℤ) → (v : K⸨X⸩).coeff n = 0) →
      v ∈ Submodule.span R (Set.range b) := by
    intro N
    induction N with
    | zero =>
      intro v wed_100
      have : (v : K⸨X⸩) = 0 := eq_zero_of_pole_coeff_zero hA v.2 0
        (fun n hn => wed_100 n (by omega)) (fun i hi _ => wed_100 _ (by omega))
      rw [show v = 0 from Subtype.ext this]
      exact Submodule.zero_mem _
    | succ N ih =>
      intro v wed_100
      by_cases hN : N ∈ pole_orders A
      · obtain ⟨u, hu, hum⟩ := hlead N hN
        set c := (v : K⸨X⸩).coeff (-(N : ℤ))
        have hw : v - c • u ∈ Submodule.span R (Set.range b) := by
          apply ih
          intro n hn
          have hcoe : ((v - c • u : A) : K⸨X⸩).coeff n =
              (v : K⸨X⸩).coeff n - c * (u : K⸨X⸩).coeff n := by
            simp [Algebra.smul_def, algebra_map_eq_single_zero_3, HahnSeries.single_zero_mul_eq_smul]
          rw [hcoe]
          rcases lt_or_eq_of_le (show n ≤ -(N : ℤ) by omega) with hlt | heq
          · rw [wed_100 n (by push_cast; omega), hum.2 n hlt, mul_zero, sub_zero]
          · rw [heq, hum.1, mul_one, sub_self]
        have := Submodule.add_mem _ hw (Submodule.smul_of_tower_mem _ c hu)
        simpa using this
      · apply ih
        intro n hn
        rcases lt_or_eq_of_le (show n ≤ -(N : ℤ) by omega) with hlt | heq
        · exact wed_100 n (by push_cast; omega)
        · subst heq
          by_contra eva_108
          exact hN ⟨v, v.2, order_and_leading_coeff (fun n hn => wed_100 n (by push_cast; omega)) eva_108⟩
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span R (Set.range b) := by
    intro v _
    obtain ⟨N, hN⟩ := exists_lower_coeff_cutoff hA v.2
    exact exists_square_parameter_configuration (N + 1) v (fun n hn => hN n (by push_cast at hn; omega))
  let basis := Module.Basis.mk hli commuting_matrix_polynomial_relation
  exact ⟨Module.Finite.of_basis basis, by rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.multivariate_abs_estimate.PolynomialIndependence_1
