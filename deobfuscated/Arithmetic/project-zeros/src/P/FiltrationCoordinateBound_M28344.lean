module

public import P.MapRationalBinaryMonomialRow_M15869
public import P.LiftMatrixTupleSubspace_M57892
public import P.DropUnimodularTupleSubspace_M86766
public import P.UnimodularTupleSubspaceNegEqTop_M15813
public import P.CompactChartDensityGluing_M52287
public import P.SublatticeInjectiveMatrixBound_M48806
public import P.SubmoduleValueEqLimit_M04575

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

theorem filtration_coordinate_bound {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (hk : 1 ≤ k) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1))
    {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit} (hW : WeightedLatticeFiltration E s W) {m : ℕ}
    (hm : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (m * s v)) :
    d.D (E.exi_113 (0, 1)) ≤ ∑ v, d.D (E.z v) + 60 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
      80 * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) := by
  classical
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have h_le_8156 : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.exi_113 (0, 1) with hF
  have arithmetic_parameter_bound_3 : A.type_a_weight_parity_condition F := fiber_weight_parity E
  have h_loc_19442 : weighted_atlas_transform.is_bounded_integral_filtration F (m * sg) := fiber_integral_filtration_bound E h₀ hm
  set g : ℤ → ℝ := fun j => d.deg (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => d.deg (unimodular_tuple_subspace E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => d.deg (unimodular_tuple_subspace E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with int_109
  set w : ℤ → ℝ := fun j => Fin_101.eta_100 (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set h_loc_12535 := Real.log (24 * (sg : ℝ)) with h_le_8355
  have h_loc_10960 : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := degree_tuple_subspace_bound d E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - 12 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - 36 * sg * h_loc_12535 ≤
      a (n + 1) := fun n => tuple_statistic_sum_bound d hk E h₀ hW n
  have hD : d.D F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := degree_eq_neg_sum_steps d arithmetic_parameter_bound_3 h_loc_19442
  have h_loc_781 : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      intro t
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, sum_equiv_pairs, sum_range_add_eq_sum_ico, int_ioc_eq_ico_succ]
    symm
    apply sum_ico_eq_of_support
    · push_cast; nlinarith
    · push_cast; nlinarith
    · intro x hx
      exact degree_step_eq_zero_outside d h_loc_19442 x (by push_cast at hx ⊢; omega)
  have h_mem_612 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, d.D (E.z v) := by
    simp only [int_109]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [degree_eq_neg_sum_steps d (E.fin v) (hm v), neg_neg]
    set subspace_discrepancy : ℤ → ℝ := fun x => d.deg ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        d.deg ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), subspace_discrepancy (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => subspace_discrepancy (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ => hrefl t, sum_equiv_pairs, sum_range_add_eq_sum_ico, int_ioc_eq_ico_succ]
    symm
    apply sum_ico_eq_of_support
    · push_cast; omega
    · push_cast; nlinarith [hW.pos v]
    · intro x hx
      exact degree_step_eq_zero_outside d (hm v) x (by push_cast at hx ⊢; omega)
  have h_mem_1115 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ => a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ => b (-(m : ℤ) + t))]
    have e1 : ∀ t : ℕ, a (-(m : ℤ) + (t + 1 : ℕ)) = a (-(m : ℤ) + t + 1) := by
      intro t; congr 1; push_cast; ring
    have e2 : b (-(m : ℤ) + ((2 * m + 3 : ℕ) : ℤ)) = b ((m + 3 : ℕ) : ℤ) := by congr 1; push_cast; ring
    simp only [e1, e2, Nat.cast_zero, add_zero]
    ring
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [unimodular_tuple_subspace_neg_eq_top E hm, d.degree_top_1]
  have analytic_polynomial_condition_of_special_linear : b ((m + 3 : ℕ) : ℤ) ≤ 0 := d.nonpos _ (tuple_subspace_generated E s _ _)
  have h_mem_1877 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * c1 ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← h_loc_781]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := h_loc_10960 (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have h_mem_282 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (36 * sg * h_loc_12535) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        12 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - 36 * sg * h_loc_12535 ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have h_mem_1588 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h := sum_sub_shift_le_five w (fun j => Fin_101.subspace_measure_nonneg_1 _) (fun j => ?_) (-(m : ℤ) - 3) (2 * m + 3)
    · calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
            apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
        _ ≤ 5 := h
    · calc w j ≤ Fin_101.eta_100 (⊤ : A.M.Sub Unit) := Fin_101.ratio_multiplier_mono le_top
        _ = 1 := by rw [MatrixMeasures.rank_top_eq_card A Unit]; simp
  have hL2 : 0 ≤ L2 := by
    rcases Nat.eq_zero_or_pos E.H with h | h
    · simp [hL2, h]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ E.H := by exact_mod_cast h
      linarith
  have h_le_8355 : 0 ≤ h_loc_12535 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast h_le_8156
    linarith
  have hc1 : c1 ≤ 4 * sg * h_loc_12535 := clog_mul_log_le h_le_8156
  have h_le_1429 : 0 ≤ (sg : ℝ) * h_loc_12535 := mul_nonneg (Nat.cast_nonneg _) h_le_8355
  have h_loc_10248 : ((2 * m + 4 : ℕ) : ℝ) * c1 ≤ ((2 * m + 4 : ℕ) : ℝ) * (4 * sg * h_loc_12535) :=
    mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg _)
  have h_loc_21190 : 12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ 12 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left h_mem_1588 (by positivity)
  rw [hD]
  push_cast at h_loc_10248 h_mem_1877 h_mem_282 ⊢
  nlinarith [h_mem_1877, h_mem_282, h_mem_1115, ha0, analytic_polynomial_condition_of_special_linear, h_mem_612, h_loc_10248, h_loc_21190, h_le_1429]

end com_125
