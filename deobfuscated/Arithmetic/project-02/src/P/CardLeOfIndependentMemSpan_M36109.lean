import P.CoreHypotheses_M83913
import P.ExistsEventualResidueBound_M79773
import P.LaurentSeriesConditionPow_M27850

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open w_arith.PolynomialLinearAlgebra_1.Genus_1 w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.multivariate_abs_estimate.PolynomialSubspace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.multivariate_abs_estimate.PolynomialIndependence_1

variable {K : Type} [Field K]

private theorem ring_mem_span_of_mul_closed {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {v : K⸨X⸩}
    (wed_100 : v ∈ C.ring) : v ∈ Submodule.span K (Set.range C.f) := by
  have hleft : ∀ i y, y ∈ Submodule.span K (Set.range C.f) →
      C.f i * y ∈ Submodule.span K (Set.range C.f) := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hC.mul i j
    | zero => simp
    | add z w _ _ hz hw =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [laurent_series_smul_eq_mul, mul_left_comm, ← laurent_series_smul_eq_mul]
      exact Submodule.smul_mem _ a hz
  have hmul : ∀ x y, x ∈ Submodule.span K (Set.range C.f) → y ∈ Submodule.span K (Set.range C.f) →
      x * y ∈ Submodule.span K (Set.range C.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hleft i y hy
    | zero => simp
    | add z w _ _ hz hw =>
      rw [add_mul]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [laurent_series_smul_eq_mul, mul_assoc, ← laurent_series_smul_eq_mul]
      exact Submodule.smul_mem _ a hz
  have bounded_field_representation_one : (1 : K⸨X⸩) ∈ Submodule.span K (Set.range C.f) :=
    Submodule.subset_span ⟨0, hC.one⟩
  induction wed_100 using Algebra.adjoin_induction with
  | mem z hz => exact Submodule.subset_span hz
  | algebraMap r =>
    rw [← mul_one (algebraMap K K⸨X⸩ r), ← laurent_series_smul_eq_mul]
    exact Submodule.smul_mem _ r bounded_field_representation_one
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | mul z w _ _ hz hw => exact hmul z w hz hw

private theorem exists_finset_gap_basis_expansion {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {v : K⸨X⸩}
    (wed_100 : v ∈ Submodule.span K (Set.range C.f)) :
    ∃ F : Finset ℕ, v = ∑ l ∈ F, v.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp wed_100
  have hcoeff : ∀ l ∉ C.card_mul_error_le, v.coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.exists_optimal_coeff_minor l hl l hl]
      simp
    · intro i _ intermediate_valuation_condition_holds_2
      by_cases hi : i ∈ C.card_mul_error_le
      · rw [hC.zero i hi]
        simp
      · rw [hC.exists_optimal_coeff_minor i hi l hl]
        simp [Ne.symm intermediate_valuation_condition_holds_2]
    · intro hl'
      rw [Finsupp.notMem_support_iff.mp hl', zero_mul]
  refine ⟨c.support, ?_⟩
  conv_lhs => rw [← hc]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.card_mul_error_le
  · rw [hC.zero i hi, smul_zero, smul_zero]
  · rw [hcoeff i hi]

private theorem order_nonpos_of_mem_ring {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {v : K⸨X⸩}
    (wed_100 : v ∈ C.ring) : v.order ≤ 0 := by
  obtain ⟨F, hF⟩ := exists_finset_gap_basis_expansion hC (ring_mem_span_of_mul_closed hC wed_100)
  by_contra h_lt_1150
  have hpos := not_le.mp h_lt_1150
  have hz : ∀ l : ℕ, v.coeff (-(l : ℤ)) = 0 := fun l =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have height_cons_one_le_sum : v = 0 := by
    rw [hF]
    simp [hz]
  rw [height_cons_one_le_sum, HahnSeries.order_zero] at hpos
  exact lt_irrefl _ hpos

private theorem gap_basis_coeff_eq_zero_below {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {l N : ℕ}
    (hl : l ≤ N) (hN : 2 * g ≤ N) : ∀ n < -(N : ℤ), (C.f l).coeff n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hlg : l ∈ C.card_mul_error_le
  · rw [hC.zero l hlg]
    simp
  · have hm : m ∉ C.card_mul_error_le := fun hm => by
      have := (hC.range m hm).2
      omega
    rw [hC.exists_optimal_coeff_minor l hlg m hm]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega

private theorem gap_basis_truncated_span {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {v : K⸨X⸩}
    (wed_100 : v ∈ C.ring) {N : ℕ} (hei_109 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v ∈ Submodule.span K
      (↑(((Finset.range (N + 1)).filter (· ∉ C.card_mul_error_le)).image C.f) : Set K⸨X⸩) := by
  obtain ⟨F, hF⟩ := exists_finset_gap_basis_expansion hC (ring_mem_span_of_mul_closed hC wed_100)
  rw [hF]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l ∈ C.card_mul_error_le
  · rw [hC.zero l hl, smul_zero]
    exact Submodule.zero_mem _
  by_cases h_ne_zero_180 : l ≤ N
  · refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩))))
  · rw [hei_109 _ (by omega), zero_smul]
    exact Submodule.zero_mem _

private theorem linear_independent_of_coeff_delta (s : Finset ℕ) (v : ℕ → K⸨X⸩)
    (wed_100 : ∀ i ∈ s, ∀ j ∈ s, (v j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    LinearIndependent K (fun i : s => v i) := by
  rw [linearIndependent_iff']
  intro t c hsum i hi
  have h := congrArg (fun z : K⸨X⸩ => z.coeff (-(i.1 : ℤ))) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · rw [wed_100 i.1 i.2 i.1 i.2] at h
    simpa using h
  · intro j _ hji
    have eva_108 : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [wed_100 i.1 i.2 j.1 j.2]
    simp [eva_108]
  · intro h'
    exact absurd hi h'

private theorem card_le_of_independent_mem_span (s t : Finset ℕ) (v w : ℕ → K⸨X⸩)
    (hli : LinearIndependent K (fun i : s => v i))
    (commuting_matrix_polynomial_relation : ∀ i ∈ s, v i ∈ Submodule.span K (↑(t.image w) : Set K⸨X⸩)) : s.card ≤ t.card := by
  have h := linearIndependent_le_span_aux' (fun i : s => v i) hli (↑(t.image w) : Set K⸨X⸩)
    (by rintro _ ⟨i, rfl⟩; exact commuting_matrix_polynomial_relation i.1 i.2)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (↑(t.image w) : Set K⸨X⸩) := h
    _ = (t.image w).card := by simp
    _ ≤ t.card := Finset.card_image_le

private theorem card_pole_gaps {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {N : ℕ} (hN : 2 * g ≤ N) :
    ((Finset.range (N + 1)).filter (· ∉ pole_orders A)).card = g := by
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => order_nonpos_of_mem_ring hC (hCA ▸ hf)
  choose! E hE using fun j (hj : j ∈ pole_orders A) => exists_pole_order_witness A j hj
  set P := (Finset.range (N + 1)).filter (· ∈ pole_orders A) with hP
  set Q := (Finset.range (N + 1)).filter (· ∉ C.card_mul_error_le) with hQ
  have hPQ : P.card ≤ Q.card := by
    refine card_le_of_independent_mem_span P Q E C.f ?_ ?_
    · refine linear_independent_of_coeff_delta P E fun i hi j hj => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hij : i = j
      · subst hij
        simpa using (hE i hi').2.2.1
      · simpa [hij] using (hE j hj').2.2.2 i hi' hij
    · intro i hi
      have nonnegative_scale_3 : i < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi' := (Finset.mem_filter.mp hi).2
      refine gap_basis_truncated_span hC (hCA ▸ (hE i hi').1) fun n hn => ?_
      exact (hE i hi').2.1 n (by omega)
  have hQP : Q.card ≤ P.card := by
    refine card_le_of_independent_mem_span Q P C.f E ?_ ?_
    · exact linear_independent_of_coeff_delta Q C.f fun i hi j hj =>
        hC.exists_optimal_coeff_minor j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
    · intro l hl
      have h_ne_zero_180 : l < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hmem : C.f l ∈ A := hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
      rw [gap_basis_expansion_of_coeff_vanishing hA hE hmem N (gap_basis_coeff_eq_zero_below hC (by omega) hN)]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem E hj)
  have h_loc_11985 : (Finset.range (N + 1)).filter (· ∈ C.card_mul_error_le) = C.card_mul_error_le := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    have := (hC.range i hi).2
    omega
  have h_loc_9681 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ C.card_mul_error_le)
  have h_loc_2103 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ pole_orders A)
  rw [h_loc_11985, hC.card] at h_loc_9681
  simp only [Finset.card_range] at h_loc_9681 h_loc_2103
  have hQ' : Q.card = N + 1 - g := by rw [hQ]; omega
  have hP' : P.card = N + 1 - g := by omega
  rw [hP] at hP'
  omega

private theorem gap_le_twice_genus {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {k : ℕ} (hk : k ∉ pole_orders A) : k ≤ 2 * g := by
  by_contra hle
  have hlt : 2 * g < k := Nat.lt_of_not_le hle
  have h_loc_18716 := card_pole_gaps hC hCA (le_refl (2 * g))
  have h_loc_16619 := card_pole_gaps hC hCA hlt.le
  have hsub : (Finset.range (2 * g + 1)).filter (· ∉ pole_orders A) ⊂
      (Finset.range (k + 1)).filter (· ∉ pole_orders A) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hk⟩
      · simp only [Finset.mem_filter, Finset.mem_range, not_and]
        intro h
        exact absurd h (by omega)
    · refine Finset.filter_subset_filter _ fun x hx => ?_
      simp only [Finset.mem_range] at hx ⊢
      omega
  have := Finset.card_lt_card hsub
  omega

private theorem encard_missing_orders_eq_genus {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {A : Subalgebra K K⸨X⸩}
    (hCA : C.ring = A) : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g := by
  have h_loc_4613 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      ↑((Finset.range (2 * g + 1)).filter (· ∉ pole_orders A)) := by
    ext k
    simp only [Finset.coe_filter, Finset.mem_range]
    show (∀ f ∈ A, f.order ≠ -(k : ℤ)) ↔ _
    constructor
    · intro h
      have hk : k ∉ pole_orders A := fun ⟨f, hf, h_inj_122⟩ => h f hf h_inj_122
      exact ⟨Nat.lt_succ_of_le (gap_le_twice_genus hC hCA hk), hk⟩
    · rintro ⟨_, hk⟩ f hf h_inj_122
      exact hk ⟨f, hf, h_inj_122⟩
  rw [h_loc_4613, Set.encard_coe_eq_coe_finsetCard, card_pole_gaps hC hCA (le_refl _)]

theorem polynomial_independence_condition_3 : basis_condition := by
  intro _ K _ g A
  refine ⟨fun hA h_loc_11985 => exists_eventual_residue_bound hA h_loc_11985, fun C hC hCA => ?_⟩
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => order_nonpos_of_mem_ring hC (hCA ▸ hf)
  refine ⟨hA, encard_missing_orders_eq_genus hC hCA, fun a y hy ha => ?_⟩
  exact finite_over_adjoin_and_finrank_bound hA (fun k hk => gap_le_twice_genus hC hCA hk) y hy ha

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
