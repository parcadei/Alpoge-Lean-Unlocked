import P.FinitePolynomialPrinciple_M35734
import P.PrimrecIntNatAbs_M34347

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem natural_polynomial_criterion : skolem_eventual_positivity := by
  rintro h_loc_10044 ⟨analytic_germ_over, h_mem_1729, h_arg_12538⟩ ⟨growth_ideal, W, h_loc_6076, hW, h_loc_11430⟩ ⟨N', hN', h_arg_3205⟩
  have hN : Computable₂ fun k H => max (analytic_germ_over k H) (growth_ideal k H) := Primrec.nat_max.to_comp.comp₂ h_mem_1729 h_loc_6076
  refine ⟨fun k H => max (analytic_germ_over k H) (growth_ideal k H),
    fun k H => max (max (analytic_germ_over k H) (growth_ideal k H) + W k H) (N' (max (analytic_germ_over k H) (growth_ideal k H), k, H)), hN, ?_, ?_⟩
  · have h_loc_14463 : Computable₂ fun k H => N' (max (analytic_germ_over k H) (growth_ideal k H), k, H) :=
      hN'.comp (Computable.pair hN (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂ (Primrec.nat_add.to_comp.comp₂ hN hW) h_loc_14463
  intro k H a u hu r hr s β Q hf hs hT
  by_cases hSt : IsStableClass_1 β Q
  · exact Or.inl fun m hm => h_arg_12538 k H a u hu r hr s β Q hf hSt m (le_trans (le_max_left _ _) hm)
  by_cases h_loc_13903 : IsOscillatingClass_1 β Q
  · refine Or.inr ⟨?_, fun M => ?_⟩
    · obtain ⟨m, hm1, par_101, thr_100⟩ :=
        h_loc_11430 k H a u hu r hr s β Q hf h_loc_13903 (max (analytic_germ_over k H) (growth_ideal k H)) (le_max_right _ _)
      exact ⟨m, hm1, le_trans par_101.le (le_max_left _ _), thr_100⟩
    · obtain ⟨m, hm1, -, thr_100⟩ := h_loc_11430 k H a u hu r hr s β Q hf h_loc_13903 (max M (growth_ideal k H))
        (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, thr_100⟩
  obtain ⟨abv_100, h7⟩ := h_loc_10044 k H a u hu r hr s β Q hf hs hSt h_loc_13903
  have hD : dominantCount_1 β Q = 6 ∧ ¬IsCriticalClass_1 7 β Q := by
    rcases hT with h | h | h | h | h
    · exact absurd h hSt
    · exact absurd h h_loc_13903
    · omega
    · exact absurd h h7
    · exact h
  refine Or.inr ⟨?_, fun M => ?_⟩
  · obtain ⟨m, hm1, par_101, thr_100⟩ :=
      h_arg_3205 (max (analytic_germ_over k H) (growth_ideal k H)) k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, le_trans par_101 (le_max_right _ _), thr_100⟩
  · obtain ⟨m, hm1, -, thr_100⟩ := h_arg_3205 M k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, thr_100⟩

theorem skolem_residue_class_criterion {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {N N' : ℕ → ℕ → ℕ} (hD : ClassDichotomyWith_1 P N N') {a init : List ℤ} (hl : IsRecList_1 a init)
    (hP : ClassesSatisfy_1 P a.length (listRecurrence_1 a init)) {r : ℕ}
    (hr : r < skolemPeriod_1 a.length) :
    (∀ q, N a.length (recurrence_size a init) ≤ q →
        0 ≤ listRecurrence_1 a init (skolemPeriod_1 a.length * q + r)) ∨
      ((∃ q, N a.length (recurrence_size a init) ≤ q ∧ q ≤ N' a.length (recurrence_size a init) ∧
          listRecurrence_1 a init (skolemPeriod_1 a.length * q + r) < 0) ∧
        ∀ M, ∃ q, M ≤ q ∧ listRecurrence_1 a init (skolemPeriod_1 a.length * q + r) < 0) := by
  have hu := skolem_threshold_condition_holds a init hl
  obtain ⟨s, β, Q, hf, -⟩ := finite_polynomial_principle _ _ _ _ hu r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine Or.inl fun q _ => ?_
    have h0 : (listRecurrence_1 a init (skolemPeriod_1 a.length * q + r) : ℂ) = 0 := by
      rw [hf.2.2.2 q]
      simp [expPolySum_1]
    have h_loc_23187 : listRecurrence_1 a init (skolemPeriod_1 a.length * q + r) = 0 := by exact_mod_cast h0
    omega
  · exact hD _ _ _ _ hu r hr s β Q hf hs (hP r hr s β Q hf hs)

theorem finite_polynomial_condition_7 : skolem_positivity_criterion_1 := by
  intro P ⟨N, N', hN, hN', hD⟩
  have hk : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hH : Computable fun p : List ℤ × List ℤ => recurrence_size p.1 p.2 :=
    primrec_list_pair_transform.to_comp
  have hL : Computable fun p : List ℤ × List ℤ => skolemPeriod_1 p.1.length :=
    (skolem_recurrence_condition_holds_1 (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have h_le_2560 : Computable fun p : List ℤ × List ℤ => N p.1.length (recurrence_size p.1 p.2) :=
    hN.comp hk hH
  have h_loc_19282 : Computable fun p : List ℤ × List ℤ => N' p.1.length (recurrence_size p.1 p.2) + 1 :=
    Primrec.nat_add.to_comp.comp (hN'.comp hk hH) (Computable.const 1)
  have h_loc_8331 : Computable₂ fun (p : List ℤ × List ℤ) (b : ℕ × ℕ) => check_integer_interval p b.1 b.2 :=
    primrec_list_pair_entry.to_comp
  have hlo : Computable fun p : List ℤ × List ℤ =>
      skolemPeriod_1 p.1.length * N p.1.length (recurrence_size p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hL h_le_2560
  have hhi : Computable fun p : List ℤ × List ℤ =>
      skolemPeriod_1 p.1.length * (N' p.1.length (recurrence_size p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL h_loc_19282
  have hmax : Computable fun p : List ℤ × List ℤ => skolemPeriod_1 p.1.length *
      max (N p.1.length (recurrence_size p.1 p.2)) (N' p.1.length (recurrence_size p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL (Primrec.nat_max.to_comp.comp h_le_2560 h_loc_19282)
  constructor
  · refine ⟨_, h_loc_8331.comp Computable.id ((Computable.const 0).pair hmax), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [interval_check_iff_nonnegative]
    refine ⟨fun h m => ?_, fun h m _ _ => h m⟩
    have nonvanishing_on_closed_ball_of_frequently := fun r (hr : r < skolemPeriod_1 a.length) =>
      skolem_residue_class_criterion hD hl hP hr
    set L := skolemPeriod_1 a.length
    set K := N a.length (recurrence_size a init)
    set K' := N' a.length (recurrence_size a init)
    have h_lt_325 : 0 < L := Nat.factorial_pos _
    have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
    have hr : m % L < L := Nat.mod_lt m h_lt_325
    have pol_110 : L * K ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_left _ _)
    have polynomial_relation_iff : L * (K' + 1) ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_right _ _)
    refine le_of_not_gt fun hneg => ?_
    rcases nonvanishing_on_closed_ball_of_frequently _ hr with h1 | ⟨⟨q, -, hq, hq'⟩, -⟩
    · by_cases hq : K ≤ m / L
      · have := h1 (m / L) hq
        rw [hm] at this
        exact absurd hneg (not_lt.2 this)
      · have hlt : m / L + 1 ≤ K := by omega
        have h3 : L * (m / L + 1) ≤ L * K := Nat.mul_le_mul_left L hlt
        rw [mul_add_one] at h3
        exact absurd hneg (not_lt.2 (h m (Nat.zero_le _) (by omega)))
    · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
      rw [mul_add_one] at h3
      exact absurd hq' (not_lt.2 (h _ (Nat.zero_le _) (by omega)))
  · refine ⟨_, h_loc_8331.comp Computable.id (hlo.pair hhi), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [interval_check_iff_nonnegative, Filter.eventually_atTop]
    have nonvanishing_on_closed_ball_of_frequently := fun r (hr : r < skolemPeriod_1 a.length) =>
      skolem_residue_class_criterion hD hl hP hr
    set L := skolemPeriod_1 a.length
    set K := N a.length (recurrence_size a init)
    set K' := N' a.length (recurrence_size a init)
    have h_lt_325 : 0 < L := Nat.factorial_pos _
    constructor
    · intro h
      refine ⟨L * K, fun m h_loc_22619 => ?_⟩
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m h_lt_325
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le h_lt_325).2 (by rw [Nat.mul_comm]; exact h_loc_22619)
      rcases nonvanishing_on_closed_ball_of_frequently _ hr with h1 | ⟨⟨q, h_loc_11889, hq, hq'⟩, -⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * K ≤ L * q := Nat.mul_le_mul_left L h_loc_11889
        rw [mul_add_one] at h3
        exact absurd hq' (not_lt.2 (h _ (by omega) (by omega)))
    · rintro ⟨M0, first_period_eq⟩ m hm1 _
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m h_lt_325
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le h_lt_325).2 (by rw [Nat.mul_comm]; exact hm1)
      rcases nonvanishing_on_closed_ball_of_frequently _ hr with h1 | ⟨-, h2⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := h2 M0
        have h4 : q ≤ L * q := Nat.le_mul_of_pos_left q h_lt_325
        exact absurd rat_norm_inv_two_le_one (not_lt.2 (first_period_eq _ (by omega)))

end w_arith.Roth_1.Positivity_1
