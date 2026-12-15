import Mathlib

namespace SchemeGeometry_7

open IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

noncomputable def ideal_order_1 (I : Ideal R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ n})

theorem le_ideal_order_iff (I : Ideal R) (n : ℕ) :
    (n : ℕ∞) ≤ ideal_order_1 I ↔ I ≤ IsLocalRing.maximalIdeal R ^ n := by
  have h_loc_20176 : ideal_order_1 I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hI
    rw [h_loc_20176] at h
    have hn : n ≠ 0 := by
      rintro rfl
      apply hI
      rw [pow_zero, Ideal.one_eq_top]
      exact le_top
    have hsup : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k})
        ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro x ⟨k, hk, rfl⟩
      have hk' : I ≤ IsLocalRing.maximalIdeal R ^ k := hk
      have analytic_bound_of_normalizer_reduction : k < n := by
        by_contra analytic_bound_of_normalizer_reduction
        push Not at analytic_bound_of_normalizer_reduction
        exact hI (le_trans hk' (Ideal.pow_le_pow_right analytic_bound_of_normalizer_reduction))
      have valuation_condition_of_analytic_hypotheses : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast valuation_condition_of_analytic_hypotheses
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [h_loc_20176]
    exact le_sSup ⟨n, h, rfl⟩

theorem ideal_order_eq_top_iff (I : Ideal R) :
    ideal_order_1 I = ⊤ ↔ ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n := by
  constructor
  · intro h n
    rw [← le_ideal_order_iff, h]
    exact le_top
  · intro h
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    exact (le_ideal_order_iff I n).mpr (h n)

theorem one_le_order_iff_le_maximal (I : Ideal R) :
    1 ≤ ideal_order_1 I ↔ I ≤ IsLocalRing.maximalIdeal R := by
  have h := le_ideal_order_iff I 1
  rw [Nat.cast_one, pow_one] at h
  exact h

theorem one_le_ideal_order_iff (I : Ideal R) :
    1 ≤ ideal_order_1 I ↔ I ≠ ⊤ := by
  rw [one_le_order_iff_le_maximal]
  constructor
  · intro h hI
    rw [hI] at h
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp h)
  · intro h
    exact IsLocalRing.le_maximalIdeal h

theorem ideal_order_zero_iff (I : Ideal R) :
    ideal_order_1 I = 0 ↔ ¬ I ≤ IsLocalRing.maximalIdeal R := by
  rw [← one_le_order_iff_le_maximal, not_le, Order.lt_one_iff]

theorem ideal_order_top : ideal_order_1 (⊤ : Ideal R) = 0 := by
  by_contra h
  have h1 : (1 : ℕ∞) ≤ ideal_order_1 (⊤ : Ideal R) := by
    rw [Order.one_le_iff_ne_zero]
    exact h
  rw [one_le_ideal_order_iff] at h1
  exact h1 rfl

theorem ideal_order_bot : ideal_order_1 (⊥ : Ideal R) = ⊤ := by
  rw [ideal_order_eq_top_iff]
  intro n
  exact bot_le

theorem ideal_order_top_iff [IsNoetherianRing R] (I : Ideal R) :
    ideal_order_1 I = ⊤ ↔ I = ⊥ := by
  rw [ideal_order_eq_top_iff]
  constructor
  · intro h
    have hle : I ≤ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n := le_iInf h
    have hbot : (⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    rw [hbot] at hle
    exact le_bot_iff.mp hle
  · rintro rfl n
    exact bot_le

theorem ideal_order_ne_top_of_ne_bot [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ideal_order_1 I ≠ ⊤ := by
  intro h
  rw [ideal_order_eq_top_iff] at h
  have key : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (I := IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hle : I ≤ ⊥ := by
    rw [← key]
    exact le_iInf h
  exact hI (le_bot_iff.mp hle)

theorem exists_nat_ideal_order_of_ne_bot [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, ideal_order_1 I = (n : ℕ∞) := by
  have hbot : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ := by
    apply Ideal.iInf_pow_eq_bot_of_isLocalRing
    exact (maximalIdeal.isMaximal R).ne_top
  have eva_108 : ideal_order_1 I ≠ ⊤ := by
    intro htop
    rw [ideal_order_eq_top_iff] at htop
    have hle : I ≤ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := le_iInf htop
    rw [hbot, le_bot_iff] at hle
    exact hI hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp eva_108
  exact ⟨n, hn.symm⟩

theorem ideal_order_antitone {I J : Ideal R} (h : I ≤ J) : ideal_order_1 J ≤ ideal_order_1 I := by
  have hI : ideal_order_1 I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  have blo_104 : ideal_order_1 J
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | J ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  rw [hI, blo_104]
  apply sSup_le
  rintro x ⟨n, hn, rfl⟩
  have hn' : I ≤ IsLocalRing.maximalIdeal R ^ n := le_trans h hn
  exact le_sSup ⟨n, hn', rfl⟩

theorem ideal_order_antitone_1 : Antitone (fun I : Ideal R => ideal_order_1 I) := by
  intro I J h
  exact ideal_order_antitone h

theorem ideal_order_sup (I J : Ideal R) :
    ideal_order_1 (I ⊔ J) = min (ideal_order_1 I) (ideal_order_1 J) := by
  apply le_antisymm
  · exact le_min (ideal_order_antitone (le_sup_left : I ≤ I ⊔ J))
      (ideal_order_antitone (le_sup_right : J ≤ I ⊔ J))
  · apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    rw [le_min_iff] at hn
    rw [le_ideal_order_iff]
    exact sup_le ((le_ideal_order_iff I n).mp hn.1) ((le_ideal_order_iff J n).mp hn.2)

private theorem enat_add_le_of_nat_bounds {a b c : ℕ∞}
    (h : ∀ m n : ℕ, (m : ℕ∞) ≤ a → (n : ℕ∞) ≤ b → ((m + n : ℕ) : ℕ∞) ≤ c) : a + b ≤ c := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hc : c = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      have hn := h n 0 le_top (by simp)
      simpa using hn
    rw [hc]
    exact le_top
  rcases eq_or_ne b ⊤ with rfl | hb
  · have hc : c = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      have hn := h 0 n (by simp) le_top
      simpa using hn
    rw [hc]
    exact le_top
  lift a to ℕ using ha
  lift b to ℕ using hb
  have hab := h a b le_rfl le_rfl
  simpa using hab

theorem add_orders_le_order_mul (I J : Ideal R) :
    ideal_order_1 I + ideal_order_1 J ≤ ideal_order_1 (I * J) := by
  refine enat_add_le_of_nat_bounds (fun m n hm hn => ?_)
  rw [le_ideal_order_iff] at hm hn ⊢
  rw [pow_add]
  exact Ideal.mul_mono hm hn

theorem mul_order_le_order_pow_1 (I : Ideal R) (c : ℕ) :
    (c : ℕ∞) * ideal_order_1 I ≤ ideal_order_1 (I ^ c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.cast_zero, zero_mul]
    exact zero_le
  · have hc1 : 1 ≤ c := hc
    rcases eq_or_ne (ideal_order_1 I) ⊤ with hI | hI
    · have h_loc_7444 : ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n :=
        (ideal_order_eq_top_iff I).mp hI
      have htop : ideal_order_1 (I ^ c) = ⊤ := by
        rw [ideal_order_eq_top_iff]
        intro n
        have h1 : I ^ c ≤ I ^ 1 := Ideal.pow_le_pow_right hc1
        rw [pow_one] at h1
        exact le_trans h1 (h_loc_7444 n)
      rw [htop]
      exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hI
      have h_loc_9664 : I ≤ IsLocalRing.maximalIdeal R ^ k := (le_ideal_order_iff I k).mp hk.le
      rw [← hk, ← Nat.cast_mul, le_ideal_order_iff]
      calc I ^ c ≤ (IsLocalRing.maximalIdeal R ^ k) ^ c :=
            Ideal.pow_right_mono h_loc_9664 c
        _ = IsLocalRing.maximalIdeal R ^ (c * k) := by rw [← pow_mul, mul_comm k c]

private theorem map_maximal_ideal_pow_le (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (n : ℕ) :
    ((IsLocalRing.maximalIdeal R) ^ n).map f ≤ (IsLocalRing.maximalIdeal S) ^ n := by
  induction n with
  | zero =>
      have hS : (IsLocalRing.maximalIdeal S) ^ 0 = (⊤ : Ideal S) := by
        rw [pow_zero, Ideal.one_eq_top]
      rw [hS]
      exact le_top
  | succ n ih =>
      rw [pow_succ, pow_succ, Ideal.map_mul]
      exact Ideal.mul_mono ih hf

theorem ideal_order_le_map (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (I : Ideal R) :
    ideal_order_1 I ≤ ideal_order_1 (I.map f) := by
  refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
  rw [le_ideal_order_iff] at hn ⊢
  exact le_trans (Ideal.map_mono hn) (map_maximal_ideal_pow_le f hf n)

noncomputable def ideal_order (x : R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ n})

theorem le_order_iff_mem_maximal_ideal_pow (x : R) (n : ℕ) :
    (n : ℕ∞) ≤ ideal_order x ↔ x ∈ IsLocalRing.maximalIdeal R ^ n := by
  have h_loc_20176 : ideal_order x
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hx
    rw [h_loc_20176] at h
    have hn : n ≠ 0 := by
      rintro rfl
      apply hx
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hsup : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k})
        ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro y ⟨k, hk, rfl⟩
      have hk' : x ∈ IsLocalRing.maximalIdeal R ^ k := hk
      have analytic_bound_of_normalizer_reduction : k < n := by
        by_contra analytic_bound_of_normalizer_reduction
        push Not at analytic_bound_of_normalizer_reduction
        exact hx ((Ideal.pow_le_pow_right analytic_bound_of_normalizer_reduction) hk')
      have valuation_condition_of_analytic_hypotheses : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast valuation_condition_of_analytic_hypotheses
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [h_loc_20176]
    exact le_sSup ⟨n, h, rfl⟩

theorem order_zero_eq_top : ideal_order (0 : R) = ⊤ := by
  have h_loc_20176 : ideal_order (0 : R)
      = sSup ((fun n : ℕ => (n : ℕ∞)) ''
        {n : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ n}) := rfl
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  have hmem : n ∈ {k : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ k} := by
    simp only [Set.mem_ofPred_eq]
    exact Submodule.zero_mem _
  rw [h_loc_20176]
  exact le_sSup ⟨n, hmem, rfl⟩

theorem order_one_15 : ideal_order (1 : R) = 0 := by
  have h := le_order_iff_mem_maximal_ideal_pow (1 : R) 1
  rw [Nat.cast_one, pow_one] at h
  have hx : (1 : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one (IsLocalRing.maximalIdeal R)).mpr hmem)
  have hnot : ¬ ((1 : ℕ∞) ≤ ideal_order (1 : R)) := fun hle => hx (h.mp hle)
  exact Order.lt_one_iff.mp (not_le.mp hnot)

theorem ideal_order_eq_iinf (I : Ideal R) :
    ideal_order_1 I = ⨅ x : I, ideal_order (x : R) := by
  apply le_antisymm
  · refine le_iInf (fun x => ?_)
    refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [le_ideal_order_iff] at hn
    rw [le_order_iff_mem_maximal_ideal_pow]
    exact hn x.2
  · refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [le_ideal_order_iff]
    intro y hy
    have h : (n : ℕ∞) ≤ ideal_order ((⟨y, hy⟩ : I) : R) :=
      hn.trans (iInf_le (fun x : I => ideal_order (x : R)) ⟨y, hy⟩)
    exact (le_order_iff_mem_maximal_ideal_pow y n).mp h

end SchemeGeometry_7
