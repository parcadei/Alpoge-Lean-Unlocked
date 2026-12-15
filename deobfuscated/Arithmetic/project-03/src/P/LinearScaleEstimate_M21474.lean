module

public import P.SequenceBound_M61491
public import P.HeightMulLe_M31838

public section

namespace Corollaries_1.ArithmeticHeights_1

open Module AbcStatement_1 Corollaries_1.is_local_equation_pair Corollaries_1.DedekindExtensions_1

private theorem exists_injection_fin_of_le_encard {α : Type*} {S : Set α} {k : ℕ}
    (h : (k : ℕ∞) ≤ S.encard) : ∃ f : Fin k → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hcard : Nat.card T = k := by
    rw [Nat.card_coe_set_eq, ← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, hT]
  have : Finite T := hfin
  let g : Fin k ≃ T := (finCongr hcard.symm).trans (Finite.equivFin T).symm
  exact ⟨fun i => g i, Subtype.val_injective.comp g.injective, fun i => hTS (g i).2⟩

variable {K : Type} [Field K]

private theorem product_local_factors_ne_zero {a b c z : K} (hab : a ≠ b) (hac : a ≠ c) (hzb : z ≠ b)
    (bounded_integral_weighted_coeff : z ≠ c) : product_expansion_of_local_factors a b c z ≠ 0 := by
  rw [product_expansion_of_local_factors]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hzb))
    (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 bounded_integral_weighted_coeff))

variable [NumberField K]

private theorem linear_scale_estimate {x y p q r J C : ℝ} (blo_104 : 1 ≤ J) (hC : 0 ≤ C)
    (hx : x ≤ y + 4 * (1 + p + q + r)) (hp : p ≤ J) (hq : q ≤ J) (hr : r ≤ J)
    (hy : y ≤ (x + J) / 68 + C) : x + J ≤ 2 * C + 34 * J ∧ y ≤ J / 2 + 2 * C := by
  have h : x + J ≤ 2 * C + 34 * J := by linarith
  exact ⟨h, by linarith⟩

private def finite_sample_condition (S : Set K) (M J : ℕ) : Prop :=
  1 ≤ J ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ e : Fin M → K, admissible_tuple e ∧
    (∀ i, e i ∈ product_expansion_of_local_factors a b c '' (S \ {c})) ∧ ∀ i, ht (e i) ≤ J

private theorem exists_index_family_of_encard (hCF : cross_ratio_injectivity_and_orbit_preservation) (σ : K ≃ₐ[ℚ] K) {S : Set K} {M : ℕ}
    (hS : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard) : ∃ J, finite_sample_condition S M J := by
  obtain ⟨f, hf, bracket_cartan_lowering⟩ := exists_injection_fin_of_le_encard hS
  have eva_108 {p q : Fin (M + 3)} (h : p.val ≠ q.val) : f p ≠ f q :=
    fun hpq => h (congrArg Fin.val (hf hpq))
  set a := f (Fin.natAdd M 0)
  set b := f (Fin.natAdd M 1)
  set c := f (Fin.natAdd M 2)
  have hab : a ≠ b := eva_108 (by simp)
  have hac : a ≠ c := eva_108 (by simp)
  have hbc : b ≠ c := eva_108 (by simp)
  have hwb (i : Fin M) : f (Fin.castAdd 3 i) ≠ b := eva_108 (by simp; omega)
  have hwc (i : Fin M) : f (Fin.castAdd 3 i) ≠ c := eva_108 (by simp; omega)
  obtain ⟨hinj, -, -, -⟩ := hCF K σ S a b c hab hac hbc
  set e : Fin M → K := fun i => product_expansion_of_local_factors a b c (f (Fin.castAdd 3 i))
  refine ⟨⌈∑ i, ht (e i)⌉₊ + 1, Nat.le_add_left _ _, a, bracket_cartan_lowering _, b, bracket_cartan_lowering _, c, bracket_cartan_lowering _, hab, hac, hbc,
    e, ⟨fun i j h => Fin.castAdd_injective _ _ (hf (hinj (Set.mem_compl_singleton_iff.2 (hwc i))
      (Set.mem_compl_singleton_iff.2 (hwc j)) h)), fun i => product_local_factors_ne_zero hab hac (hwb i) (hwc i)⟩,
    fun i => ⟨_, Set.mem_sdiff_singleton.2 ⟨bracket_cartan_lowering _, hwc i⟩, rfl⟩, fun i => ?_⟩
  calc ht (e i) ≤ ∑ j, ht (e j) :=
        Finset.single_le_sum (fun j _ => ht_nonneg_of_number_field (e j)) (Finset.mem_univ i)
    _ ≤ ⌈∑ j, ht (e j)⌉₊ := Nat.le_ceil _
    _ ≤ ((⌈∑ j, ht (e j)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _

theorem multivariate_extension_criterion : intermediate_field_bound_condition_6 := by
  intro h_loc_15655 hCF h_loc_10562 B M n R C h_mem_2241 K _ _ σ S hK hS hB hN
  classical
  have hM3 : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard := by
    refine le_trans ?_ hN.le
    rw [dedekind_size_bound]
    exact_mod_cast (by generalize R + M ^ 4 + sequence_bound (138 * C + 136) = x; omega :
      M + 3 ≤ R + M ^ 4 + sequence_bound (138 * C + 136) + M + 3)
  have hex := exists_index_family_of_encard hCF σ hM3
  obtain ⟨hJ1, a, ha, b, hb, c, hc, hab, hac, hbc, e, he, bra_100, h_loc_991⟩ := Nat.find_spec hex
  set J := Nat.find hex with h_loc_2352
  obtain ⟨-, h_loc_11455, h_arg_1319, h_loc_20058⟩ := hCF K σ S a b c hab hac hbc
  have h_loc_3102 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have analytic_geometry : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  obtain ⟨P, hP0, h_mem_1963, hX⟩ := h_mem_2241 K σ _ e J hK (h_arg_1319 ha hb hc hS) (h_loc_20058 B hB) he bra_100 h_loc_3102 h_loc_991
  refine ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, h_mem_1963, ?_⟩
  set S' := product_expansion_of_local_factors a b c '' (S \ {c}) with hS'
  let T : Fin M × Fin M × Fin M → Set K := fun t => {z ∈ S' | (∀ i, z ≠ e i) ∧ t.1 ≠ t.2.1 ∧
    t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ht (product_expansion_of_local_factors (e t.1) (e t.2.1) (e t.2.2) z) ≤ (ht z + J) / 68 + C}
  have hsub : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ⊆
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧
        j ≠ l ∧ ht (product_expansion_of_local_factors (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C)} ∪ ⋃ t, T t := by
    rintro z ⟨h_mem_158, h_loc_3506⟩
    by_cases h : (∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ht (product_expansion_of_local_factors (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C
    · obtain ⟨h_le_5623, i, j, l, hij, intermediate_valuation_condition_holds_2, hjl, hχ⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨(i, j, l), h_mem_158, h_le_5623, hij, intermediate_valuation_condition_holds_2, hjl, hχ⟩)
    · exact Or.inl ⟨h_mem_158, h_loc_3506, h⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t, ∀ z ∈ T t, ht z + J ≤ 2 * C + 34 * J ∧
      ht (product_expansion_of_local_factors (e t.1) (e t.2.1) (e t.2.2) z) ≤ J / 2 + 2 * C := by
    rintro ⟨i, j, l⟩ z ⟨-, h_le_5623, hij, intermediate_valuation_condition_holds_2, hjl, hχ⟩
    exact linear_scale_estimate h_loc_3102 analytic_geometry
      (h_loc_15655 K _ _ _ z (he.1.ne hij) (he.1.ne intermediate_valuation_condition_holds_2) (he.1.ne hjl) (h_le_5623 l)) (h_loc_991 i) (h_loc_991 j) (h_loc_991 l) hχ
  have hU : (⋃ t, T t).encard ≤ ((M ^ 4 : ℕ) : ℕ∞) + (sequence_bound (138 * C + 136) : ℕ∞) := by
    by_cases h1 : ∃ t, (M : ℕ∞) ≤ (T t).encard
    · refine le_add_left ?_
      obtain ⟨⟨i, j, l⟩, h_loc_11725⟩ := h1
      obtain ⟨f, hf, h_loc_21738⟩ := exists_injection_fin_of_le_encard h_loc_11725
      obtain ⟨-, -, hij, intermediate_valuation_condition_holds_2, hjl, -⟩ := h_loc_21738 ⟨0, i.pos⟩
      obtain ⟨a', ha', hai⟩ := bra_100 i
      obtain ⟨b', hb', hbj⟩ := bra_100 j
      obtain ⟨c', hc', nonvanishing_on_closed_ball_of_frequently⟩ := bra_100 l
      rw [Set.mem_sdiff_singleton] at ha' hb' hc'
      obtain ⟨hinj, -, -, -⟩ :=
        hCF K σ S (e i) (e j) (e l) (he.1.ne hij) (he.1.ne intermediate_valuation_condition_holds_2) (he.1.ne hjl)
      have hJ' : finite_sample_condition S M ⌈(J : ℝ) / 2 + 2 * C⌉₊ := by
        refine ⟨Nat.ceil_pos.2 (by linarith), a', ha'.1, b', hb'.1, c', hc'.1,
          fun h => he.1.ne hij (by rw [← hai, ← hbj, h]),
          fun h => he.1.ne intermediate_valuation_condition_holds_2 (by rw [← hai, ← nonvanishing_on_closed_ball_of_frequently, h]),
          fun h => he.1.ne hjl (by rw [← hbj, ← nonvanishing_on_closed_ball_of_frequently, h]),
          fun m => product_expansion_of_local_factors (e i) (e j) (e l) (f m),
          ⟨fun m m' h => hf (hinj (Set.mem_compl_singleton_iff.2 ((h_loc_21738 m).2.1 l))
            (Set.mem_compl_singleton_iff.2 ((h_loc_21738 m').2.1 l)) h),
            fun m => product_local_factors_ne_zero (he.1.ne hij) (he.1.ne intermediate_valuation_condition_holds_2) ((h_loc_21738 m).2.1 j) ((h_loc_21738 m).2.1 l)⟩,
          fun m => ?_, fun m => (exists_ad_nilpotent_eigenvector_of_row_pairings (i, j, l) (f m) (h_loc_21738 m)).2.trans (Nat.le_ceil _)⟩
        obtain ⟨w, hw, h_lt_729⟩ := (h_loc_21738 m).1
        rw [Set.mem_sdiff_singleton] at hw
        have h_ne_116 : w ≠ c' := fun h => (h_loc_21738 m).2.1 l (by rw [← h_lt_729, ← nonvanishing_on_closed_ball_of_frequently, h])
        refine ⟨w, Set.mem_sdiff_singleton.2 ⟨hw.1, h_ne_116⟩, ?_⟩
        change product_expansion_of_local_factors a' b' c' w = product_expansion_of_local_factors (e i) (e j) (e l) (f m)
        rw [← hai, ← hbj, ← nonvanishing_on_closed_ball_of_frequently, ← h_lt_729]
        exact (h_loc_11455 a' b' c' w ha'.2 hb'.2 hc'.2 hw.2).symm
      have h_le_2654 : (J : ℝ) < J / 2 + 2 * C + 1 :=
        (Nat.cast_le.2 (Nat.find_min' hex hJ')).trans_lt (Nat.ceil_lt_add_one (by positivity))
      have h_loc_2927 : ⋃ t, T t ⊆ {z : K | ht z ≤ ((138 * C + 136 : ℕ) : ℝ)} := by
        intro z hz
        obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hz
        have := (exists_ad_nilpotent_eigenvector_of_row_pairings t z hzt).1
        simp only [Set.mem_ofPred_eq]
        push_cast
        linarith
      exact (Set.encard_le_encard h_loc_2927).trans (h_loc_10562 _ K hK)
    · push Not at h1
      refine le_add_right ?_
      calc (⋃ t, T t).encard ≤ ∑ t, (T t).encard := Set.encard_iUnion_le_of_fintype T
        _ ≤ ∑ _t : Fin M × Fin M × Fin M, (M : ℕ∞) := Finset.sum_le_sum fun t _ => (h1 t).le
        _ = ((M ^ 4 : ℕ) : ℕ∞) := by simp; ring
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (R : ℕ∞) + (((M ^ 4 : ℕ) : ℕ∞) + (sequence_bound (138 * C + 136) : ℕ∞)) :=
      add_le_add hX hU
    _ ≤ dedekind_size_bound M R C := by
      rw [dedekind_size_bound]
      exact_mod_cast (by generalize M ^ 4 = x; generalize sequence_bound _ = y; omega :
        R + (M ^ 4 + sequence_bound (138 * C + 136)) ≤
          R + M ^ 4 + sequence_bound (138 * C + 136) + M + 3)

end Corollaries_1.ArithmeticHeights_1
