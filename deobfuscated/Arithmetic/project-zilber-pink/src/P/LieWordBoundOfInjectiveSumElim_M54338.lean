import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.MemCongruenceSubgroupIff_M45720

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private noncomputable def lie_102 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x)

private theorem fractional_count_mul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : lie_102 v (x * y) = lie_102 v x + lie_102 v y := by
  unfold lie_102
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private theorem valuation_eq_factor_count (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ≠ 0) : lie_102 v (algebraMap (𝓞 K) K r) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
  unfold lie_102
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v (by simpa using hr)]

private theorem valuation_eq_zero_of_not_mem (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ∉ v.asIdeal) : lie_102 v (algebraMap (𝓞 K) K r) = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ v.asIdeal.zero_mem)
  rw [valuation_eq_factor_count v hr0, Nat.cast_eq_zero]
  by_contra h
  have hs : Ideal.span {r} ≠ 0 := by simpa using hr0
  have := (Associates.count_ne_zero_iff_dvd hs v.irreducible).1 h
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at this
  exact hr this

private theorem fractional_ideal_norm_factorization (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 M))
    (blo_104 : J ≠ ⊥) : ∃ m : ℕ, FractionalIdeal.count K v
      ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ J ≤ Q) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl blo_104
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨0, ?_, fun h => absurd rfl h⟩
    rw [Ideal.relNorm_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
    simp
  | h₃ a p ha hp ih =>
    obtain ⟨m, hm, h_loc_17958⟩ := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpr : p.IsPrime := (Ideal.prime_iff_isPrime hp0).1 hp
    have projection_intertwines_matrix : p.IsMaximal := hpr.isMaximal hp0
    have : p.LiesOver (p.under (𝓞 K)) := ⟨rfl⟩
    have hu0 : p.under (𝓞 K) ≠ ⊥ := by
      intro h
      have : p.LiesOver (⊥ : Ideal (𝓞 K)) := ⟨h.symm⟩
      exact hp0 (Ideal.eq_bot_of_liesOver_bot (𝓞 K) p)
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p.under (𝓞 K), inferInstance, hu0⟩
    have hrel : Ideal.relNorm (𝓞 K) p = w.asIdeal ^ p.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal p (p.under (𝓞 K))
    have hne1 : ((Ideal.relNorm (𝓞 K) p : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hp0
    have hne2 : ((Ideal.relNorm (𝓞 K) a : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact ha
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm,
      hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    classical
    rw [FractionalIdeal.count_maximal K v w]
    by_cases hw : w = v
    · have : p.LiesOver v.asIdeal := ⟨by rw [← hw]⟩
      have hf : v.asIdeal.inertiaDegIn (𝓞 M) = p.inertiaDeg (𝓞 K) :=
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal p Gal(M/K)
      refine ⟨m + 1, ?_, fun _ => ⟨p, projection_intertwines_matrix, inferInstance, Ideal.mul_le_left⟩⟩
      simp only [hw, ↓reduceIte]
      rw [hf]
      push_cast
      ring
    · refine ⟨m, ?_, fun h => ?_⟩
      · simp [hw]
      · obtain ⟨Q, hQ, h_loc_18077, h_loc_11852⟩ := h_loc_17958 h
        exact ⟨Q, hQ, h_loc_18077, le_trans Ideal.mul_le_right h_loc_11852⟩

private theorem local_order_unit_pow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℤ) :
    lie_102 v ((x ^ n : Kˣ) : K) = n * lie_102 v (x : K) := by
  unfold lie_102
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
  | negSucc n =>
    rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_inv, ← FractionalIdeal.spanSingleton_pow,
      FractionalIdeal.count_inv, FractionalIdeal.count_pow, Int.negSucc_eq]
    push_cast
    ring

private theorem exists_norm_inertia_multiple (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 M}
    (hr : r ≠ 0) : ∃ m : ℕ,
      lie_102 v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ r ∈ Q) := by
  unfold lie_102
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton]
  obtain ⟨m, hm, hQ⟩ := fractional_ideal_norm_factorization (M := M) v (Ideal.span {r}) (by simpa using hr)
  refine ⟨m, hm, fun h => ?_⟩
  obtain ⟨Q, h1, h2, h3⟩ := hQ h
  exact ⟨Q, h1, h2, (Ideal.span_singleton_le_iff_mem Q).1 h3⟩

omit [IsGalois K M] in
private theorem norm_coe_eq_int_norm (r : 𝓞 M) :
    Algebra.norm K (algebraMap (𝓞 M) M r) =
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r) :=
  (Algebra.algebraMap_intNorm (L := M) r).symm

private theorem norm_index_relation (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : Mˣ) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ lie_102 v (Algebra.norm K (y : M)) := by
  obtain ⟨x, z, hz, hxz⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
  have h_loc_8439 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have h_le_8236 : algebraMap (𝓞 M) M z ≠ 0 := by simpa using h_loc_8439
  have h_loc_14871 : (y : M) * algebraMap (𝓞 M) M z = algebraMap (𝓞 M) M x := by
    rw [← hxz]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_loc_14871
    exact mul_ne_zero y.ne_zero h_le_8236 h_loc_14871
  have hN := congrArg (Algebra.norm K) h_loc_14871
  rw [map_mul, norm_coe_eq_int_norm, norm_coe_eq_int_norm] at hN
  have hc := fractional_count_mul v (x := Algebra.norm K (y : M))
    (y := algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) z))
    (Algebra.norm_ne_zero_iff.2 y.ne_zero)
    (by rw [← norm_coe_eq_int_norm]; exact Algebra.norm_ne_zero_iff.2 h_le_8236)
  rw [hN] at hc
  obtain ⟨m1, hm1, -⟩ := exists_norm_inertia_multiple (M := M) v hx0
  obtain ⟨dot_product_singleton_words, par_101, -⟩ := exists_norm_inertia_multiple (M := M) v h_loc_8439
  rw [hm1, par_101] at hc
  exact ⟨m1 - dot_product_singleton_words, by linarith⟩

private theorem mem_prime_congruence_of_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (hb : lie_102 v (b : K) = 0) : b ∈ prime_congruence_subgroup K v.asIdeal 0 := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (b : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hlo_123 : algebraMap (𝓞 K) K y ≠ 0 := by simpa using hy0
  have h_loc_6634 : (b : K) * algebraMap (𝓞 K) K y = algebraMap (𝓞 K) K x := by
    rw [← hxy]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_loc_6634
    exact mul_ne_zero b.ne_zero hlo_123 h_loc_6634
  have hc := fractional_count_mul v b.ne_zero hlo_123
  rw [h_loc_6634, hb, zero_add, valuation_eq_factor_count v hx0, valuation_eq_factor_count v hy0, Nat.cast_inj] at hc
  have com_102 : v.valuation K (b : K) = 1 := by
    have h1 := congrArg (v.valuation K) h_loc_6634
    rw [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx0,
      v.intValuation_if_neg hy0, hc] at h1
    exact (mul_eq_right₀ (by simp)).1 h1
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (b : K) com_102.le
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hn : n ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul,
      com_102, one_mul, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hd
  exact (mem_congruence_subgroup_iff v.asIdeal 0 b).2 ⟨n, d, hn, hd, hnd, by simp⟩


theorem fractional_ideal_span_identity (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    a ∈ prime_congruence_subgroup K v.asIdeal 0 ⊔ unit_subgroup_2 K M ↔
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (a : K)) := by
  classical
  have hvm : v.asIdeal.IsMaximal := v.isMaximal
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨r, s, hr, hs, hrs, -⟩ := (mem_congruence_subgroup_iff v.asIdeal 0 x).1 hx
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ v.asIdeal.zero_mem)
    have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
    have hx0 : lie_102 v (x : K) = 0 := by
      have := fractional_count_mul v x.ne_zero hsK
      rw [hrs, valuation_eq_zero_of_not_mem v hr, valuation_eq_zero_of_not_mem v hs] at this
      linarith
    have hN : (Units.map (Algebra.norm K : M →* K) y : K) = Algebra.norm K (y : M) := rfl
    change _ ∣ lie_102 v ((x * Units.map (Algebra.norm K : M →* K) y : Kˣ) : K)
    rw [Units.val_mul, fractional_count_mul v x.ne_zero (Units.ne_zero _), hx0, zero_add, hN]
    exact norm_index_relation v y
  · rintro ⟨j, hj⟩
    change lie_102 v (a : K) = _ at hj
    obtain ⟨Q, h_monic_31, h_loc_18077⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) v.asIdeal
    have h_ne_zero_368 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    have h_loc_3705 : Q ≠ ⊤ := h_monic_31.ne_top
    obtain ⟨π, h_loc_6046, h_loc_19987⟩ := Ideal.exists_mem_pow_notMem_pow_succ Q h_ne_zero_368 h_loc_3705 1
    rw [pow_one] at h_loc_6046
    let S : Finset (Ideal (𝓞 M)) := (v.asIdeal.primesOver (𝓞 M)).toFinset
    have hSp : ∀ P ∈ S, P.IsPrime ∧ P.LiesOver v.asIdeal := fun P hP =>
      (Set.mem_toFinset (s := v.asIdeal.primesOver (𝓞 M))).1 hP
    have h_lt_508 : Q ∈ S := by
      simp only [S, Set.mem_toFinset]
      exact ⟨h_monic_31.isPrime, h_loc_18077⟩
    obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id
      (fun P => if P = Q then 2 else 1)
      (fun P hP => by
        obtain ⟨h1, h2⟩ := hSp P hP
        exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)).2 h1)
      (fun i _ j _ h => h) (fun P => if P.1 = Q then π else 1)
    have h_mem_1128 : α - π ∈ Q ^ 2 := by simpa using hα Q h_lt_508
    have h_loc_10687 : α ∈ Q := by
      have := Ideal.pow_le_self two_ne_zero h_mem_1128
      simpa using Q.add_mem this h_loc_6046
    have h_loc_22967 : α ∉ Q ^ 2 := by
      intro h
      apply h_loc_19987
      simpa using (Q ^ 2).sub_mem h h_mem_1128
    have h_loc_17418 : ∀ P ∈ S, P ≠ Q → α ∉ P := by
      intro P hP hPQ h
      have h1 : α - 1 ∈ P := by simpa [hPQ] using hα P hP
      have : (1 : 𝓞 M) ∈ P := by simpa using P.sub_mem h h1
      exact (hSp P hP).1.ne_top ((Ideal.eq_top_iff_one P).2 this)
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact h_loc_22967 (Q ^ 2).zero_mem
    obtain ⟨J, blo_104⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem Q).2 h_loc_10687)
    have h_loc_16021 : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at blo_104
      exact hα0 blo_104
    obtain ⟨m, hm, h_loc_17958⟩ := fractional_ideal_norm_factorization (M := M) v J h_loc_16021
    have hm0 : m = 0 := by
      by_contra eva_108
      obtain ⟨Q', h_monic_22, h_arg_4211, h_loc_23628⟩ := h_loc_17958 eva_108
      have h_mem_1716 : Q' ∈ S := by
        simp only [S, Set.mem_toFinset]
        exact ⟨h_monic_22.isPrime, h_arg_4211⟩
      by_cases h_loc_969 : Q' = Q
      · subst h_loc_969
        apply h_loc_22967
        have : Ideal.span {α} ≤ Q' ^ 2 := by
          rw [blo_104, pow_two]; exact Ideal.mul_mono_right h_loc_23628
        exact (Ideal.span_singleton_le_iff_mem _).1 this
      · apply h_loc_17418 Q' h_mem_1716 h_loc_969
        have : Ideal.span {α} ≤ Q' := by
          rw [blo_104]; exact le_trans Ideal.mul_le_right h_loc_23628
        exact (Ideal.span_singleton_le_iff_mem _).1 this
    have hf : v.asIdeal.inertiaDegIn (𝓞 M) = Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(M/K)
    have hrel : Ideal.relNorm (𝓞 K) Q = v.asIdeal ^ Q.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal Q v.asIdeal
    have h_loc_20484 : lie_102 v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) := by
      unfold lie_102
      have hne1 : ((Ideal.relNorm (𝓞 K) Q : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact h_ne_zero_368
      have hne2 : ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact h_loc_16021
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton, blo_104, map_mul,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm, hm0, hrel,
        FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_self, hf]
      simp
    have h_loc_21744 : algebraMap (𝓞 M) M α ≠ 0 := by simpa using hα0
    let u : Mˣ := Units.mk0 (algebraMap (𝓞 M) M α) h_loc_21744
    let nu : Kˣ := Units.map (Algebra.norm K : M →* K) u
    have h_loc_6260 : (nu : K) = algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α) :=
      norm_coe_eq_int_norm α
    have h_mem_1868 : nu ∈ unit_subgroup_2 K M := ⟨u, rfl⟩
    let b : Kˣ := a * (nu ^ j)⁻¹
    have hab : a = b * nu ^ j := by simp [b]
    have hb : lie_102 v (b : K) = 0 := by
      have h1 := fractional_count_mul v b.ne_zero (nu ^ j).ne_zero
      rw [← Units.val_mul, ← hab, hj, local_order_unit_pow, h_loc_6260, h_loc_20484] at h1
      linarith
    rw [hab]
    exact Subgroup.mul_mem_sup (mem_prime_congruence_of_zero v b hb) (Subgroup.zpow_mem _ h_mem_1868 j)

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
