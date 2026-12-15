import P.WittCoordinateLift_M77920
import P.Core_M13217

namespace IdealMatrices

open NumberField Module Real Eff_100 IntermediateField Finset int_106.Int_102

theorem discr_prime_power_le {k : Type} [Field k] [NumberField k] {n p : ℕ} [hp : Fact p.Prime]
    (hn : finrank ℚ k ≤ n) : p ^ (discr k).natAbs.factorization p ≤ p ^ ((n ^ n + 1) * (2 * (n ^ n) ^ 2)) := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  let _ : Algebra k Alg_100 := (IsAlgClosed.lift : k →ₐ[ℚ] Alg_100).toRingHom.toAlgebra
  have : IsScalarTower ℚ k Alg_100 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let L := normalClosure ℚ k Alg_100
  have : NumberField L := ⟨⟩
  have : Normal ℚ L := normalClosure.normal ℚ k Alg_100
  have : IsGalois ℚ L := ⟨⟩
  have h0 : 0 < n := finrank_pos.trans_le hn
  have h1 : finrank ℚ L ≤ n ^ n := (finrank_normal_closure_le_pow_1 k).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right h0 hn))
  have h2 : 0 < finrank ℚ L * p := Nat.mul_pos finrank_pos hp.out.pos
  have h3 := padic_discriminant_lower_bound (p := p) (K := L) (R := (finrank ℚ L * p : ℕ)) (by exact_mod_cast h2)
    exists_separating_integer
  obtain ⟨c, hc⟩ := discr_dvd_discr k L
  have h4 : ‖(discr L : PadicAlgCl p)‖ ≤ ‖((discr k).natAbs : PadicAlgCl p)‖ := by
    rw [hc, Int.cast_mul, norm_mul, norm_natAbs]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
  have h5 := padic_norm_mul_prime_power_eq_one (p := p) (Int.natAbs_ne_zero.2 (discr_ne_zero k))
  have abv_100 : ((p ^ (discr k).natAbs.factorization p : ℕ) : ℝ) ≤
      ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) := by
    calc _ ≤ ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) *
          ‖((discr k).natAbs : PadicAlgCl p)‖ * (p ^ (discr k).natAbs.factorization p : ℕ) :=
          le_mul_of_one_le_left (by positivity) (h3.trans (by gcongr))
      _ = _ := by rw [mul_assoc, h5, mul_one]
  refine (Nat.cast_le (α := ℝ)).1 (abv_100.trans ?_)
  norm_cast
  rw [pow_mul p, pow_succ p]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right p (h1.trans (Nat.lt_pow_self hp.out.one_lt).le)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (pow_pos hp.out.pos _) hp.out.pos) (by gcongr))

theorem discriminant_le_prime_product_pow {k : Type} [Field k] [NumberField k] {n Q : ℕ} (hn : finrank ℚ k ≤ n) (hQ : Q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ (discr k).natAbs → p ∣ Q) :
    (discr k).natAbs ≤ Q ^ ((n ^ n + 1) * (2 * (n ^ n) ^ 2)) := by
  rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 (discr_ne_zero k)), Finsupp.prod,
    Nat.support_factorization]
  refine (prod_le_prod fun p hp => discr_prime_power_le
    (hp := ⟨Nat.prime_of_mem_primeFactors hp⟩) hn).trans ?_
  rw [prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd hQ.bot_lt (prod_primes_dvd Q
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))) _

variable {K L : Equ_100} [NumberField K] [NumberField L]

theorem not_dvd_discr_of_trivial_inertia {p : ℕ} [Fact p.Prime] (hK : ¬ p ∣ (discr K).natAbs)
    (h : ∀ w : Pad_200 K, Isr_100 w p → ∀ g, preserves_valuation_subring w g → ∀ z ∈ L, g.1 z = z) : ¬ p ∣ (discr L).natAbs := fun hd => by
  have hu : int_106.padic_abelian_variety_condition L p := fun ι z hz => by
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic L Alg_100 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let e : Alg_100 →ₐ[L] PadicAlgCl p := IsAlgClosed.lift
    have he : e.toRingHom z = ι z := e.commutes z
    let j := e.toRingHom.comp (algebraMap K Alg_100)
    obtain ⟨y, hy⟩ := base_intermediate_field K p e.toRingHom z fun g hg => h (pol_102 j)
      (by simpa [Isr_100] using (nat_cast_mem_prime_ideal_iff j).2 dvd_rfl) g ⟨⟨p, e.toRingHom, fun _ => Iff.rfl⟩, hg⟩ z z.2
    rw [he] at hy
    rw [hy]
    refine padic_condition_of_not_dvd_discriminant (mt Int.natCast_dvd.1 hK) j y ?_
    rintro rfl
    exact hz (by simpa using hy)
  have h2 := padic_discriminant_lower_bound le_rfl (exists_integral_separator_of_ne hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_nat_cast_lt_one_iff_dvd.2 hd) (not_lt.2 h2)

def towerConst_1 (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

theorem computable_tower_constant : Computable towerConst_1 := by
  have h : Primrec fun n : ℕ => n ^ n := primrec_pow.comp .id .id
  exact (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.succ.comp h)
    (Primrec.nat_mul.comp (.const 2) (primrec_pow.comp h (.const 2)))) .id) (Primrec.succ.comp h)).to_comp

theorem log_discriminant_tower_le {n : ℕ} (hn : finrank ℚ L ≤ n) (S : Finset (Pad_200 K))
    (h : ∀ w ∉ S, ¬ Isr_100 w n.factorial → ∀ g, preserves_valuation_subring w g → ∀ z ∈ L, g.1 z = z) :
    log |(discr L : ℝ)| ≤ towerConst_1 n * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1) := by
  have eva_108 (w : Pad_200 K) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hS := prod_ne_zero_iff.2 fun w (_ : w ∈ S) => eva_108 w
  have hD := Int.natAbs_ne_zero.2 (discr_ne_zero K)
  have hF := n.factorial_ne_zero
  have habs (a : ℤ) : |(a : ℝ)| = a.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hf : log n.factorial ≤ (n ^ n : ℕ) := (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 n.factorial_le_pow)
  have key {c x : ℝ} {a : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : c ≤ a) :
      c * (log n.factorial + x) ≤ (a * (n ^ n + 1) : ℕ) * (x + 1) := by
    rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
    exact mul_le_mul ha (by nlinarith [mul_nonneg (n ^ n).cast_nonneg hx]) (by positivity) a.cast_nonneg
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (eva_108 w), ← Nat.cast_prod, habs, habs]
  have := discriminant_le_prime_product_pow hn (mul_ne_zero hF (mul_ne_zero hS hD)) fun p hp hd => by
    have := Fact.mk hp
    by_contra hc
    simp only [hp.dvd_mul, not_or] at hc
    have hw {w : Pad_200 K} {a : ℕ} (hp' : Isr_100 w p) (ha : Isr_100 w a) : p ∣ a := by_contra fun hx => by
      obtain ⟨u, v, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hx)).map (Int.castRingHom (𝓞 K))
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
        (e ▸ add_mem (Ideal.mul_mem_left _ _ hp') (Ideal.mul_mem_left _ _ ha)))
    exact not_dvd_discr_of_trivial_inertia hc.2.2 (fun w hp' => h w (fun hm => hc.2.1 ((hw hp'
      (by simpa [Isr_100] using Ideal.absNorm_mem w.asIdeal)).trans (dvd_prod_of_mem _ hm))) (mt (hw hp') hc.1)) hd
  refine (log_le_log (Nat.cast_pos.2 (Int.natAbs_pos.2 (discr_ne_zero L))) (Nat.cast_le.2 this)).trans ?_
  rw [Nat.cast_pow, log_pow, Nat.cast_mul n.factorial, log_mul (by positivity) (by positivity),
    Nat.cast_mul (∏ w ∈ S, _), log_mul (by positivity) (by positivity)]
  exact key (by positivity) (Nat.cast_nonneg _) (Nat.cast_le.2 le_self_add)

end IdealMatrices
