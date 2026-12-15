module
public import P.InvariantPairApproximation_M45230

@[expose] public section

open Filter Finset
noncomputable section
namespace Ari_102.ConfigurationIndex

def natural_index_finset (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem card_prime_index_mul_le (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(natural_index_finset F (q * q')) ≤ #(natural_index_finset F q) + #(natural_index_finset F q') := by
  have hsub : natural_index_finset F (q * q') ⊆ natural_index_finset F q ∪ (natural_index_finset F (q * q')).filter (· * q ∈ F) := by
    intro d hd
    by_cases d * q ∈ F <;> simp_all [natural_index_finset]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun a _ b _ h => mul_right_cancel₀ hq h
  simp_all [natural_index_finset, mul_assoc]

theorem card_prime_index_divisors_le {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(natural_index_finset N.divisors p) * (n + 1) ≤ #N.divisors := by
  have key : ∀ d ∈ natural_index_finset N.divisors p, p ^ n ∣ d ∧ ¬ d * p ∣ N ∧ d ∣ N ∧ N ≠ 0 := by
    intro d hd
    obtain ⟨hd, factorial_smul_divided_power⟩ := mem_filter.1 hd
    obtain ⟨⟨m, rfl⟩, hN⟩ := Nat.mem_divisors.1 hd
    have projection_intertwines_matrix : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.2 fun ⟨r, hr⟩ => factorial_smul_divided_power (Nat.mem_divisors.2 ⟨⟨r, by rw [hr]; ring⟩, hN⟩)
    exact ⟨(projection_intertwines_matrix.pow_left n).dvd_of_dvd_mul_right h,
      fun h' => factorial_smul_divided_power (Nat.mem_divisors.2 ⟨h', hN⟩), dvd_mul_right d m, hN⟩
  have up : ∀ {a b j j' : ℕ}, p ^ j ∣ a → p ^ j' ∣ b → a / p ^ j = b / p ^ j' → j < j' → a * p ∣ b := by
    intro a b j j' ⟨x, ha⟩ ⟨y, hb⟩ e hj
    subst ha hb
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    rw [e, mul_right_comm, ← pow_succ]
    exact mul_dvd_mul_right (pow_dvd_pow p hj) _
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · simp only [mem_coe, mem_product, mem_range] at hz
    obtain ⟨hd, -, h_le_4383, hN⟩ := key _ hz.1
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd ((pow_dvd_pow p (by omega)).trans hd)).trans h_le_4383, hN⟩
  · obtain ⟨a, j⟩ := z
    obtain ⟨b, j'⟩ := z'
    simp only [mem_coe, mem_product, mem_range] at hz hz' e
    have hd := key _ hz.1
    have hd' := key _ hz'.1
    have hk : p ^ j ∣ a := (pow_dvd_pow p (by omega)).trans hd.1
    have hk' : p ^ j' ∣ b := (pow_dvd_pow p (by omega)).trans hd'.1
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact absurd ((up hk hk' e hl).trans hd'.2.2.1) hd.2.1
    · rw [(Nat.div_left_inj hk hk').1 e]
    · exact absurd ((up hk' hk e.symm hl).trans hd.2.2.1) hd'.2.1

def prime_index_set (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem one_mem_prime_index_set (i : ℕ) : 1 ∈ prime_index_set i :=
  Nat.mem_divisors.2 ⟨one_dvd _, pow_ne_zero _ (Nat.factorial_ne_zero i)⟩
theorem pos_of_mem_prime_index_set {i d : ℕ} (h : d ∈ prime_index_set i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem card_prime_index_window_le {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(natural_index_finset (prime_index_set i) p) * (i + 1) ≤ #(prime_index_set i) :=
  card_prime_index_divisors_le hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

private theorem exists_lipschitz_remainder {q : ℕ} (hq : q ≠ 0) :
    ∃ C m : ℕ, ∀ i ≥ m, #(natural_index_finset (prime_index_set i) q) * (i + 1) ≤ C * #(prime_index_set i) := by
  induction q using induction_on_primes with
  | zero => exact absurd rfl hq
  | one => exact ⟨0, 0, fun i _ => by simp [natural_index_finset]⟩
  | prime_mul p a hp ih =>
    obtain ⟨C, m, h⟩ := ih (right_ne_zero_of_mul hq)
    refine ⟨C + 1, max m p, fun i hi => ?_⟩
    have := Nat.mul_le_mul_right (i + 1) (card_prime_index_mul_le (prime_index_set i) hp.ne_zero a)
    nlinarith [card_prime_index_window_le hp (le_of_max_le_right hi), h i (le_of_max_le_left hi)]

theorem prime_subset_density_zero {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(natural_index_finset (prime_index_set i) q) : ℝ) ≤ δ * #(prime_index_set i) := by
  intro δ hδ
  obtain ⟨C, m, h⟩ := exists_lipschitz_remainder hq
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)] with i hm hi
  have h1 : (#(natural_index_finset (prime_index_set i) q) : ℝ) * (i + 1) ≤ C * #(prime_index_set i) := by exact_mod_cast h i hm
  rw [div_le_iff₀ hδ] at hi
  exact le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) #(prime_index_set i)])
    (by positivity : (0 : ℝ) < i + 1)

theorem eventually_one_le_scaled_card {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(prime_index_set i) := by
  filter_upwards [prime_subset_density_zero two_ne_zero δ hδ] with i hi
  have hN : 0 < i.factorial ^ i := pow_pos (Nat.factorial_pos i) i
  have hmem : i.factorial ^ i ∈ natural_index_finset (prime_index_set i) 2 :=
    mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hN.ne'⟩,
    fun h' => by have := Nat.le_of_dvd hN (Nat.mem_divisors.1 h').1; omega⟩
  exact le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨_, hmem⟩)) hi

def filtration_pair_component (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem mem_filtration_pair_component_iff {F : Finset ℕ} {c : ℕ} : c ∈ filtration_pair_component F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [filtration_pair_component, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    simpa using h
  · exact fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩

def weighted_norm_mul_le (i c : ℕ) : ℝ := 1 / √(#(prime_index_set i) * c.unpair.1)

private theorem weight_sq_eq_reciprocal (i c : ℕ) : weighted_norm_mul_le i c ^ 2 = 1 / (#(prime_index_set i) * c.unpair.1) := by
  rw [weighted_norm_mul_le, div_pow, one_pow, Real.sq_sqrt (by positivity)]
private theorem prime_index_card_pos (i : ℕ) : (0 : ℝ) < #(prime_index_set i) := by
  exact_mod_cast card_pos.2 ⟨1, one_mem_prime_index_set i⟩

theorem sum_squared_weights_eq_card_ratio (i : ℕ) {F : Finset ℕ} (hF : F ⊆ prime_index_set i) :
    ∑ c ∈ filtration_pair_component F, weighted_norm_mul_le i c ^ 2 = #F / #(prime_index_set i) := by
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ => Nat.pair z.1 z.2) ↑(F.sigma range) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h
    rfl
  rw [filtration_pair_component, sum_image hinj, sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have : (a : ℝ) ≠ 0 := by exact_mod_cast (pos_of_mem_prime_index_set (hF ha)).ne'
  have := (prime_index_card_pos i).ne'
  simp only [weight_sq_eq_reciprocal, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul, Nat.cast_one]
  field_simp

theorem weighted_norm_pos {i c : ℕ} (hc : c ∈ filtration_pair_component (prime_index_set i)) : 0 < weighted_norm_mul_le i c := by
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos (prime_index_card_pos i)
    (by exact_mod_cast pos_of_mem_prime_index_set (mem_filtration_pair_component_iff.1 hc).1)))

def exists_eventual_affine_exponent (i : ℕ) : PositiveUnitWeights where
  s := filtration_pair_component (prime_index_set i)
  w := weighted_norm_mul_le i
  pos _ := weighted_norm_pos
  sq := by rw [sum_squared_weights_eq_card_ratio i subset_rfl, div_self (prime_index_card_pos i).ne']

theorem invariant_pair_approximation : PositiveUnitWeights.InvariantPairApproximation exists_eventual_affine_exponent := by
  intro ε hε
  filter_upwards [eventually_one_le_scaled_card (pow_pos hε 2)] with i hi c hc
  have ha : (1 : ℝ) ≤ c.unpair.1 := by exact_mod_cast pos_of_mem_prime_index_set (mem_filtration_pair_component_iff.1 hc).1
  have hN := prime_index_card_pos i
  refine (pow_le_pow_iff_left₀ (weighted_norm_pos hc).le hε.le two_ne_zero).1 ?_
  show weighted_norm_mul_le i c ^ 2 ≤ ε ^ 2
  rw [weight_sq_eq_reciprocal, div_le_iff₀ (by positivity)]
  nlinarith

structure ScaledWeightEmbedding (W : PositiveUnitWeights) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  com_108 : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem eventually_exists_scaled_embedding {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, ScaledWeightEmbedding (exists_eventual_affine_exponent i) q δ T e := by
  filter_upwards [prime_subset_density_zero hq.ne' δ hδ] with i hi
  refine ⟨filtration_pair_component ((prime_index_set i).filter (· * q ∈ prime_index_set i)),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + (z.1 : ℕ)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp_all [mem_filtration_pair_component_iff, exists_eventual_affine_exponent]
  · intro k c hc
    show Nat.pair (c.unpair.1 * q) (c.unpair.2 * q + k) ∈ filtration_pair_component (prime_index_set i)
    obtain ⟨h1, h2⟩ := mem_filtration_pair_component_iff.1 hc
    have h3 := Nat.succ_mul _ q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt h2)
    rw [mem_filtration_pair_component_iff, Nat.unpair_pair]
    exact ⟨(mem_filter.1 h1).2, by have := k.isLt; omega⟩
  · rintro ⟨k, c⟩ ⟨k', c'⟩ h
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
    rw [add_comm, add_comm (c'.unpair.2 * q)] at h2
    have e1 := congrArg (· % q) h2
    have e2 := congrArg (· / q) h2
    simp [Nat.add_mul_div_right _ _ hq, Nat.mod_eq_of_lt, Nat.div_eq_of_lt] at e1 e2
    refine Prod.ext (Fin.ext e1) ?_
    rw [← Nat.pair_unpair c, ← Nat.pair_unpair c', Nat.eq_of_mul_eq_mul_right hq h1, e2]
  · intro k c _
    show weighted_norm_mul_le i _ = weighted_norm_mul_le i c * (1 / √q)
    rw [weighted_norm_mul_le, weighted_norm_mul_le, Nat.unpair_pair, Nat.cast_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
      one_div_mul_one_div]
  · have hsub : (exists_eventual_affine_exponent i).s \ filtration_pair_component ((prime_index_set i).filter (· * q ∈ prime_index_set i)) ⊆
        filtration_pair_component (natural_index_finset (prime_index_set i) q) := by
      intro c hc
      have := mem_sdiff.1 hc
      simp only [exists_eventual_affine_exponent, mem_filtration_pair_component_iff, mem_filter, natural_index_finset] at this ⊢
      tauto
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
    exact (sum_squared_weights_eq_card_ratio i (filter_subset _ _)).trans_le ((div_le_iff₀ (prime_index_card_pos i)).2 hi)

end Ari_102.ConfigurationIndex
