module
public import P.DifferentialCoverTransform_M59972
public import P.ExistsUniformizerAvoidingOtherPrimes_M09789

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.IntegralBasisPrimeParameters

namespace PrimeIdealCriteria
variable {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]

theorem ideal_le_of_le_prime_powers {I J : Ideal R} (hI : I ≠ ⊥)
    (h : ∀ 𝔯 : Ideal R, 𝔯.IsPrime → 𝔯 ≠ ⊥ → ∀ m : ℕ, I ≤ 𝔯 ^ m → J ≤ 𝔯 ^ m) : J ≤ I := by
  classical
  rcases eq_or_ne J ⊥ with rfl | blo_104
  · exact bot_le
  rw [← Ideal.dvd_iff_le, UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI blo_104,
    Multiset.le_iff_count]
  intro 𝔯
  by_cases h_arg_778 : 𝔯 ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hp : Prime 𝔯 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 h_arg_778
    have even_height_reindex := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible hI
    have h_loc_17283 := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible blo_104
    rw [normalize_eq] at even_height_reindex h_loc_17283
    have h1 : 𝔯 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔯 ∣ I :=
      pow_dvd_of_le_emultiplicity (by rw [even_height_reindex])
    have h2 := h 𝔯 (Ideal.isPrime_of_prime hp) hp.ne_zero _ (Ideal.le_of_dvd h1)
    have h3 := le_emultiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 h2)
    rw [h_loc_17283] at h3
    exact_mod_cast h3
  · rw [Multiset.count_eq_zero.2 h_arg_778]
    exact Nat.zero_le _

theorem mem_ideal_pow_iff_le_valuation {𝔯 : Ideal R} {x : R} {m : ℕ} :
    x ∈ 𝔯 ^ m ↔ (m : ℕ∞) ≤ emultiplicity 𝔯 (Ideal.span {x}) := by
  rw [← Ideal.dvd_span_singleton]
  exact ⟨le_emultiplicity_of_pow_dvd, pow_dvd_of_le_emultiplicity⟩

theorem mul_not_mem_prime_pow_succ {𝔯 : Ideal R} (h_arg_778 : Prime 𝔯) {x y : R} {a b : ℕ}
    (hx : x ∉ 𝔯 ^ (a + 1)) (hy : y ∉ 𝔯 ^ (b + 1)) : x * y ∉ 𝔯 ^ (a + b + 1) := by
  rw [mem_ideal_pow_iff_le_valuation] at hx hy ⊢
  rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul h_arg_778]
  generalize emultiplicity 𝔯 (Ideal.span {x}) = u at hx ⊢
  generalize emultiplicity 𝔯 (Ideal.span {y}) = w at hy ⊢
  induction u using ENat.recTopCoe with
  | top => simp at hx
  | coe u =>
    induction w using ENat.recTopCoe with
    | top => simp at hy
    | coe w =>
      norm_cast at hx hy ⊢
      omega

theorem prod_not_mem_prime_pow_succ {ι : Type*} {𝔯 : Ideal R} (h_arg_778 : Prime 𝔯) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∉ 𝔯 ^ (o i + 1)) : ∏ i ∈ s, f i ∉ 𝔯 ^ (∑ i ∈ s, o i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, zero_add, pow_one]
    exact (Ideal.ne_top_iff_one 𝔯).1 (Ideal.isPrime_of_prime h_arg_778).ne_top
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_not_mem_prime_pow_succ h_arg_778 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_mem_ideal_pow_sum {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ 𝔯 ^ o i) : ∏ i ∈ s, f i ∈ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_ideals_le_pow_sum {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (Q : ι → Ideal R) (o : ι → ℕ)
    (h : ∀ i ∈ s, Q i ≤ 𝔯 ^ o i) : ∏ i ∈ s, Q i ≤ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mono (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end PrimeIdealCriteria

open PrimeIdealCriteria

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem uniformizer_power_congruence (q₀ : Nat.Primes) (e n : ℕ) (π : ℕ → 𝓞 L) (h_arg_4339 h_arg_10996 : Ideal (𝓞 L))
    (h₀ : Ideal.absNorm h_arg_4339 = q₀) (h₁ : Ideal.absNorm h_arg_10996 = q₀) (he : 1 ≤ e) (hn : 1 ≤ n)
    (hπ₀ : π 0 ∈ h_arg_4339 ∧ π 0 ∉ h_arg_4339 ^ 2) (hπ₁ : ∀ k, 1 ≤ k → k < n → π k ∈ h_arg_10996 ∧ π k ∉ h_arg_10996 ^ 2)
    (h_arg_9744 : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ h_arg_4339 → π 0 ∉ 𝔯)
    (h_arg_702 : ∀ k, 1 ≤ k → k < n → ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ h_arg_10996 →
      π k ∉ 𝔯) :
    Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n,
        (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k n, π j,
      (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ n}) ≤ (q₀ : ℕ) ^ n := by
  classical
  set s : 𝓞 L := ((q₀ : ℕ) : 𝓞 L) ^ (2 * e) with hs
  set f : ℕ → 𝓞 L := fun k => s ^ k * ∏ j ∈ Finset.Ico k n, π j with hf
  set Q : ℕ → Ideal (𝓞 L) := fun j => if j = 0 then h_arg_4339 else h_arg_10996 with hQ
  have hmem : ∀ j < n, π j ∈ Q j ∧ π j ∉ Q j ^ 2 := by
    intro j hj
    by_cases h : j = 0
    · subst h; simpa [Q] using hπ₀
    · simpa [Q, h] using hπ₁ j (Nat.one_le_iff_ne_zero.2 h) hj
  have hout : ∀ j < n, ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ Q j → π j ∉ 𝔯 := by
    intro j hj 𝔯 h1 h2 h3
    by_cases h : j = 0
    · subst h; exact h_arg_9744 𝔯 h1 h2 (by simpa [Q] using h3)
    · exact h_arg_702 j (Nat.one_le_iff_ne_zero.2 h) hj 𝔯 h1 h2 (by simpa [Q, h] using h3)
  have blo_104 : Ideal.absNorm (∏ j ∈ Finset.range n, Q j) = (q₀ : ℕ) ^ n := by
    rw [map_prod, Finset.prod_congr rfl (g := fun _ => (q₀ : ℕ)) (fun j _ => by
      by_cases h : j = 0 <;> simp [Q, h, h₀, h₁])]
    simp
  have tan_101 : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.prop.ne_zero
  have h_mem_1565 : s ^ n ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have h_exists_139 : ∑ k ∈ Finset.range n, f k ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have hI : Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at h_mem_1565
    exact pow_ne_zero _ (pow_ne_zero _ tan_101) h_mem_1565
  have hle : ∏ j ∈ Finset.range n, Q j ≤ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} := by
    refine ideal_le_of_le_prime_powers hI fun 𝔯 h_arg_778 eva_108 m hm => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    have hp : Prime 𝔯 := Ideal.prime_of_isPrime eva_108 h_arg_778
    have h_loc_15499 : s ^ n ∈ 𝔯 := Ideal.pow_le_self hm0.ne' (hm h_mem_1565)
    have hqr : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 := h_arg_778.mem_of_pow_mem _ (h_arg_778.mem_of_pow_mem _ h_loc_15499)
    set o : ℕ → ℕ := fun j => if 𝔯 = Q j then 1 else 0 with ho
    have h_le_1058 : ∀ j, o j ≤ 1 := fun j => by by_cases h : 𝔯 = Q j <;> simp [o, h]
    have combine_arithmetic_bounds : ∀ j < n, π j ∈ 𝔯 ^ o j := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]; exact (hmem j hj).1
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    have hnot : ∀ j < n, π j ∉ 𝔯 ^ (o j + 1) := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, h]; exact (hmem j hj).2
      · rw [show o j = 0 from if_neg h, zero_add, pow_one]; exact hout j hj 𝔯 h_arg_778 hqr h
    have h_mem_608 : ∀ j, Q j ≤ 𝔯 ^ o j := fun j => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact le_top
    set V := ∑ j ∈ Finset.range n, o j with hV
    have h_loc_5629 : ∀ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := by
      intro k hk
      have val_151 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase hk)
      have analytic_bound_of_normalizer_reduction : k < n := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      have hsk : s ^ k ∈ 𝔯 ^ (2 * e * k) := by
        rw [hs, ← pow_mul]; exact Ideal.pow_mem_pow hqr _
      have hP : ∏ j ∈ Finset.Ico k n, π j ∈ 𝔯 ^ (∑ j ∈ Finset.Ico k n, o j) :=
        prod_mem_ideal_pow_sum _ _ _ _ fun j hj => combine_arithmetic_bounds j (Finset.mem_Ico.1 hj).2
      have hsum : ∑ j ∈ Finset.range k, o j + ∑ j ∈ Finset.Ico k n, o j = V :=
        Finset.sum_range_add_sum_Ico _ analytic_bound_of_normalizer_reduction.le
      have hk : ∑ j ∈ Finset.range k, o j ≤ k := by
        calc ∑ j ∈ Finset.range k, o j ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => h_le_1058 j
          _ = k := by simp
      have h_le_7055 : k + 1 ≤ 2 * e * k := by
        have := Nat.mul_le_mul_right k he
        rw [one_mul] at this
        nlinarith
      refine Ideal.pow_le_pow_right (show V + 1 ≤ 2 * e * k + ∑ j ∈ Finset.Ico k n, o j by omega) ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul hsk hP
    have h_subset_68 : m ≤ V := by
      by_contra hlt
      push_neg at hlt
      have hbe : ∑ k ∈ Finset.range n, f k ∈ 𝔯 ^ (V + 1) := Ideal.pow_le_pow_right hlt (hm h_exists_139)
      have h_mem_588 : ∑ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := Ideal.sum_mem _ h_loc_5629
      have h0 : f 0 ∈ 𝔯 ^ (V + 1) := by
        have := Ideal.sub_mem _ hbe h_mem_588
        rwa [← Finset.add_sum_erase _ f (Finset.mem_range.2 hn), add_sub_cancel_right] at this
      apply prod_not_mem_prime_pow_succ hp (Finset.range n) π o (fun j hj => hnot j (Finset.mem_range.1 hj))
      have eq_zero_of_rat_mul_integral : f 0 = ∏ j ∈ Finset.range n, π j := by
        rw [hf]; simp only [pow_zero, one_mul]; rw [Finset.range_eq_Ico]
      rwa [eq_zero_of_rat_mul_integral] at h0
    calc ∏ j ∈ Finset.range n, Q j ≤ 𝔯 ^ V := prod_ideals_le_pow_sum _ _ _ _ fun j _ => h_mem_608 j
      _ ≤ 𝔯 ^ m := Ideal.pow_le_pow_right h_subset_68
  have hdvd : Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n}) ∣ (q₀ : ℕ) ^ n := by
    rw [← blo_104]; exact map_dvd _ (Ideal.dvd_iff_le.2 hle)
  exact Nat.le_of_dvd (pow_pos q₀.prop.pos _) hdvd

theorem local_order_estimate (b : Module.Basis D ℤ (𝓞 L)) (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (h_loc_21654 : 𝔮.IsPrime)
    (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      basis_coordinate_size b π < (q₀ : ℕ) ^ 2 := by
  obtain ⟨π, h1, h2, h3⟩ := DedekindExtension_1.exists_uniformizer_avoiding_other_primes q₀ 𝔮 h_loc_21654 hq
  haveI : NeZero ((q₀ : ℕ) ^ 2) := ⟨pow_ne_zero _ q₀.prop.ne_zero⟩
  set π' := exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b ((q₀ : ℕ) ^ 2) π)
  have hd : π - π' ∈ Ideal.span {(((q₀ : ℕ) ^ 2 : ℕ) : 𝓞 L)} := by
    rw [← coordinates_mod_eq_zero_iff b, ← coordinates_eq_basis_mod b, map_sub, coordinates_eq_basis_mod, coordinates_eq_basis_mod, basis_coordinates_mod_lift_1, sub_self]
  have h_loc_1026 : ∀ K : Ideal (𝓞 L), ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ K → π - π' ∈ K := fun K hK =>
    (Ideal.span_singleton_le_iff_mem K).2 (by rw [Nat.cast_pow]; exact hK) hd
  have rat_norm_inv_two_le_one : ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ 𝔮 ^ 2 := Ideal.pow_mem_pow hq 2
  have hπ' : π' = π - (π - π') := by ring
  refine ⟨π', ?_, ?_, ?_, residual_coordinate_size_lt b _⟩
  · rw [hπ']; exact 𝔮.sub_mem h1 (Ideal.pow_le_self two_ne_zero (h_loc_1026 _ rat_norm_inv_two_le_one))
  · intro h; exact h2 (by rw [show π = π' + (π - π') by ring]; exact Ideal.add_mem _ h (h_loc_1026 _ rat_norm_inv_two_le_one))
  · intro 𝔯 hr hqr eva_108 h
    exact h3 𝔯 hr hqr eva_108 (by
      rw [show π = π' + (π - π') by ring]
      exact Ideal.add_mem _ h (h_loc_1026 _ (Ideal.pow_le_self two_ne_zero (Ideal.pow_mem_pow hqr 2))))

theorem exists_isolated_uniformizer {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : ResidueRepresentativeBound b c) (q₀ : Nat.Primes)
    (𝔮 : Ideal (𝓞 L)) (h_loc_21654 : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      NumberField.house (π : L) ≤ c ^ 2 * ((q₀ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨π, h1, h2, h3, h4⟩ := local_order_estimate b q₀ 𝔮 h_loc_21654 hq
  refine ⟨π, h1, h2, h3, (hb.house_le_basis_coordinate_size π).trans ?_⟩
  have : (basis_coordinate_size b π : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h4.le
  exact mul_le_mul_of_nonneg_left this (sq_nonneg c)

end com_125.Field.IntegralBasisPrimeParameters
