module
public import P.SpecializedRootHeightBound_M59607

@[expose] public section

namespace Corollaries_1

open PowerSeries

private theorem bivariate_eq_sum_monomials_1 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    bivariate_of_coeffs D b = ∑ k, MvPolynomial.monomial
      (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) (b k) := by
  unfold bivariate_of_coeffs
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private theorem bivariate_of_coeffs_coeff (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) :
    (bivariate_of_coeffs D b).coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) = b k := by
  rw [bivariate_eq_sum_monomials_1, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
  · simp [MvPolynomial.coeff_monomial]
  · intro k' _ hk'
    rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun h => ?_
    exfalso
    apply hk'
    have h0 : (k'.1 : ℕ) = k.1 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 : (k'.2 : ℕ) = k.2 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem support_exponent_le (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (bivariate_of_coeffs D b).support) (i : Fin 2) : m i ≤ D := by
  classical
  rw [bivariate_eq_sum_monomials_1] at hm
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hk' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hk)
  subst hk'
  have h1 := k.1.is_lt
  have h2 := k.2.is_lt
  fin_cases i <;> simp <;> omega

private theorem degree_of_bivariate_of_coeffs_le (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (i : Fin 2) : (bivariate_of_coeffs D b).degreeOf i ≤ D :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm => support_exponent_le D b hm i

private theorem bivariate_total_degree_bound_1 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (bivariate_of_coeffs D b).totalDegree ≤ 2 * D := by
  unfold bivariate_of_coeffs
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  have h3 := k.1.is_lt
  have h4 := k.2.is_lt
  omega

private theorem bivariate_ne_zero_of_coeffs {D : ℕ} {b : Fin (D + 1) × Fin (D + 1) → ℚ} (hb : b ≠ 0) :
    bivariate_of_coeffs D b ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
  intro h
  apply hk
  rw [← bivariate_of_coeffs_coeff D b k, h]
  simp

private theorem exists_bivariate_coeffs {D : ℕ} {H : MvPolynomial (Fin 2) ℚ}
    (hH : ∀ i, H.degreeOf i ≤ D) : ∃ b, H = bivariate_of_coeffs D b := by
  refine ⟨fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)), ?_⟩
  ext m
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i
    fin_cases i <;> simp
  by_cases h : m 0 ≤ D ∧ m 1 ≤ D
  · have := bivariate_of_coeffs_coeff D
      (fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)))
      (⟨m 0, by omega⟩, ⟨m 1, by omega⟩)
    rw [hm]
    exact this.symm
  · have h1 : m ∉ H.support := fun hs => h ⟨(MvPolynomial.monomial_le_degreeOf 0 hs).trans (hH 0),
      (MvPolynomial.monomial_le_degreeOf 1 hs).trans (hH 1)⟩
    have h2 : m ∉ (bivariate_of_coeffs D fun k =>
        H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ))).support := fun hs =>
      h ⟨support_exponent_le D _ hs 0, support_exponent_le D _ hs 1⟩
    rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

private theorem degree_of_zero_mul {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) : (f * g).degreeOf 0 = f.degreeOf 0 + g.degreeOf 0 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv, ← MvPolynomial.natDegree_finSuccEquiv,
    ← MvPolynomial.natDegree_finSuccEquiv, map_mul, Polynomial.natDegree_mul]
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hf
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hg

private theorem degree_of_mul_eq_add {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (i : Fin 2) :
    (f * g).degreeOf i = f.degreeOf i + g.degreeOf i := by
  fin_cases i
  · exact degree_of_zero_mul hf hg
  · have hr : ∀ q : MvPolynomial (Fin 2) K,
        q.degreeOf 1 = (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q).degreeOf 0 := by
      intro q
      have := MvPolynomial.degreeOf_rename_of_injective (p := q)
        (Equiv.swap (0 : Fin 2) 1).injective 1
      rw [Equiv.swap_apply_right] at this
      exact this.symm
    have hinj := MvPolynomial.rename_injective (R := K) _ (Equiv.swap (0 : Fin 2) 1).injective
    simp only [Fin.mk_one, Fin.isValue]
    rw [hr, hr f, hr g, map_mul]
    exact degree_of_zero_mul ((map_ne_zero_iff _ hinj).mpr hf) ((map_ne_zero_iff _ hinj).mpr hg)

private theorem degree_of_le_of_dvd {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hfg : f ∣ g) (hg : g ≠ 0) (i : Fin 2) : f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨t, rfl⟩ := hfg
  rw [degree_of_mul_eq_add (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

private theorem degree_of_map_le {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial.map f q).degreeOf i ≤ q.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem bivariate_total_degree_map_le {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) : (MvPolynomial.map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem total_degree_pos_of_irreducible {K : Type} [Field K] {q : MvPolynomial (Fin 2) K}
    (hq : Irreducible q) : 0 < q.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  apply hq.not_isUnit
  rw [h0]
  have hc : q.coeff 0 ≠ 0 := by
    intro hc
    rw [hc, map_zero] at h0
    exact hq.ne_zero h0
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private theorem exists_supported_coprime_factorization {K : Type} [Field K] (B : MvPolynomial (Fin 2) K) :
    ∀ F : MvPolynomial (Fin 2) K, F ≠ 0 →
      ∃ G H : MvPolynomial (Fin 2) K, ∃ n : ℕ, F = G * H ∧ G ∣ B ^ n ∧ IsRelPrime H B := by
  intro F
  induction hN : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ N ih =>
  intro hF
  by_cases hrel : IsRelPrime F B
  · exact ⟨1, F, 0, (one_mul F).symm, by simp, hrel⟩
  · obtain ⟨d, h_loc_10630, h_loc_15222, hdu⟩ : ∃ d, d ∣ F ∧ d ∣ B ∧ ¬ IsUnit d := by
      by_contra eva_108
      apply hrel
      intro d h_loc_10630 h_loc_15222
      by_contra hdu
      exact eva_108 ⟨d, h_loc_10630, h_loc_15222, hdu⟩
    have has_matrix_derivative_at_ratio : d ≠ 0 := by
      rintro rfl
      exact hF (zero_dvd_iff.mp h_loc_10630)
    obtain ⟨q, hq, h_loc_3709⟩ := WfDvdMonoid.exists_irreducible_factor hdu has_matrix_derivative_at_ratio
    obtain ⟨F', rfl⟩ := h_loc_3709.trans h_loc_10630
    have hF' : F' ≠ 0 := right_ne_zero_of_mul hF
    have exists_weighted_homogeneous_monic_relation := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hF'
    have hpos := total_degree_pos_of_irreducible hq
    obtain ⟨G, H, n, hGH, h_le_2615, h_le_2196⟩ := ih F'.totalDegree (by omega) F' rfl hF'
    refine ⟨q * G, H, n + 1, by rw [hGH, mul_assoc], ?_, h_le_2196⟩
    rw [pow_succ']
    exact mul_dvd_mul (h_loc_3709.trans h_loc_15222) h_le_2615

private theorem power_divides_right_of_order_bound {K : Type} [Field K] {g h : K⟦X⟧} {M N c : ℕ}
    (hgh : (X : K⟦X⟧) ^ M ∣ g * h) (hg : g ≠ 0) (hc : order g ≤ c) (hNM : N + c ≤ M) :
    (X : K⟦X⟧) ^ N ∣ h := by
  by_cases hh : h = 0
  · rw [hh]
    exact dvd_zero _
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  apply coeff_of_lt_order
  have h1 : (M : ℕ∞) ≤ order (g * h) := nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hgh)
  rw [order_mul] at h1
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hg)
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hh)
  rw [← ha, ← he] at h1
  rw [← ha] at hc
  rw [← he]
  have h2 : M ≤ a + e := by exact_mod_cast h1
  have h3 : a ≤ c := by exact_mod_cast hc
  exact_mod_cast (by omega : m < e)

private theorem bivariate_vanishing_of_high_order {K : Type} [Field K] {v : Fin 2 → K⟦X⟧}
    (wed_100 : ∀ (A : MvPolynomial (Fin 2) K) (δ : ℕ), Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
      (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval v A → MvPolynomial.aeval v A = 0)
    {B' : MvPolynomial (Fin 2) K} (hB' : B' ≠ 0) {δ₀ : ℕ} (hδ₀ : ∀ i, B'.degreeOf i ≤ δ₀) (n : ℕ) :
    ∀ R : MvPolynomial (Fin 2) K, R ∣ B' ^ n → MvPolynomial.aeval v R ≠ 0 →
      order (MvPolynomial.aeval v R) ≤ (60 * δ₀ * R.totalDegree : ℕ) := by
  intro R
  induction hN : R.totalDegree using Nat.strong_induction_on generalizing R with
  | _ N ih =>
  intro h_loc_13832 hR
  have hlo_118 : R ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  by_cases hu : IsUnit R
  · have hcu := PowerSeries.isUnit_iff_constantCoeff.mp (hu.map (MvPolynomial.aeval v))
    have h0 : order (MvPolynomial.aeval v R) = 0 := by
      by_contra eva_108
      exact hcu.ne_zero (order_ne_zero_iff_constCoeff_eq_zero.mp eva_108)
    rw [h0]
    exact bot_le
  · obtain ⟨q, hq, s, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hlo_118
    have hs0 : s ≠ 0 := right_ne_zero_of_mul hlo_118
    rw [map_mul] at hR ⊢
    have h_ne_zero_140 : MvPolynomial.aeval v q ≠ 0 := left_ne_zero_of_mul hR
    have h_ne_zero_617 : MvPolynomial.aeval v s ≠ 0 := right_ne_zero_of_mul hR
    have exists_weighted_homogeneous_monic_relation := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hs0
    have hpos := total_degree_pos_of_irreducible hq
    have h_loc_18040 : q ∣ B' :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_of_dvd_pow
        (dvd_of_mul_right_dvd h_loc_13832)
    have h_loc_14663 : ∀ i, q.degreeOf i ≤ δ₀ := fun i => (degree_of_le_of_dvd h_loc_18040 hB' i).trans (hδ₀ i)
    have hδ : ∀ i, q.degreeOf i ≤ max (q.degreeOf 0) (q.degreeOf 1) := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h_le_2953 : max (q.degreeOf 0) (q.degreeOf 1) ≤ δ₀ := max_le (h_loc_14663 0) (h_loc_14663 1)
    have h_loc_13320 : max (q.degreeOf 0) (q.degreeOf 1) ≤ q.totalDegree :=
      max_le (MvPolynomial.degreeOf_le_totalDegree q 0) (MvPolynomial.degreeOf_le_totalDegree q 1)
    have h_loc_12810 : order (MvPolynomial.aeval v q) ≤
        (60 * max (q.degreeOf 0) (q.degreeOf 1) ^ 2 : ℕ) := by
      by_contra hlt
      rw [not_le] at hlt
      apply h_ne_zero_140
      apply wed_100 q _ hq hδ
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      apply coeff_of_lt_order
      exact lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp hm) hlt
    have h_loc_12579 := ih s.totalDegree (by omega) s rfl (dvd_of_mul_left_dvd h_loc_13832) h_ne_zero_617
    rw [order_mul]
    refine (add_le_add h_loc_12810 h_loc_12579).trans ?_
    rw [← Nat.cast_add, Nat.cast_le, ← hN, exists_weighted_homogeneous_monic_relation]
    have hsq : max (q.degreeOf 0) (q.degreeOf 1) ^ 2 ≤ δ₀ * q.totalDegree := by
      rw [sq]
      exact Nat.mul_le_mul h_le_2953 h_loc_13320
    nlinarith

private theorem ne_zero_of_prime_j_condition {K : Type} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    {j₀ : ℤ} {u : K} (h : prime_j_condition p j₀ u) : u ≠ 0 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rintro rfl
  obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := h
  · have h1 : ((a : K) + b * θ) ^ 4 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b * θ) * h2 + (b : K) ^ 2 * hθ
  · have h1 : ((a : K) + b * θ) ^ 6 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 - a * b + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b - b * θ) * h2 + (b : K) ^ 2 * hθ

private theorem map_power_series_aeval {E L : Type} [Field E] [CharZero E] [Field L] [CharZero L]
    (ι : E →+* L) (v : Fin 2 → E⟦X⟧) (Q : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.map ι (MvPolynomial.aeval v Q) =
      MvPolynomial.aeval (fun i => PowerSeries.map ι (v i)) Q := by
  have h : (PowerSeries.map ι).comp (algebraMap ℚ E⟦X⟧) = algebraMap ℚ L⟦X⟧ := Subsingleton.elim _ _
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact RingHom.congr_fun h q
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private theorem map_translated_series_pair {E L : Type} [Field E] [Field L] (ι : E →+* L) (j₀ : ℤ) (φ : E⟦X⟧) :
    (fun i => PowerSeries.map ι (![C (j₀ : E) + X, C (j₀ : E) + φ] i)) =
      ![C (j₀ : L) + X, C (j₀ : L) + PowerSeries.map ι φ] := by
  funext i
  fin_cases i <;> simp

private theorem prime_j_embedding_condition (h_loc_16179 : matrix_orbit_elliptic_reduction_condition) (h_loc_9807 : weierstrass_arithmetic_hypothesis_2)
    {p : ℕ} (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728)
    {E : Type} [Field E] [CharZero E] (w : E) (hw : w ≠ 0) (comp_inclusion_injective : E →+* ℂ)
    (parabolic_automorphism_and_mul_inv : prime_j_condition p j₀ (comp_inclusion_injective w))
    {K : Type} [Field K] [CharZero K] (h_loc_2795 : E →+* K) {φ : K⟦X⟧} (h_exists_154 : matrix_orbit_condition (j₀ : K) (h_loc_2795 w) φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  obtain ⟨P, -, hP⟩ := h_loc_16179 j₀ hj
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E⟦X⟧, ∀ n, coeff n ψ =
      Polynomial.aeval w (P n) / ((6 * (3 * n + 1).factorial : ℕ) : E) ^ (100 * n) :=
    ⟨PowerSeries.mk _, fun n => coeff_mk _ _⟩
  have hcoe : ∀ (L : Type) [Field L] [CharZero L] (ι : E →+* L) (n : ℕ),
      coeff n (PowerSeries.map ι ψ) =
        Polynomial.aeval (ι w) (P n) / ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) := by
    intro L _ _ ι n
    rw [coeff_map, hψ, map_div₀, map_pow, map_natCast]
    congr 1
    exact (Polynomial.aeval_algHom_apply ι.toIntAlgHom w (P n)).symm
  have eva_108 : ∀ (L : Type) [Field L] [CharZero L] (n : ℕ),
      ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) ≠ 0 :=
    fun L _ _ n => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))
  have is_unit_of_matrix_base_change : PowerSeries.map h_loc_2795 ψ = φ := by
    have hc := (hP K (h_loc_2795 w) φ ((map_ne_zero h_loc_2795).mpr hw)).mp h_exists_154
    ext n
    rw [hcoe K h_loc_2795 n, div_eq_iff (eva_108 K n), ← hc n, mul_comm]
  have h_loc_12567 : matrix_orbit_condition ((j₀ : ℤ) : ℂ) (comp_inclusion_injective w) (PowerSeries.map comp_inclusion_injective ψ) := by
    refine (hP ℂ (comp_inclusion_injective w) _ ((map_ne_zero comp_inclusion_injective).mpr hw)).mpr fun n => ?_
    rw [hcoe ℂ comp_inclusion_injective n, mul_div_cancel₀ _ (eva_108 ℂ n)]
  intro h0
  have hE : MvPolynomial.aeval ![C (j₀ : E) + X, C (j₀ : E) + ψ] Q = 0 := by
    apply PowerSeries.map_injective h_loc_2795 h_loc_2795.injective
    rw [map_zero, map_power_series_aeval, map_translated_series_pair, is_unit_of_matrix_base_change, h0]
  have hC := congrArg (PowerSeries.map comp_inclusion_injective) hE
  rw [map_power_series_aeval, map_translated_series_pair, map_zero] at hC
  have one_sub_commutes_ad : MvPolynomial.map (algebraMap ℚ ℂ) Q ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne hQ
  apply h_loc_9807 p j₀ (comp_inclusion_injective w) (PowerSeries.map comp_inclusion_injective ψ) (MvPolynomial.map (algebraMap ℚ ℂ) Q) hp five_le_prime_1 parabolic_automorphism_and_mul_inv
    h_loc_12567 one_sub_commutes_ad ((degree_of_map_le _ Q 1).trans hQp)
  rw [MvPolynomial.aeval_map_algebraMap]
  exact hC

private theorem orbit_series_vanishing_criterion (h_loc_16179 : matrix_orbit_elliptic_reduction_condition) (h_loc_9807 : weierstrass_arithmetic_hypothesis_2)
    {p : ℕ} (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {u : K}
    {φ : K⟦X⟧} (hm : prime_j_condition p j₀ u) (h_exists_154 : matrix_orbit_condition (j₀ : K) u φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  have hu := ne_zero_of_prime_j_condition hp hm
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hua⟩ | ⟨rfl, hθ, hab, hua⟩⟩ := hm
  · have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg x]
    have : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    let h_loc_2795 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let comp_inclusion_injective : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) Complex.I (by simp)
    let w : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 4 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 2
    have h_le_3285 : h_loc_2795 w = u := by
      simp only [w, h_loc_2795, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← h_le_3285, h, map_zero]
    refine prime_j_embedding_condition h_loc_16179 h_loc_9807 hp five_le_prime_1 (Or.inr rfl) w hw comp_inclusion_injective ?_ h_loc_2795
      (h_le_3285 ▸ h_exists_154) hQ hQp
    refine ⟨a, b, Complex.I, Or.inl ⟨rfl, by simp, hab, ?_⟩⟩
    simp only [w, comp_inclusion_injective, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp
  · have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg (2 * x + 1)]
    have : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
      have h3 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
      refine ⟨Complex.exp (2 * Real.pi * Complex.I / 3), ?_⟩
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h3
      linear_combination h3
    let h_loc_2795 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let comp_inclusion_injective : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) ω (by simpa using hω)
    let w : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 6 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 3
    have h_le_3285 : h_loc_2795 w = u := by
      simp only [w, h_loc_2795, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← h_le_3285, h, map_zero]
    refine prime_j_embedding_condition h_loc_16179 h_loc_9807 hp five_le_prime_1 (Or.inl rfl) w hw comp_inclusion_injective ?_ h_loc_2795
      (h_le_3285 ▸ h_exists_154) hQ hQp
    refine ⟨a, b, ω, Or.inr ⟨rfl, hω, hab, ?_⟩⟩
    simp only [w, comp_inclusion_injective, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp

private def polynomial_degree_bound_56 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem polynomial_parameter_lower_bound (k : ℕ) (hk : 5 ≤ k) : 2 * 10 ^ 8 ≤ polynomial_degree_bound_56 k := by
  unfold polynomial_degree_bound_56
  have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 2 * 10 ^ 8 ≤ 2 ^ 2 ^ 5 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private theorem prime_lower_bound_of_degree_bound {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : 2 * 10 ^ 8 ≤ p := by
  have h : weierstrass_degree_bound_1 = polynomial_degree_bound_56 160 := rfl
  rw [h] at hp
  have := polynomial_parameter_lower_bound 160 (by norm_num)
  omega

theorem bivariate_polynomial_criterion_1 : number_field_prime_condition_11 := by
  intro h_loc_16179 h_loc_9807 h_loc_2456 h_loc_7251 h_loc_21243 p B hp hpc hB h_loc_8252
  have h_le_3883 := prime_lower_bound_of_degree_bound hpc
  obtain ⟨A, -, hA⟩ := h_loc_21243 h_loc_16179 h_loc_7251 p (2 * 10 ^ 8) (8 * 10 ^ 15) hp hpc (by norm_num)
    (by norm_num)
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, h_loc_5200⟩ : ∃ b : Fin (2 * 10 ^ 8 + 1) × Fin (2 * 10 ^ 8 + 1) → ℚ,
      b ≠ 0 ∧ Matrix.mulVec (A.map (Int.cast : ℤ → ℚ)) b = 0 := by
    have exists_det_difference_representation := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (A.map (Int.cast : ℤ → ℚ)).mulVecLin) (by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
        simp only [Fintype.card_prod, Fintype.card_fin]
        norm_num)
    obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear⟩ := (Submodule.ne_bot_iff _).mp exists_det_difference_representation
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb
    exact ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩
  have hF0 := bivariate_ne_zero_of_coeffs analytic_polynomial_condition_of_special_linear
  have h_loc_24514 := (hA b).mp h_loc_5200
  obtain ⟨G, H, n, h_arg_12669, h_le_2615, h_le_2196⟩ :=
    exists_supported_coprime_factorization B (bivariate_of_coeffs (2 * 10 ^ 8) b) hF0
  have hne_106 : G ≠ 0 := left_ne_zero_of_mul (h_arg_12669 ▸ hF0)
  have h_loc_23403 : G ∣ bivariate_of_coeffs (2 * 10 ^ 8) b := ⟨H, h_arg_12669⟩
  have h_loc_9366 : H ∣ bivariate_of_coeffs (2 * 10 ^ 8) b := ⟨G, by rw [h_arg_12669, mul_comm]⟩
  obtain ⟨b', hb'⟩ := exists_bivariate_coeffs fun i =>
    (degree_of_le_of_dvd h_loc_9366 hF0 i).trans (degree_of_bivariate_of_coeffs_le _ b i)
  refine ⟨b', ?_, hb' ▸ h_le_2196⟩
  rw [← hb']
  intro K _ _ j₀ u φ hm h_exists_154
  have h_monic_23 := h_loc_24514 K j₀ u φ hm h_exists_154
  rw [h_arg_12669, map_mul] at h_monic_23
  have hlo_121 : G.degreeOf 1 ≤ p :=
    ((degree_of_le_of_dvd h_loc_23403 hF0 1).trans (degree_of_bivariate_of_coeffs_le _ b 1)).trans h_le_3883
  have hGK := orbit_series_vanishing_criterion h_loc_16179 h_loc_9807 hp (by omega) hm h_exists_154 hne_106 hlo_121
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, ⟨h, -⟩ | ⟨h, -⟩⟩ := hm
    · exact Or.inr h
    · exact Or.inl h
  have hu := ne_zero_of_prime_j_condition hp hm
  have hB' : MvPolynomial.map (algebraMap ℚ K) B ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ K).injective).ne hB
  have h_loc_18585 : MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ]
      (MvPolynomial.map (algebraMap ℚ K) G) ≠ 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hGK
  have h_loc_11950 := bivariate_vanishing_of_high_order (fun A δ hA hδ => h_loc_2456 K j₀ u φ A δ hj hu h_exists_154 hA hδ) hB'
    (δ₀ := 10 ^ 5) (fun i => ((degree_of_map_le _ B i).trans (h_loc_8252 i).le)) n
    (MvPolynomial.map (algebraMap ℚ K) G)
    (by rw [← map_pow]; exact map_dvd _ h_le_2615) h_loc_18585
  rw [MvPolynomial.aeval_map_algebraMap] at h_loc_11950
  have h_le_3987 : (MvPolynomial.map (algebraMap ℚ K) G).totalDegree ≤ 2 * (2 * 10 ^ 8) :=
    ((bivariate_total_degree_map_le _ G).trans (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h_loc_23403 hF0)).trans
      (bivariate_total_degree_bound_1 _ b)
  refine power_divides_right_of_order_bound h_monic_23 hGK (h_loc_11950.trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ h_le_3987))) ?_
  norm_num

end Corollaries_1
