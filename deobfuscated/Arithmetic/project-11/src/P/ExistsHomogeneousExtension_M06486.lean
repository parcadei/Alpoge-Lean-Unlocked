import Mathlib

noncomputable section

namespace ExplicitBounds_1

open Polynomial

section
variable {R : Type} [CommRing R]

def atlas_endomorphism : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem weight_one_fin_two (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem support_exponents_add_eq_degree {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  weight_one_fin_two m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

private theorem coeff_eq_zero_of_degree_ne_1 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (support_exponents_add_eq_degree hP h)

private theorem exponent_eq_of_coord_eq {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := support_exponents_add_eq_degree hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

section

theorem binary_support_card_bound {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := support_exponents_add_eq_degree hc hm; simp; omega)
    fun m hm m' hm' h ↦ exponent_eq_of_coord_eq hc (support_exponents_add_eq_degree hc hm') hm 1 h

end

section
variable {R : Type} [CommRing R]

theorem optional_variable_coefficient_formula (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (atlas_endomorphism P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [atlas_endomorphism, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem atlas_coeff_of_homogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (atlas_endomorphism P).coeff (m 1) = P.coeff m := by
  rw [optional_variable_coefficient_formula, Finset.sum_eq_single m
    (fun b hb dedekind_bound_of_eliminant ↦ ite_eq_right fun h ↦ dedekind_bound_of_eliminant (exponent_eq_of_coord_eq hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

theorem exists_coeff_of_homogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (atlas_endomorphism P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := atlas_coeff_of_homogeneous hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [optional_variable_coefficient_formula, coeff_eq_zero_of_degree_ne_1 hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := support_exponents_add_eq_degree hP hb
    omega

theorem homogeneous_ext_of_atlas_eq {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : atlas_endomorphism P = atlas_endomorphism Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← atlas_coeff_of_homogeneous hP m hm,
      ← atlas_coeff_of_homogeneous hQ m hm, h]
  · rw [coeff_eq_zero_of_degree_ne_1 hP hm, coeff_eq_zero_of_degree_ne_1 hQ hm]

theorem eval_zero_one_eq_top_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (atlas_endomorphism P).coeff n := by
  rw [MvPolynomial.eval_eq', optional_variable_coefficient_formula]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := support_exponents_add_eq_degree hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

theorem nat_degree_atlas_endomorphism_le (P : MvPolynomial (Fin 2) R) :
    (atlas_endomorphism P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [optional_variable_coefficient_formula]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem map_atlas_endomorphism {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (atlas_endomorphism P).map f = atlas_endomorphism (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp atlas_endomorphism)
    (g := atlas_endomorphism.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [atlas_endomorphism]) fun i ↦ by fin_cases i <;> simp [atlas_endomorphism]) P

end

section
variable {K : Type} [Field K]

theorem total_degree_le_specialized_degree {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (hei_103 : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (atlas_endomorphism h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [eval_zero_one_eq_top_coeff hΔ] at hei_103
  have eva_108 : h * q ≠ 0 := by rintro h0; simp [h0] at hei_103
  have exists_weighted_homogeneous_monic_relation : (atlas_endomorphism (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((nat_degree_atlas_endomorphism_le _).trans hΔ.totalDegree_le)
      hei_103
  have h_le_3987 := hΔ.totalDegree eva_108
  have hne' : atlas_endomorphism (h * q) ≠ 0 := by rintro h0; simp [h0] at hei_103
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul eva_108)
    (right_ne_zero_of_mul eva_108)] at h_le_3987
  rw [map_mul] at exists_weighted_homogeneous_monic_relation hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at exists_weighted_homogeneous_monic_relation
  have := nat_degree_atlas_endomorphism_le h
  have := nat_degree_atlas_endomorphism_le q
  omega

def exists_homogeneous_extension (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

theorem homogenize_is_homogeneous (k : ℕ) (g : K[X]) : (exists_homogeneous_extension k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

theorem dehomogenize_homogeneous_extension {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    atlas_endomorphism (exists_homogeneous_extension k g) = g := by
  rw [exists_homogeneous_extension, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [atlas_endomorphism, C_mul_X_pow_eq_monomial]

theorem homogenization_dvd_of_dvd {P : MvPolynomial (Fin 2) K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]}
    (hg : g ∣ atlas_endomorphism P) : exists_homogeneous_extension g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : atlas_endomorphism P = 0
  · rw [homogeneous_ext_of_atlas_eq hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have exists_weighted_homogeneous_monic_relation : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (nat_degree_atlas_endomorphism_le P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * exists_homogeneous_extension r.natDegree r,
    homogeneous_ext_of_atlas_eq hP ?_ ?_⟩
  · convert (homogenize_is_homogeneous _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (homogenize_is_homogeneous _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, dehomogenize_homogeneous_extension le_rfl, dehomogenize_homogeneous_extension le_rfl,
      hr]
    simp [atlas_endomorphism]

theorem gcd_endomorphism_degree_bound [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (eva_108 : atlas_endomorphism Δ ≠ 0) :
    (gcd (atlas_endomorphism Φ) (atlas_endomorphism Δ)).natDegree + c < μ := by
  set g := gcd (atlas_endomorphism Φ) (atlas_endomorphism Δ)
  have hg0 : g ≠ 0 := fun h ↦ eva_108 ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : exists_homogeneous_extension g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← dehomogenize_homogeneous_extension (le_refl g.natDegree), h, map_zero]
  have := hR _ (homogenization_dvd_of_dvd hΔ (gcd_dvd_right _ _)) (homogenization_dvd_of_dvd hΦ (gcd_dvd_left _ _))
  rwa [(homogenize_is_homogeneous g.natDegree g).totalDegree hne'] at this

end

section

theorem homogeneous_of_map_homogeneous {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

theorem eval_binary_form_smul {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← support_exponents_add_eq_degree hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

theorem homogeneous_pderiv {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

section
variable {R : Type} [CommRing R]

private theorem aeval_one_x_eq_atlas (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = atlas_endomorphism p :=
  rfl

theorem coeff_aeval_one_x (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [aeval_one_x_eq_atlas, optional_variable_coefficient_formula, Finset.sum_filter, eq_comm]

theorem coeff_eval_first_variable (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

theorem support_eq_of_coordinate_eq {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (lie_bracket_eq_zero_of_ne : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  exponent_eq_of_coord_eq hp (support_exponents_add_eq_degree hp lie_bracket_eq_zero_of_ne) he i h

theorem sum_coeff_filter_eq {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (support_eq_of_coordinate_eq hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

theorem homogeneous_specialization_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (exists_coeff_of_homogeneous hp k)

theorem coeff_aeval_one_x_1 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := atlas_coeff_of_homogeneous hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

theorem dehomogenize_ne_zero_of_homogeneous_1 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, coeff_eval_first_variable,
    sum_coeff_filter_eq hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem nat_degree_dehomogenize_le_of_homogeneous {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeff_eval_first_variable]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := support_exponents_add_eq_degree hp he.1
  omega

end

section

theorem eval_dehomogenize_1 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem aeval_bivariate_specialization {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end ExplicitBounds_1
