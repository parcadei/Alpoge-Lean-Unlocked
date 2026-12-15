module
public import P.SizeModByMonicLe_M31713
public import P.CoeffSwapCoeff_M35508
public import P.EffectiveFormBoundMono_M15473
public import P.LocalFactorCongruence_M33268

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def indexed_coordinate_family_condition (ν : WeightedRingFiltration R) (s : ℕ) (π : R →+* A) (φ : R →+* B) : Prop := ∀ r, ν.size r ≤ s → φ r = 0 → π r = 0

private def polynomial_degree_transform_1 (n : ℕ) (P : R[X]) : R[X] := X ^ n + ∑ j ∈ Finset.range n, C (P.coeff j) * X ^ j

private theorem coeff_monic_truncation (n k : ℕ) (P : R[X]) :
    (polynomial_degree_transform_1 n P).coeff k = (if k = n then 1 else 0) + if k < n then P.coeff k else 0 := by
  simp only [polynomial_degree_transform_1, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]

private theorem degree_bound_truncation (n : ℕ) (P : R[X]) : coeff_eq_one_and_nat_degree_le n (polynomial_degree_transform_1 n P) := by
  refine ⟨by simp [coeff_monic_truncation], ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [coeff_monic_truncation, show k ≠ n by omega, show ¬k < n by omega]

private theorem map_truncation_of_degree_bound {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} {P : R[X]} (hm : coeff_eq_one_and_nat_degree_le n (P.map f)) :
    (polynomial_degree_transform_1 n P).map f = P.map f := by
  ext k
  rw [coeff_map, coeff_monic_truncation, coeff_map]
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [hk, hk.ne]
  · rw [← coeff_map, hm.1]
    simp
  · rw [← coeff_map, coeff_eq_zero_of_natDegree_lt (hm.2.trans_lt hk)]
    simp [hk.ne', show ¬k < n by omega]

private theorem map_bivariate_coeff_sum {S : Type} [CommRing S] (f : R →+* S) {d : ℕ} (L : degree_polynomial_data d → R)
    (u : R[X][Y]) : ∑ q, f (L q) * bivariate_coeff_1 d (u.map (mapRingHom f)) q = f (∑ q, L q * bivariate_coeff_1 d u q) := by
  simp [bivariate_coeff_1, coeff_map, map_sum]

private theorem map_indicator_one {S : Type} [CommRing S] (f : R →+* S) (p : Prop) [Decidable p] :
    f (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

namespace indexed_coordinate_family_condition

variable {ν : WeightedRingFiltration R} {π : R →+* A} {φ : R →+* B}

theorem mono {s s' : ℕ} (h : indexed_coordinate_family_condition ν s π φ) (hs : s' ≤ s) : indexed_coordinate_family_condition ν s' π φ := fun r hr => h r (hr.trans hs)

variable {G : ℕ → ℕ} (hG : Num_100 G) {i j b n : ℕ}
include hG

theorem exists_prime_le_of_derivative_det_not_mem (h : indexed_coordinate_family_condition ν (G^[j] b) π φ) (hij : i ≤ j) : indexed_coordinate_family_condition ν (G^[i] b) π φ :=
  h.mono (hG.iterate_le_size_add_mul hij le_rfl)

theorem eq (h : indexed_coordinate_family_condition ν (G^[i + 1] b) π φ) {x y : R} (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b)
    (hxy : φ x = φ y) : π x = π y := by
  have hxy' := h (x - y) (ν.functional_sub_le_of_replacement hG hx hy) (by rw [map_sub, hxy, sub_self])
  rwa [map_sub, sub_eq_zero] at hxy'

theorem map_pow_and_aeval_of_map_mul_right (h : indexed_coordinate_family_condition ν (G^[i + 1] b) π φ) : indexed_coordinate_family_condition ν.map_pow_and_aeval_of_map_mul_right (G^[i] b) (mapRingHom π) (mapRingHom φ) := by
  intro p hp hφ
  ext k
  rw [coe_mapRingHom, coeff_map, coeff_zero]
  refine h _ (ν.exp_bound_of_scale_separation hG hp k) ?_
  have hk := congrArg (fun r : B[X] => r.coeff k) hφ
  simpa [coeff_map] using hk

theorem power_series_difference_eq_partial_sum (h : indexed_coordinate_family_condition ν (G^[i + 2] b) π φ) {p q : R[X]} (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b)
    (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) (hpq : p.map φ = q.map φ) : p.map π = q.map π := by
  have hk := (h.map_pow_and_aeval_of_map_mul_right hG (i := i + 1)).eq hG hp hq (by simpa using hpq)
  simpa using hk

theorem minpoly_nat_degree_le_of_size (h : indexed_coordinate_family_condition ν (G^[i + 1] b) π φ) {q : R[X]} (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b)
    (hn : (q.map φ).natDegree ≤ n) : (q.map π).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hn ⊢
  intro N hN
  rw [coeff_map]
  refine h _ (ν.exp_bound_of_scale_separation hG hq N) ?_
  rw [← coeff_map]
  exact hn N hN

theorem projective_coordinate_polynomial_bound (h : indexed_coordinate_family_condition ν (G^[i + 2] b) π φ) {q : R[X]} (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b)
    (hn : coeff_eq_one_and_nat_degree_le n (q.map φ)) : coeff_eq_one_and_nat_degree_le n (q.map π) := by
  refine ⟨?_, (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 1) (by omega)).minpoly_nat_degree_le_of_size hG hq hn.2⟩
  have hk := h.eq hG (i := i + 1) (ν.exp_bound_of_scale_separation hG hq n) (ν.one_le_log_norm_discr_sum hG) (by rw [← coeff_map, hn.1, map_one])
  rw [coeff_map, hk, map_one]

theorem polynomial_condition_descends (h : indexed_coordinate_family_condition ν (G^[i + 3] b) π φ) {l q : R[X]} (hl : ν.map_pow_and_aeval_of_map_mul_right.size l ≤ G^[i] b)
    (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) (hn : polynomial_degree_relation n (l.map φ) (q.map φ)) :
    polynomial_degree_relation n (l.map π) (q.map π) := by
  unfold polynomial_degree_relation at hn ⊢
  rw [← Polynomial.map_mul, coeff_map] at hn ⊢
  have hk := h.eq hG (i := i + 2) (ν.exp_bound_of_scale_separation hG (ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG hl hq) n) (ν.one_le_log_norm_discr_sum hG) (by rw [hn, map_one])
  rw [hk, map_one]

theorem dvd_of_monic_specialization (h : indexed_coordinate_family_condition ν (G^[i + 9] b) π φ) {P E : R[X]} (hm : P.Monic) (hP : ν.map_pow_and_aeval_of_map_mul_right.size P ≤ G^[i] b)
    (hE : ν.map_pow_and_aeval_of_map_mul_right.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) : P.map π ∣ E.map π := by
  have hk := h.map_pow_and_aeval_of_map_mul_right hG (i := i + 8) (E %ₘ P) (ν.size_mod_by_monic_le hG hE hP) (by
    rw [coe_mapRingHom, map_modByMonic _ hm]
    exact (modByMonic_eq_zero_iff_dvd (hm.map _)).2 hd)
  rw [coe_mapRingHom, map_modByMonic _ hm] at hk
  exact (modByMonic_eq_zero_iff_dvd (hm.map _)).1 hk

theorem map_dvd_of_map_dvd (h : indexed_coordinate_family_condition ν (G^[i + 14] b) π φ) {P E : R[X]} (hm : coeff_eq_one_and_nat_degree_le n (P.map φ)) (hn : n ≤ G^[i] b)
    (hP : ν.map_pow_and_aeval_of_map_mul_right.size P ≤ G^[i] b) (hE : ν.map_pow_and_aeval_of_map_mul_right.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) :
    P.map π ∣ E.map π := by
  have hπ : coeff_eq_one_and_nat_degree_le n (P.map π) := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 2) (by omega)).projective_coordinate_polynomial_bound hG hP hm
  have hP' : ν.map_pow_and_aeval_of_map_mul_right.size (polynomial_degree_transform_1 n P) ≤ G^[i + 2] b := by
    refine ν.size_le_of_degree_coeff_le hG (i := i + 1) ((degree_bound_truncation n P).2.trans (hG.up hn (by omega))) fun k => ?_
    rw [coeff_monic_truncation]
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [hk, hk.ne] using ν.exp_bound_of_scale_separation hG hP k
    · simp
    · simp [hk.ne', show ¬k < n by omega]
  have hd' := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 11) (by omega)).dvd_of_monic_specialization hG (i := i + 2) (degree_bound_truncation n P).monic_of_monic_specializations hP'
    (hG.up hE (by omega)) (by rwa [map_truncation_of_degree_bound φ hm])
  rwa [map_truncation_of_degree_bound π hπ] at hd'

theorem map_dvd_of_size_bound (h : indexed_coordinate_family_condition ν (G^[i + 10] b) π φ) {P E : R[X][Y]} (hm : P.Monic) (hP : ν.energy_gap_le_perturbed_norm_sq.size P ≤ G^[i] b)
    (hE : ν.energy_gap_le_perturbed_norm_sq.size E ≤ G^[i] b) (hd : P.map (mapRingHom φ) ∣ E.map (mapRingHom φ)) :
    P.map (mapRingHom π) ∣ E.map (mapRingHom π) := by
  exact (h.map_pow_and_aeval_of_map_mul_right hG (i := i + 9)).dvd_of_monic_specialization hG hm hP hE hd

theorem linear_combination_size_bound (h : indexed_coordinate_family_condition ν (G^[i + 6] b) π φ) {α : Type} [DecidableEq α] {d : ℕ} {L : α → degree_polynomial_data d → R}
    {v : α → R[X][Y]} (hd : d ≤ G^[i] b) (hL : ∀ a t, ν.size (L a t) ≤ G^[i] b)
    (wed_100 : ∀ a, ν.energy_gap_le_perturbed_norm_sq.size (v a) ≤ G^[i] b)
    (hφ : coefficient_family_condition (fun a t => φ (L a t)) fun a => (v a).map (mapRingHom φ)) :
    coefficient_family_condition (fun a t => π (L a t)) fun a => (v a).map (mapRingHom π) := by
  intro a c
  have hcard : (Finset.univ : Finset (degree_polynomial_data d)).card ≤ G^[i + 4] b :=
    hG.up (hG.univ_card_le_iterate (hG.degree_data_card_le_iterate hd)) (by omega)
  have hx : ν.size (∑ q, L a q * bivariate_coeff_1 d (v c) q) ≤ G^[i + 5] b :=
    ν.bound_of_disjoint_prime_supports hG (i := i + 4) hcard fun q _ => ν.mat_101 hG (i := i + 3) (hG.up (hL a q) (by omega))
      (hG.up (ν.bivariate_coeff_size_le hG (wed_100 c) q) (by omega))
  have hy : ν.size (if a = c then (1 : R) else 0) ≤ G^[i + 5] b := ν.size_ite_le hG (ν.one_le_log_norm_discr_sum hG) (ν.nonneg_of_filtration_level hG)
  have hxy := h.eq hG (i := i + 5) hx hy (by rw [← map_bivariate_coeff_sum, map_indicator_one]; exact hφ a c)
  show ∑ q, π (L a q) * bivariate_coeff_1 d ((v c).map (mapRingHom π)) q = if a = c then 1 else 0
  rw [map_bivariate_coeff_sum, hxy, map_indicator_one]

end indexed_coordinate_family_condition

section Relations
variable {ι : Type} (t : ι → B) (s : ℕ)

def integral_polynomial_family : Set (MvPolynomial ι ℤ) := {q | Bounded_1 s q ∧ MvPolynomial.aeval t q = 0}

theorem aeval_eq_zero_of_mem_relation_span_1 : ∀ q ∈ Ideal.span (integral_polynomial_family t s), MvPolynomial.aeval t q = 0 := by
  intro q hq
  have hle : Ideal.span (integral_polynomial_family t s) ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B) :=
    Ideal.span_le.2 fun r hr => RingHom.mem_ker.2 hr.2
  exact RingHom.mem_ker.1 (hle hq)

theorem relation_span_le_ker_aeval : indexed_coordinate_family_condition (integer_polynomial_filtration ι) s (Ideal.Quotient.mk (Ideal.span (integral_polynomial_family t s)))
    (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom := by
  intro r hr hφ
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨size_le_iff_bounded.1 hr, hφ⟩)

end Relations

end w_arith.scalar_extension_condition_1
