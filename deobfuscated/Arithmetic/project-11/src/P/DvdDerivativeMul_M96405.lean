import Mathlib
import P.HouseTransformLe_M20366

noncomputable section

namespace ExplicitBounds_1

open Polynomial

section
variable {K : Type} [Field K] {G : K[X][X]}

theorem dvd_derivative_mul {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * jacobian_corrected_partial_derivation G x - (a : K[X][X]) * x * jacobian_corrected_partial_derivation G
      (derivative G))
    (hy : G ∣ derivative G * jacobian_corrected_partial_derivation G y - (b : K[X][X]) * y * jacobian_corrected_partial_derivation G
      (derivative G)) :
    G ∣ derivative G * jacobian_corrected_partial_derivation G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) *
      jacobian_corrected_partial_derivation G (derivative G) := by
  have h : derivative G * jacobian_corrected_partial_derivation G (x * y) -
      ((a + b : ℕ) : K[X][X]) * (x * y) * jacobian_corrected_partial_derivation G (derivative G) =
      (derivative G * jacobian_corrected_partial_derivation G x - (a : K[X][X]) * x * jacobian_corrected_partial_derivation G
        (derivative G)) * y + x * (derivative G * jacobian_corrected_partial_derivation G y -
          (b : K[X][X]) * y * jacobian_corrected_partial_derivation G (derivative G)) := by
    rw [coordinate_derivation_mul_1]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

theorem derivative_zero_locus_identity {x : K[X][X]}
    (hx : G ∣ derivative G * jacobian_corrected_partial_derivation G x - ((1 : ℕ) : K[X][X]) * x * jacobian_corrected_partial_derivation G
      (derivative G)) (k : ℕ) :
    G ∣ derivative G * jacobian_corrected_partial_derivation G (x ^ k) - (k : K[X][X]) * x ^ k * jacobian_corrected_partial_derivation G
      (derivative G) := by
  induction k with
  | zero => simp [coordinate_derivation_one]
  | succ k ih => rw [pow_succ]; exact dvd_derivative_mul ih hx

end

section
variable {K : Type} [Field K]

def truncated_polynomial_update (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

theorem dvd_truncated_derivative_update {G u : K[X][X]} (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * jacobian_corrected_partial_derivation G u - u * jacobian_corrected_partial_derivation G (derivative G))
    (N : ℕ) (Q : K[X][X])
    (hQ : G ∣ truncated_polynomial_update N u (derivative G) Q) :
    G ∣ truncated_polynomial_update N u (derivative G) (house_transform_le Q) := by
  set g := derivative G
  have hu : G ∣ g * jacobian_corrected_partial_derivation G u - ((1 : ℕ) : K[X][X]) * u * jacobian_corrected_partial_derivation G g := by
    simpa using hD
  have h_loc_18451 : G ∣ g * jacobian_corrected_partial_derivation G g - ((1 : ℕ) : K[X][X]) * g * jacobian_corrected_partial_derivation G g := by
    simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ g * jacobian_corrected_partial_derivation G (u ^ i * g ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * g ^ (N - i)) * jacobian_corrected_partial_derivation G g := by
    intro i hi
    have h := dvd_derivative_mul (derivative_zero_locus_identity hu i) (derivative_zero_locus_identity h_loc_18451 (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ jacobian_corrected_partial_derivation G (truncated_polynomial_update N u g Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, coordinate_derivation_mul_1, coordinate_derivation_self, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : g ^ 2 * truncated_polynomial_update N u g (house_transform_le Q) =
      g * jacobian_corrected_partial_derivation G (truncated_polynomial_update N u g Q) -
        (N : K[X][X]) * truncated_polynomial_update N u g Q * jacobian_corrected_partial_derivation G g -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (g * jacobian_corrected_partial_derivation G (u ^ i * g ^ (N - i)) -
          (N : K[X][X]) * (u ^ i * g ^ (N - i)) * jacobian_corrected_partial_derivation G g) := by
    simp only [truncated_polynomial_update, coordinate_derivation_sum, coeff_derivation, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordinate_derivation_mul_1 G (C (Q.coeff i)), coordinate_derivation_constant]
    ring
  have h2 : G ∣ g ^ 2 * truncated_polynomial_update N u g (house_transform_le Q) := by
    rw [key]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _))
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
  exact (hP.dvd_or_dvd h2).resolve_left fun h => hg (hP.dvd_of_dvd_pow h)

theorem div_pow_mul_pow {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

theorem map_homogenized_eval {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X])
    (hg : φ g ≠ 0) (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (truncated_polynomial_update N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [truncated_polynomial_update, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← div_pow_mul_pow (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem coordinate_derivation_update_identity {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]}
    (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * jacobian_corrected_partial_derivation G u - u * jacobian_corrected_partial_derivation G (derivative G))
    (Q : K[X][X]) (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (house_transform_le Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ truncated_polynomial_update Q.natDegree u (derivative G) Q := by
    rw [← hφ, map_homogenized_eval φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (dvd_truncated_derivative_update hP hg hD _ Q h1)
  rw [map_homogenized_eval φ u _ _ hg0 _ (nat_degree_house_transform_le Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end

section

theorem polynomial_divisibility_of_prime_derivative {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {L : Type} [Field L]
    (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G)
    (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * jacobian_corrected_partial_derivation G u - u * jacobian_corrected_partial_derivation G (derivative G))
    (hex : ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    ∃ c : K, G ∣ u - C (C c) * derivative G := by
  classical
  set e := φ u / φ (derivative G) with he
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have hS : ∃ m, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ (φ.comp C) e = 0 := by
    obtain ⟨Q, hQ, wed_100⟩ := hex
    exact ⟨_, Q, hQ, rfl, wed_100⟩
  have stable_subspace_of_commuting_span : ∀ Q : K[X][X], Q ≠ 0 → Q.eval₂ (φ.comp C) e = 0 → Nat.find hS ≤ Q.natDegree :=
    fun Q hQ wed_100 => Nat.find_min' hS ⟨Q, hQ, rfl, wed_100⟩
  have hT : ∃ k, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = Nat.find hS ∧ Q.eval₂ (φ.comp C) e = 0 ∧
      Q.leadingCoeff.natDegree = k := by
    obtain ⟨Q, hQ, hd, wed_100⟩ := Nat.find_spec hS
    exact ⟨_, Q, hQ, hd, wed_100, rfl⟩
  obtain ⟨Q, hQ, hd, wed_100, hk⟩ := Nat.find_spec hT
  have h_loc_24193 : house_transform_le Q = 0 := by
    by_contra h
    have hv' := coordinate_derivation_update_identity φ hφ hP hg hD Q wed_100
    have hd' : (house_transform_le Q).natDegree = Nat.find hS :=
      le_antisymm ((nat_degree_house_transform_le Q).trans hd.le) (stable_subspace_of_commuting_span _ h hv')
    have hlc : (house_transform_le Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, coeff_derivation]
    have eva_108 : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      eva_108 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := Nat.find_min' hT ⟨_, h, hd', hv', rfl⟩
    rw [hlc] at h4
    omega
  obtain ⟨P, hQP⟩ : ∃ P : K[X], Q = P.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      have h : derivative (Q.coeff i) = 0 := by rw [← coeff_derivation, h_loc_24193, coeff_zero]
      rw [coeff_map, coeff_map, constantCoeff_apply,
        ← eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)]⟩
  subst hQP
  rw [natDegree_map_eq_of_injective C_injective] at hd
  rw [eval₂_map] at wed_100
  have hpos : 0 < Nat.find hS := by
    refine Nat.pos_of_ne_zero fun h0 => hQ ?_
    rw [h0] at hd
    rw [eq_C_of_natDegree_eq_zero hd, eval₂_C] at wed_100
    rw [eq_C_of_natDegree_eq_zero hd, hC _ ((hφ _).mp wed_100), Polynomial.map_zero]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp (hd ▸ hpos)).ne'
  have hfac := mul_divByMonic_eq_iff_isRoot.mpr hr
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at wed_100
  rcases mul_eq_zero.mp wed_100 with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    rw [map_sub, map_mul, sub_eq_zero, ← div_eq_iff hg0, ← he]
    exact sub_eq_zero.mp h
  · have hP1 : P /ₘ (X - C r) ≠ 0 := fun h1 =>
      hQ (by rw [← hfac, h1, mul_zero, Polynomial.map_zero])
    have h5 := stable_subspace_of_commuting_span _ ((Polynomial.map_ne_zero_iff C_injective).mpr hP1) (by rwa [eval₂_map])
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have abv_100 := natDegree_divByMonic P (monic_X_sub_C r)
    rw [natDegree_X_sub_C] at abv_100
    omega

theorem exists_nonzero_polynomial_relation_1 {K : Type} [Field K] {G : K[X][X]} (h_monic_17 : G.Monic)
    {L : Type} [Field L]
    (α : AdjoinRoot G →+* L) (a b : K[X][X]) (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' h_monic_17
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G :=
    fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have h_linIndep_60 : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_60
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using congrArg (coeff · (i₀ : ℕ)) h
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have hsum := congrArg α hc
    simp only [map_sum, map_zero, v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul,
      map_pow] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, div_pow_mul_pow hb (Nat.lt_succ_iff.mp i.is_lt), AdjoinRoot.mk_C]

end

theorem exists_scalar_derivative_mod :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
      G ∣ derivative G * jacobian_corrected_partial_derivation G u - u * jacobian_corrected_partial_derivation G (derivative G) →
        ∃ c : K, G ∣ u - C (C c) * derivative G := by
  intro K _ _ _ G u h_monic_17 hirr hD
  have hP : Prime G := hirr.prime
  have exists_weighted_homogeneous_monic_relation : G.natDegree ≠ 0 := fun h => hirr.not_isUnit <| by
    rw [eq_C_of_natDegree_eq_zero h, ← h, h_monic_17.coeff_natDegree, C_1]
    exact isUnit_one
  have hg : ¬ G ∣ derivative G := fun h => by
    have h1 := natDegree_le_of_dvd h fun h0 => exists_weighted_homogeneous_monic_relation (derivative_eq_zero.mp h0)
    have h2 := natDegree_derivative_lt exists_weighted_homogeneous_monic_relation
    omega
  have hC : ∀ q : K[X], G ∣ C q → q = 0 := fun q h => by
    by_contra hq
    have h1 := natDegree_le_of_dvd h (C_ne_zero.mpr hq)
    rw [natDegree_C] at h1
    omega
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hP
  let α : AdjoinRoot G →+* FractionRing (AdjoinRoot G) := algebraMap _ _
  have hφ : ∀ x, (α.comp (AdjoinRoot.mk G)) x = 0 ↔ G ∣ x := fun x => by
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _),
      AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact polynomial_divisibility_of_prime_derivative _ hφ hP hg hC hD (exists_nonzero_polynomial_relation_1 h_monic_17 α u _ hg0)

end ExplicitBounds_1
