import P.PolynomialBoundTransform_M43338

noncomputable section
namespace w_arith.D
open Polynomial

section arithmetic_dedekind_polynomial_condition
variable {K : Type} [Field K]

theorem coeff_transform_eq_derivative (u : K[X][X]) (n : ℕ) : (polynomial_bound_transform u).coeff n = derivative (u.coeff n) := by
  simp only [polynomial_bound_transform, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

theorem polynomial_bound_transform_zero : polynomial_bound_transform (0 : K[X][X]) = 0 :=
  Polynomial.ext fun n => by rw [coeff_transform_eq_derivative, coeff_zero, derivative_zero]

theorem polynomial_bound_transform_add (a b : K[X][X]) : polynomial_bound_transform (a + b) = polynomial_bound_transform a + polynomial_bound_transform b :=
  Polynomial.ext fun n => by simp only [coeff_transform_eq_derivative, coeff_add, derivative_add]

theorem polynomial_transform_mul (a b : K[X][X]) : polynomial_bound_transform (a * b) = polynomial_bound_transform a * b + a * polynomial_bound_transform b :=
  Polynomial.ext fun n => by
    simp only [coeff_transform_eq_derivative, coeff_add, coeff_mul, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem bound_transform_constant_eq_derivative (q : K[X]) : polynomial_bound_transform (C q) = C (derivative q) :=
  Polynomial.ext fun n => by
    rw [coeff_transform_eq_derivative, coeff_C, coeff_C]
    split_ifs <;> simp

theorem nat_degree_transform_le (Q : K[X][X]) : (polynomial_bound_transform Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    rw [coeff_transform_eq_derivative, coeff_eq_zero_of_natDegree_lt hN, derivative_zero]

variable (G : K[X][X])

theorem tangent_derivation_add (a b : K[X][X]) : polynomial_zero_locus_definable G (a + b) = polynomial_zero_locus_definable G a + polynomial_zero_locus_definable G b := by
  simp only [polynomial_zero_locus_definable, polynomial_bound_transform_add, derivative_add]; ring

theorem tangent_derivation_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    polynomial_zero_locus_definable G (∑ i ∈ s, f i) = ∑ i ∈ s, polynomial_zero_locus_definable G (f i) :=
  map_sum (AddMonoidHom.mk' (polynomial_zero_locus_definable G) (tangent_derivation_add G)) f s

theorem polynomial_derivation_mul (a b : K[X][X]) : polynomial_zero_locus_definable G (a * b) = polynomial_zero_locus_definable G a * b + a * polynomial_zero_locus_definable G b := by
  simp only [polynomial_zero_locus_definable, polynomial_transform_mul, derivative_mul]; ring

theorem polynomial_derivation_constant (q : K[X]) : polynomial_zero_locus_definable G (C q) = derivative G * C (derivative q) := by
  simp only [polynomial_zero_locus_definable, bound_transform_constant_eq_derivative, derivative_C]; ring

theorem tangent_derivation_one_eq_zero : polynomial_zero_locus_definable G 1 = 0 := by
  simpa using polynomial_derivation_constant G 1

theorem tangent_derivation_self_eq_zero : polynomial_zero_locus_definable G G = 0 := by
  simp only [polynomial_zero_locus_definable]; ring

variable {G}

theorem dvd_derivative_mul {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * polynomial_zero_locus_definable G x - (a : K[X][X]) * x * polynomial_zero_locus_definable G (derivative G))
    (hy : G ∣ derivative G * polynomial_zero_locus_definable G y - (b : K[X][X]) * y * polynomial_zero_locus_definable G (derivative G)) :
    G ∣ derivative G * polynomial_zero_locus_definable G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * polynomial_zero_locus_definable G (derivative G) := by
  have h : derivative G * polynomial_zero_locus_definable G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * polynomial_zero_locus_definable G (derivative G) =
      (derivative G * polynomial_zero_locus_definable G x - (a : K[X][X]) * x * polynomial_zero_locus_definable G (derivative G)) * y +
        x * (derivative G * polynomial_zero_locus_definable G y - (b : K[X][X]) * y * polynomial_zero_locus_definable G (derivative G)) := by
    rw [polynomial_derivation_mul]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

theorem derivative_zero_locus_identity {x : K[X][X]}
    (hx : G ∣ derivative G * polynomial_zero_locus_definable G x - ((1 : ℕ) : K[X][X]) * x * polynomial_zero_locus_definable G (derivative G)) (k : ℕ) :
    G ∣ derivative G * polynomial_zero_locus_definable G (x ^ k) - (k : K[X][X]) * x ^ k * polynomial_zero_locus_definable G (derivative G) := by
  induction k with
  | zero => simp [tangent_derivation_one_eq_zero]
  | succ k ih => rw [pow_succ]; exact dvd_derivative_mul ih hx

end arithmetic_dedekind_polynomial_condition

section Homogenize
variable {K : Type} [Field K]

def truncated_polynomial_update (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

theorem dvd_truncated_update_of_relation {G u : K[X][X]} (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * polynomial_zero_locus_definable G u - u * polynomial_zero_locus_definable G (derivative G)) (N : ℕ) (Q : K[X][X])
    (hQ : G ∣ truncated_polynomial_update N u (derivative G) Q) :
    G ∣ truncated_polynomial_update N u (derivative G) (polynomial_bound_transform Q) := by
  have hu : G ∣ derivative G * polynomial_zero_locus_definable G u - ((1 : ℕ) : K[X][X]) * u * polynomial_zero_locus_definable G (derivative G) := by
    simpa using hD
  have h_loc_18451 : G ∣ derivative G * polynomial_zero_locus_definable G (derivative G) -
      ((1 : ℕ) : K[X][X]) * derivative G * polynomial_zero_locus_definable G (derivative G) := by simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ derivative G * polynomial_zero_locus_definable G (u ^ i * derivative G ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * polynomial_zero_locus_definable G (derivative G) := by
    intro i hi
    have h := dvd_derivative_mul (derivative_zero_locus_identity hu i) (derivative_zero_locus_identity h_loc_18451 (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ polynomial_zero_locus_definable G (truncated_polynomial_update N u (derivative G) Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, polynomial_derivation_mul, tangent_derivation_self_eq_zero, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : derivative G ^ 2 * truncated_polynomial_update N u (derivative G) (polynomial_bound_transform Q) =
      derivative G * polynomial_zero_locus_definable G (truncated_polynomial_update N u (derivative G) Q) -
        (N : K[X][X]) * truncated_polynomial_update N u (derivative G) Q * polynomial_zero_locus_definable G (derivative G) -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (derivative G * polynomial_zero_locus_definable G (u ^ i * derivative G ^ (N - i)) -
          (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * polynomial_zero_locus_definable G (derivative G)) := by
    simp only [truncated_polynomial_update, tangent_derivation_sum, coeff_transform_eq_derivative, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polynomial_derivation_mul G (C (Q.coeff i)), polynomial_derivation_constant]
    ring
  have h2 : G ∣ derivative G ^ 2 * truncated_polynomial_update N u (derivative G) (polynomial_bound_transform Q) := by
    rw [key]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _) ?_)
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _
  rcases hP.dvd_or_dvd h2 with h | h
  · exact absurd (hP.dvd_of_dvd_pow h) hg
  · exact h

theorem div_pow_mul_pow {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  have hn : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hn, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

theorem map_homogenized_eval {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X]) (hg : φ g ≠ 0)
    (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (truncated_polynomial_update N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [truncated_polynomial_update, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← div_pow_mul_pow (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem truncated_update_relation_mod_prime {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]}
    (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * polynomial_zero_locus_definable G u - u * polynomial_zero_locus_definable G (derivative G)) (Q : K[X][X])
    (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (polynomial_bound_transform Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ truncated_polynomial_update Q.natDegree u (derivative G) Q := by
    rw [← hφ, map_homogenized_eval φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (dvd_truncated_update_of_relation hP hg hD _ Q h1)
  rw [map_homogenized_eval φ u _ (polynomial_bound_transform Q) hg0 _ (nat_degree_transform_le Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end Homogenize

section Kernel

theorem polynomial_divisibility_of_prime_derivative {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {L : Type} [Field L]
    (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G)
    (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * polynomial_zero_locus_definable G u - u * polynomial_zero_locus_definable G (derivative G))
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
  have h_loc_19827 : ∀ Q' : K[X][X], Q' ≠ 0 → Q'.natDegree = Nat.find hS → Q'.eval₂ (φ.comp C) e = 0 →
      Nat.find hT ≤ Q'.leadingCoeff.natDegree :=
    fun Q' h1 h2 h3 => Nat.find_min' hT ⟨Q', h1, h2, h3, rfl⟩
  have h_loc_24193 : polynomial_bound_transform Q = 0 := by
    by_contra h
    have hv' := truncated_update_relation_mod_prime φ hφ hP hg hD Q wed_100
    have hd' : (polynomial_bound_transform Q).natDegree = Nat.find hS :=
      le_antisymm ((nat_degree_transform_le Q).trans hd.le) (stable_subspace_of_commuting_span _ h hv')
    have hlc : (polynomial_bound_transform Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, coeff_transform_eq_derivative]
    have eva_108 : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      eva_108 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := h_loc_19827 _ h hd' hv'
    rw [hlc] at h4
    omega
  have hconst : ∀ i, Q.coeff i = C ((Q.coeff i).coeff 0) := fun i => by
    have h : derivative (Q.coeff i) = 0 := by rw [← coeff_transform_eq_derivative, h_loc_24193, coeff_zero]
    exact eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)
  obtain ⟨P0, hQP⟩ : ∃ P0 : K[X], Q = P0.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      rw [coeff_map, coeff_map, constantCoeff_apply, ← hconst]⟩
  have hP0 : P0 ≠ 0 := by
    rintro rfl
    exact hQ (by rw [hQP, Polynomial.map_zero])
  have exists_weighted_homogeneous_monic_relation : P0.natDegree = Nat.find hS := by
    rw [← hd, hQP, natDegree_map_eq_of_injective C_injective]
  have height_cons_one_le_sum : P0.eval₂ ((φ.comp C).comp C) e = 0 := by
    rw [← eval₂_map, ← hQP]
    exact wed_100
  have hpos : 0 < Nat.find hS := by
    by_contra h0
    have h_loc_19828 : Q.natDegree = 0 := by omega
    have hc := wed_100
    rw [eq_C_of_natDegree_eq_zero h_loc_19828, eval₂_C] at hc
    exact hQ (by rw [eq_C_of_natDegree_eq_zero h_loc_19828, hC _ ((hφ _).mp hc), map_zero])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P0 (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hfac : (X - C r) * (P0 /ₘ (X - C r)) = P0 := mul_divByMonic_eq_iff_isRoot.mpr hr
  set scaled_corrections_mem_valuation_subring := P0 /ₘ (X - C r)
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at height_cons_one_le_sum
  rcases mul_eq_zero.mp height_cons_one_le_sum with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    have lie_bracket_eq_zero_of_ne : e = φ (C (C r)) := sub_eq_zero.mp h
    rw [he, div_eq_iff hg0] at lie_bracket_eq_zero_of_ne
    rw [map_sub, map_mul, sub_eq_zero]
    exact lie_bracket_eq_zero_of_ne
  · exfalso
    have hP1 : scaled_corrections_mem_valuation_subring ≠ 0 := fun h1 => hP0 (by rw [← hfac, h1, mul_zero])
    have h_loc_3705 : scaled_corrections_mem_valuation_subring.map C ≠ 0 := fun h1 =>
      hP1 (Polynomial.map_injective _ C_injective (by rw [h1, Polynomial.map_zero]))
    have hv1 : (scaled_corrections_mem_valuation_subring.map C).eval₂ (φ.comp C) e = 0 := by
      rw [eval₂_map]
      exact h
    have h5 := stable_subspace_of_commuting_span _ h_loc_3705 hv1
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have abv_100 : P0.natDegree = scaled_corrections_mem_valuation_subring.natDegree + 1 := by
      rw [← hfac, natDegree_mul (X_sub_C_ne_zero r) hP1, natDegree_X_sub_C]
      omega
    omega

theorem exists_nonzero_polynomial_relation_1 {K : Type} [Field K] {G : K[X][X]} (h_monic_17 : G.Monic) {L : Type} [Field L]
    (α : AdjoinRoot G →+* L) (a b : K[X][X]) (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' h_monic_17
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G := fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have h_linIndep_60 : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_60
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · have h1 := congrArg (fun p : K[X][X] => p.coeff (i₀ : ℕ)) h
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using h1
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have h_loc_5629 : ∀ i : Fin (pb.dim + 1), α (c i • v i) =
        α (AdjoinRoot.mk G (C (c i))) * (α (AdjoinRoot.mk G a) ^ (i : ℕ) *
          α (AdjoinRoot.mk G b) ^ (pb.dim - i)) := fun i => by
      simp only [v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow, AdjoinRoot.mk_C]
    have hsum := congrArg α hc
    rw [map_sum, map_zero] at hsum
    simp only [h_loc_5629] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, div_pow_mul_pow hb (Nat.lt_succ_iff.mp i.is_lt)]

theorem field_independence_property : number_field_polynomial_condition_32 := by
  intro K _ _ _ G u h_monic_17 hirr hD
  have hP : Prime G := hirr.prime
  have exists_weighted_homogeneous_monic_relation : G.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero h, ← h, Polynomial.Monic.coeff_natDegree h_monic_17, C_1]
      exact isUnit_one)
  have hg : ¬ G ∣ derivative G := fun h => by
    have eva_108 : derivative G ≠ 0 := fun h0 => exists_weighted_homogeneous_monic_relation (derivative_eq_zero.mp h0)
    have h1 := natDegree_le_of_dvd h eva_108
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
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _), AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact polynomial_divisibility_of_prime_derivative _ hφ hP hg hC hD (exists_nonzero_polynomial_relation_1 h_monic_17 α u _ hg0)

end Kernel

end w_arith.D
