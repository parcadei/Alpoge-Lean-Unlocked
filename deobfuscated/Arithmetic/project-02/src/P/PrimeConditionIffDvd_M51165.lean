import Mathlib.RepresentationTheory.Basic
import P.ExistsPreimageOfAlgebraic_M84228
import P.NumberFieldValuationHypothesisHolds_M39056

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField
variable {K : padic_galois_group} [NumberField K]

theorem nonempty_padic_closure_embedding (w : Place_1 K) : Nonempty (PadicClosureEmbedding w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, hlo_148, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  let e : rational_alg_closure →+* PadicAlgCl p :=
    (IsAlgClosed.lift : rational_alg_closure →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 rational_alg_closure) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K)
      (𝓞 rational_alg_closure))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 rational_alg_closure), R.IsPrime → (p : 𝓞 rational_alg_closure) ∈ R → ∀ n : ℤ,
      (n : 𝓞 rational_alg_closure) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 abv_100 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using abv_100))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 rational_alg_closure) ∈ Place_1.algebraic_integer_ideal e := by
    change ‖e ((p : 𝓞 rational_alg_closure) : rational_alg_closure)‖ < 1
    rw [show ((p : 𝓞 rational_alg_closure) : rational_alg_closure) = p from map_natCast
      (algebraMap (𝓞 rational_alg_closure) rational_alg_closure) p, map_natCast,
      ProjectiveCoordinateCover.padic_norm_nat_cast_lt_one]
  have dot_product_singleton_words : (p : 𝓞 rational_alg_closure) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at hlo_148
  obtain ⟨g, hg⟩ := exists_automorphism_transporting_primes ℚ (Place_1.algebraic_integer_ideal e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime dot_product_singleton_words])
  exact ⟨⟨p, e.comp (g : rational_alg_closure →+* rational_alg_closure), fun z => by
    rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem PadicClosureEmbedding.prime_condition_iff_dvd {w : Place_1 K} (E : PadicClosureEmbedding w) (n : ℤ) :
    place_exponent_condition w n ↔ (E.p : ℤ) ∣ n := by
  rw [place_exponent_condition, E.above, show (((n : 𝓞 K) : K) : rational_alg_closure) = n from map_intCast
    (algebraMap (𝓞 K) rational_alg_closure) n,
    map_intCast, Place_1.norm_int_cast_padic_closure_1, Padic.norm_intCast_lt_one_iff]

theorem exists_prime_finset_product_le {n : ℕ} (hn : n ≠ 0) :
    ∃ S : Finset (Place_1 K), (∀ w, w ∈ S ↔ place_exponent_condition w n) ∧
    ∏ w ∈ S, place_degree w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : Place_1 K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, place_exponent_condition, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField
variable {K : padic_galois_group} [NumberField K]

theorem finite_places_norm_lt_one {c : rational_alg_closure} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : Place_1 K | ∃ E : PadicClosureEmbedding w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 rational_alg_closure, (x : rational_alg_closure) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := exists_prime_finset_product_le (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.prime_condition_iff_dvd, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff,
    ← Place_1.norm_int_cast_padic_closure_1,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 rational_alg_closure) rational_alg_closure),
      ← eq_intCast (algebraMap ℤ (𝓞 rational_alg_closure)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE
    (Place_1.norm_integer_le_one E.e d)

theorem finite_places_moving_element (z : rational_alg_closure) :
    {w : Place_1 K | ∃ g, prime_stabilizer_condition w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ rational_alg_closure).2
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : rational_alg_closure | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite rational_alg_closure).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    finite_places_norm_lt_one (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : rational_alg_closure →+* rational_alg_closure).toIntAlgHom,
    ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (Place_1.padic_norm_le_one_of_integral (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : rational_alg_closure →+* rational_alg_closure).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem finite_places_stabilizer_not_subset {N : Subgroup (number_field_extension_data_1 K)} (ho : galois_subgroup_condition N) :
    {w : Place_1 K | ∃ g, prime_stabilizer_condition w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => finite_places_moving_element (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField
variable {K : padic_galois_group}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M']
  [Group Γ] {ρ : Representation R (number_field_extension_data_1 K) M} {ρ' : Representation R (number_field_extension_data_1 K) M'}
  {e : M →+ M' →+ Additive rational_alg_closureˣ} {i : Γ →* number_field_extension_data_1 K}
variable [NumberField K] [Finite M] {w : Place_1 K} {E : PadicClosureEmbedding w}

theorem finite_exceptional_stabilizers {N : Subgroup (number_field_extension_data_1 K)} (ho : galois_subgroup_condition N) :
    {w : Place_1 K | ∃ g, prime_stabilizer_condition w g ∧ g ∉ N}.Finite :=
  finite_places_stabilizer_not_subset ho

end

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField
variable {K : padic_galois_group}
variable [NumberField K] {w : Place_1 K}

theorem frobenius_lift_on_roots_of_unity (E : PadicClosureEmbedding w) {N q : ℕ} (hw : ¬ place_exponent_condition w N)
    {g : RingAut rational_alg_closure} (hg : is_frobenius_lift_1 E.e q g)
    {z : rational_alg_closure} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.prime_condition_iff_dvd, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (Place_1.norm_root_of_unity_eq_one hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (Place_1.one_le_norm_sub_roots_of_unity hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField
variable {K : padic_galois_group} [NumberField K] {w : Place_1 K}

theorem galois_fixes_root_of_unity (E : PadicClosureEmbedding w) {N : ℕ} (hw : ¬ place_exponent_condition w N)
    {g : number_field_extension_data_1 K} (hg : E.padic_embedding_compatible g) {z : rational_alg_closure}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using frobenius_lift_on_roots_of_unity E hw hg hz

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField IsDedekindDomain WithZero
variable {K : padic_galois_group} [NumberField K] {w : Place_1 K}

theorem height_one_prime_comp_eq (E : PadicClosureEmbedding w) :
    Place_1.height_one_prime (E.e.comp (algebraMap K rational_alg_closure)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem valuation_le_one_iff_embedding_norm_le_one (E : PadicClosureEmbedding w) {a : K} :
    w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := Place_1.prime_valuation_le_one_iff_norm_le_one (E.e.comp (algebraMap K rational_alg_closure)) (z := a)
  rwa [height_one_prime_comp_eq] at this

end ExplicitBounds_1.AbelianVariety_1

end
