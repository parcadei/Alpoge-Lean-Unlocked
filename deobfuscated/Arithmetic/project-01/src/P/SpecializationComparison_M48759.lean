import P.ExistsRightInverseMinorBound_M04345
import P.ExistsDisjointReindexing_M92338
import P.WittCoordinateLift_M82723

set_option linter.unusedSectionVars false
namespace PairedCoreHypotheses

open NumberField int_106
variable {K : Equ_100} [NumberField K]

theorem nonempty_tagged_preservation (w : Pad_200 K) : Nonempty (TaggedMatrixPreservation w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, hlo_148, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* PadicAlgCl p := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 Alg_100) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Alg_100))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 Alg_100), R.IsPrime → (p : 𝓞 Alg_100) ∈ R → ∀ n : ℤ,
      (n : 𝓞 Alg_100) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 abv_100 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using abv_100))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 Alg_100) ∈ PadicIntermediateFields.exi_138 e := by
    change ‖e ((p : 𝓞 Alg_100) : Alg_100)‖ < 1
    rw [show ((p : 𝓞 Alg_100) : Alg_100) = p from map_natCast (algebraMap (𝓞 Alg_100) Alg_100) p, map_natCast,
      Int_102.norm_nat_cast_lt_one_iff_dvd]
  have dot_product_singleton_words : (p : 𝓞 Alg_100) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at hlo_148
  obtain ⟨g, hg⟩ := card_common_zeros_le_of_not_dvd.exists_disjoint_reindexing ℚ (PadicIntermediateFields.exi_138 e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime dot_product_singleton_words])
  exact ⟨⟨p, e.comp (g : Alg_100 →+* Alg_100), fun z => by rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem TaggedMatrixPreservation.sub_is_relative_derivation_iff {w : Pad_200 K} (E : TaggedMatrixPreservation w) (n : ℤ) : Isr_100 w n ↔ (E.p : ℤ) ∣ n := by
  rw [Isr_100, E.above, show (((n : 𝓞 K) : K) : Alg_100) = n from map_intCast (algebraMap (𝓞 K) Alg_100) n,
    map_intCast, Int_102.padic_int_norm_lt_one_iff, Padic.norm_intCast_lt_one_iff]

theorem specialization_comparison {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset (Pad_200 K), (∀ w, w ∈ S ↔ Isr_100 w n) ∧
    ∏ w ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : Pad_200 K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, Isr_100, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end PairedCoreHypotheses
