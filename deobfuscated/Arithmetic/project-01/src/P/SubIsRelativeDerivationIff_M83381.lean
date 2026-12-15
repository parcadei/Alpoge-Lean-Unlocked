import P.WittCoordinateLift_M77920
import P.PrimeBoundHolds_M69859

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField

def iterated_derivative_bounds_outside_finite_set : Prop := ∀ (K : Equ_100) [NumberField K] (X : Abe_100 K),
  (∃ n, ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound X w) ∧ ∃ S : Finset (Pad_200 K), ∀ w ∉ S, iterated_derivative_bound X w

theorem sub_is_relative_derivation_iff {K : Equ_100} {w : Pad_200 K} (E : TaggedMatrixPreservation w) (n : ℕ) : Isr_100 w n ↔ E.p ∣ n := by
  rw [Isr_100, E.above, show ((((n : ℤ) : 𝓞 K) : K) : Alg_100) = (n : ℤ) from map_intCast (algebraMap (𝓞 K) Alg_100) n,
    map_intCast, int_106.Int_102.padic_int_norm_lt_one_iff, Padic.norm_intCast_lt_one_iff, Int.natCast_dvd_natCast]

theorem number_field_ideal_finset : iterated_derivative_bounds_outside_finite_set := by
  intro K _ X
  obtain ⟨m, hm⟩ := int_106.prime_bound_holds_2 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : Pad_200 K, ¬ Isr_100 w m.factorial → iterated_derivative_bound X w := fun w hw g ⟨E, hg⟩ n P hn hP =>
    WittCoordinateLift.ext (hm E.p E.e (not_le.1 fun le => hw ((sub_is_relative_derivation_iff E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (sub_is_relative_derivation_iff E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.hom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((sub_is_relative_derivation_iff E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end NumberFieldEmbeddings_1
