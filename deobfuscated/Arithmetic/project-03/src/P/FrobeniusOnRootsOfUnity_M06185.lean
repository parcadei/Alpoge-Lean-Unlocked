import P.ExistsBoundedConjugateCocharacter_M03077
import P.SpecializationComparison_M48759

namespace PairedCoreHypotheses.double_block_equiv

open NumberField int_106
variable {K : Equ_100}
variable [NumberField K] {w : Pad_200 K}

theorem frobenius_on_roots_of_unity (E : TaggedMatrixPreservation w) {N q : ℕ} (hw : ¬ Isr_100 w N) {g : RingAut Alg_100} (hg : padic_automorphism_condition E.e q g)
    {z : Alg_100} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.sub_is_relative_derivation_iff, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (Int_102.norm_root_of_unity hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (Int_102.one_le_norm_sub_roots_of_unity_1 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R (compatible_group_actions K) M}
end PairedCoreHypotheses.double_block_equiv
