import P.ExistsNonzeroGenericPoint_M37638
import P.NsmulSurjectiveAndCardKer_M20880

namespace PairedCoreHypotheses.indexed_polynomial_row

open NumberField int_106
variable {K : Equ_100}

theorem finite_torsion_kernel (h : nsmul_surjective_and_card_ker_1) (X : Abe_100 K) {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := TranslatedThresholdFamily X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem exists_finite_fixing_set_of_finite {X : Abe_100 K} {s : Set (TranslatedThresholdFamily X)} (hs : s.Finite) :
    ∃ S : Finset Alg_100, ∀ g : compatible_group_actions K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : TranslatedThresholdFamily X => exists_nonzero_generic_point P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

variable [NumberField K]
end PairedCoreHypotheses.indexed_polynomial_row
