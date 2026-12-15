import P.ExistsResidueSpecialization_M93374

namespace int_106.TranslatedThresholdFamily

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : Equ_100}

theorem exists_factorial_multiple_mem_span (M : Equ_100) [NumberField M] :
    ∃ S : Finset Alg_100, ∀ g : RingAut Alg_100, (∀ a ∈ S, g a = a) → g ∈ compatible_group_actions M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : Alg_100), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : Alg_100) * (b i : Alg_100) := by
    have := congrArg (algebraMap M Alg_100) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end int_106.TranslatedThresholdFamily
