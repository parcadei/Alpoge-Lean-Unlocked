module
public import P.NumberFieldBoundParameters_M94702

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem sum_embeddings_eq_sum_infinite_places_1 {L : Type} [Field L] [NumberField L] (F : ℝ → ℝ) (x : L) :
    ∑ σ : L →+* ℂ, F ‖σ x‖ = ∑ v : InfinitePlace L, (v.mult : ℝ) * F (v x) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun σ : L →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∀ σ ∈ ({σ | InfinitePlace.mk σ = v} : Finset (L →+* ℂ)), F ‖σ x‖ = F (v x) := by
    intro σ hσ
    rw [(Finset.mem_filter.mp hσ).2.symm, InfinitePlace.apply]
  rw [Finset.sum_congr rfl h, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

end Corollaries_1
