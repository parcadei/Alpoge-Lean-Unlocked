module
public import P.FieldOfSelectedSeries_M30960

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

theorem formal_series_relation_sum_mul {ι T F α : Type} [Field F] [Fintype α] {x : ι → F}
    {w : ι → MvPowerSeries T F} {c g : α → MvPowerSeries T F}
    (hc : ∀ a, formal_series_relation x w (c a)) (hg : ∀ a, formal_series_relation x w (g a)) :
    formal_series_relation x w (∑ a, c a * g a) :=
  mem_series_subalgebra_iff.1 <| Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.mul_mem _ (mem_series_subalgebra_iff.2 (hc a)) (mem_series_subalgebra_iff.2 (hg a))

theorem formal_series_relation_aeval_1 {ι T F k σ : Type} [Field F] [Field k] [Algebra k F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (v : σ → ι) (p : MvPolynomial σ k) :
    formal_series_relation x w (aeval (fun s => w (v s)) p) := by
  have h : aeval (fun s => w (v s)) p =
      aeval w (MvPolynomial.map (algebraMap k F) (rename v p)) := by
    rw [aeval_map_algebraMap, aeval_rename]
    rfl
  rw [h]
  exact ⟨MvPolynomial.map (algebraMap k F) (rename v p), 1, by simp, by simp⟩

end Corollaries_1.GeneratedCotangent_1
