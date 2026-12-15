module
public import P.Place_M72878

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.AbsoluteValueExtensionLaws
open NumberField Module w_arith.MonotoneChainCompleteness

variable {F : Type} [Field F] [NumberField F]
theorem finsum_places_eq_infinite_add_finite {M : Type} [AddCommMonoid M] (f : Place_1 F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (Place_1 F)) := by
    rintro (v | v) wed_100
    · simp
    · simpa using wed_100
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem finite_place_norm_ne_one {x : F} (hx : x ≠ 0) : {w : Place_1 F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → Place_1 F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) wed_100
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, wed_100, rfl⟩

theorem sum_log_norm_eq_zero {x : F} (hx : x ≠ 0) : ∑ᶠ w : Place_1 F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (Place_1.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v wed_100 => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at wed_100 ⊢
    intro h
    exact wed_100 (by simp [Place_1.norm, h])
  rw [finsum_places_eq_infinite_add_finite _ hfin]
  simp only [Place_1.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end w_arith.MonotoneChainCompleteness.AbsoluteValueExtensionLaws
