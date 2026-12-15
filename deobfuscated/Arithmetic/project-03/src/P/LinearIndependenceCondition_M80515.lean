module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace intermediate_valuation_restriction

def linear_independence_condition_5 : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L]
  (ι : Type) (x : ι → F), IsTranscendenceBasis L x →
    LinearIndependent F (fun i => KaehlerDifferential.D L F (x i)) ∧
      Submodule.span F (Set.range fun i => KaehlerDifferential.D L F (x i)) = ⊤

end intermediate_valuation_restriction
end w_arith.AbelianHeights_1.Dual
