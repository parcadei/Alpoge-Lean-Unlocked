module
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6
open Ari_102 MetricCone Had_100

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem parity_of_projective_image {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) :
    h.type_a_weight_parity_condition (E.exi_107.exi_113 ((p.1 : L), (p.2 : L))) := by
  classical
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨?_, fun a => ?_⟩
  · refine (E.toData_1.finite_range_level_models.image (fun b => b.exi_113 ((p.1 : L), (p.2 : L)))).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (E.toData_1.binary_monomial_pushforward _ a).symm⟩
  · rw [E.toData_1.binary_monomial_pushforward _ a, E.toData_1.fiber_eq_map_binary_monomial_1 _ hq]
    exact int_102.GeneratedSublattice.map _ (E.toData_1.generated_polynomial_filtrations (fun v b => (E.fin v).2 b) _ _).1

end com_125.Field.AdelicMeasure_6
