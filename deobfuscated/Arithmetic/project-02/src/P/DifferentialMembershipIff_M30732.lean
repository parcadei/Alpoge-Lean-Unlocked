import P.BoundedLatticePairsOfMem_M14448
import P.TensorPowerSmul_M14031
import P.IntermediateFieldAbsBound_M98155

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal TensorProduct

namespace valuation_of_absolute_value
variable {E : Type} [Field E] [NumberField E] (C : SmoothCurve_1 E) {d : Derivation E C.field C.field} {t : C.field}

theorem bijective_smul_differential_pow (k : NormalLevelSubgroup) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • exists_joint_modular_model E m (D E _ t) :=
  have := (k.valuation_growth_of_transcendental E C.field (k.differential_membership_iff E C).1.1).1 t ht
  (k.powers E C.field (k.differential_membership_iff E C).1.1 t m ⟨ht, inferInstance⟩).1

theorem differential_membership_iff (k : NormalLevelSubgroup) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) (φ : C.field) :
    (φ • exists_joint_modular_model E m (D E _ t) ∈ C.tensor_differentials ∅ m ↔ EquivariantDomainMap d m φ) ∧ ∀ (v : AbsoluteValue E ℝ) (O : ValuationSubring E),
      (∀ a, a ∈ O ↔ v a ≤ 1) → (local_differential_bound_1 (φ • exists_joint_modular_model E m (D E _ t)) v ↔ Log_1 d O m φ) := by
  obtain ⟨d', -, h2, h3, -, h4⟩ := Scheme.absolute_value_bound_condition_holds_1 k.toAri_101 E C t ht
  obtain rfl : d = d' := Derivation.ext fun a => by
    rw [← Derivation.liftKaehlerDifferential_comp_D, h2 a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D, d1, smul_eq_mul, mul_one]
  refine ⟨h3 m φ, fun v O hO => ⟨fun h W hW => h4 m φ v h W fun a => (hW a).trans (hO a), fun h W hW => ?_⟩⟩
  obtain ⟨c, hc, u, rfl⟩ := h W fun a => (hW a).trans (hO a).symm
  exact ⟨c, hc, u, by rw [h2 u, smul_smul, Scheme.absolute_value_bound_condition_holds_1.tensor_power_smul, smul_smul, div_eq_inv_mul]⟩

theorem span_maximal_ideal_iff (k : NormalLevelSubgroup) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) {n : ℕ} (s : Fin n → C.field) :
    Submodule.span E (.range fun j => s j • exists_joint_modular_model E m (D E _ t)) = C.tensor_differentials ∅ m ↔
      ∀ φ, EquivariantDomainMap d m φ ↔ φ ∈ Submodule.span E (.range s) := by
  have hb := bijective_smul_differential_pow C k ht m
  have h : ∀ φ, φ • exists_joint_modular_model E m (D E _ t) ∈ Submodule.span E (.range fun j => s j • exists_joint_modular_model E m (D E _ t)) ↔
      φ ∈ Submodule.span E (.range s) := fun φ => by
    simp only [Submodule.mem_span_range_iff_exists_fun, ← smul_assoc, ← Finset.sum_smul]
    exact exists_congr fun a => hb.1.eq_iff
  rw [SetLike.ext_iff, hb.2.forall]
  exact forall_congr' fun φ => by rw [h, (differential_membership_iff C k ht d1 m φ).1]; exact iff_comm

end valuation_of_absolute_value
open valuation_of_absolute_value

theorem valuation_of_absolute_value : local_place_condition_1 := by
  intro k hb E _ _ C d t m h ht d1 _ hm
  refine ⟨fun hV n s γ γ' h1 h2 h3 h4 => hV n t s γ γ' ht h1.1 ((span_maximal_ideal_iff C k ht d1 m s).2 h1.2)
    (fun v => ⟨(h2 v).1, fun i σ hσ => (k.number_field_condition_8 ..).trans_le ((h2 v).2 i σ hσ)⟩)
    (fun v => ⟨(h3 v).1, fun i => ((differential_membership_iff C k ht d1 m _).2 v.1 _ ((hb E).1 v)).2 ((h3 v).2 i)⟩) h4,
    fun hV n t' s γ γ' ht' h0 h1 h2 h3 h4 => ?_⟩
  obtain ⟨c, c0, hc⟩ := Scheme.intermediate_field_abs_bound k.toAri_101 E C m t' t hm ht' ht
  have hs : ∀ a : Fin n → E, ∑ j, a j • (s j * c) = (∑ j, a j • s j) * c := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  refine hV n (fun j => s j * c) γ γ' ⟨h0.map' (LinearMap.mulRight E c)
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ c0)), (span_maximal_ideal_iff C k ht d1 m _).1 ?_⟩
    (fun v => ⟨(h2 v).1, fun i σ hσ => ?_⟩) (fun v => ⟨(h3 v).1, fun i => ?_⟩) h4
  · simpa only [← (hc _).1] using h1
  · rw [hs, ← (hc _).2]
    exact (h2 v).2 i σ hσ
  · rw [hs, ← (differential_membership_iff C k ht d1 m _).2 v.1 _ ((hb E).1 v), ← (hc _).1]
    exact (h3 v).2 i

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
