module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open KaehlerDifferential

namespace gram_sum_zero_base_change

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma scalar_actions_commute : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] scalar_actions_commute

variable (g L K L' K') in
private def exterior_differential_base_change_1 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j wed_100 hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [wed_100]) hij }

variable (g L K L' K') in
private def exterior_differential_map : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (exterior_differential_base_change_1 g L K L' K')

private lemma exterior_derivative_base_change (c : K) (x : Fin g → K) :
    exterior_differential_map g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, exterior_differential_map, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [exterior_differential_base_change_1]

private lemma map_gram_form (φ : K) (x : Fin g → K) :
    exterior_differential_map g L K L' K' (gram_form_eq_quadratic_of_sum L φ x) = gram_form_eq_quadratic_of_sum L' (algebraMap K K' φ) (algebraMap K K' ∘ x) :=
  exterior_derivative_base_change φ x

theorem marked_points_sum_map {n : ℕ} (φ : Fin n → K) (x : Fin n → Fin g → K) (h : ∑ j, gram_form_eq_quadratic_of_sum L (φ j) (x j) = 0) :
    ∑ j, gram_form_eq_quadratic_of_sum L' (algebraMap K K' (φ j)) (algebraMap K K' ∘ x j) = 0 := by
  have := congrArg (exterior_differential_map g L K L' K') h
  simpa [map_sum, map_gram_form] using this

end gram_sum_zero_base_change

public theorem field_ring_condition_2 : core_condition_alpha := by
  intro hB L F L' F' _ _ _ _ _ _ _ a ψ g n φ x hψ
  letI : Algebra L L' := a.toAlgebra
  letI : Algebra F F' := ψ.toAlgebra
  letI : Algebra L F' := ((algebraMap L' F').comp a).toAlgebra
  haveI : IsScalarTower L L' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L F F' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hψ r).symm
  have fwd : ∀ {n : ℕ} (φ : Fin n → F) (x : Fin n → Fin g → F), ∑ j, gram_form_eq_quadratic_of_sum L (φ j) (x j) = 0 →
      ∑ j, gram_form_eq_quadratic_of_sum L' (ψ (φ j)) (ψ ∘ x j) = 0 := fun φ x h => gram_sum_zero_base_change.marked_points_sum_map (L := L) (L' := L') φ x h
  refine ⟨fwd φ x, fun _ ⟨T, hT⟩ h => ?_⟩
  obtain ⟨c, hc, -⟩ := ((hB L F g T).2.2 hT).1 (∑ j, gram_form_eq_quadratic_of_sum L (φ j) (x j))
  have h2 : ∑ j : Fin (n + 1), gram_form_eq_quadratic_of_sum L ((Fin.cons (-c) φ : Fin (n + 1) → F) j)
      ((Fin.cons T x : Fin (n + 1) → Fin g → F) j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hc]
    simp only [gram_form_eq_quadratic_of_sum, neg_smul, neg_add_cancel]
  have h3 := fwd _ _ h2
  rw [Fin.sum_univ_succ] at h3
  simp only [Fin.cons_zero, Fin.cons_succ] at h3
  rw [h, add_zero] at h3
  haveI : CharZero L' := charZero_of_injective_algebraMap a.injective
  have hind : AlgebraicIndependent L' (ψ ∘ T) :=
    (hT.1.map' (f := IsScalarTower.toAlgHom L F F') ψ.injective).extendScalars L'
  have eva_108 := ((hB L' F' g (ψ ∘ T)).2.1).mp hind
  have eval2_smul_of_is_homogeneous : gram_form_eq_quadratic_of_sum L' (ψ (-c)) (ψ ∘ T) = ψ (-c) • gram_form_eq_quadratic_of_sum L' 1 (ψ ∘ T) := by simp [gram_form_eq_quadratic_of_sum, smul_smul]
  rw [eval2_smul_of_is_homogeneous] at h3
  have hc0 : c = 0 := by simpa using (smul_eq_zero.mp h3).resolve_right eva_108
  rw [hc, hc0]
  simp [gram_form_eq_quadratic_of_sum]

end w_arith.AbelianHeights_1.Dual
