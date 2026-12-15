import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

namespace ValuationOrder

def adjoin_generator_comparison {L : Type} [Field L] {S : FiniteFieldFamily L} (I : S.OrderedFamilyIso S) : (∀ i, S.K i) →ₐ[L] (∀ i, S.K i) :=
  Pi.algHom L S.K fun i => (I.φ i).symm.toAlgHom.comp (Pi.evalAlgHom L S.K (I.π i))

theorem bijective_generator_comparison {L : Type} [Field L] {S : FiniteFieldFamily L} (I : S.OrderedFamilyIso S) : Function.Bijective (adjoin_generator_comparison I) := by
  refine ⟨fun f g h => funext fun j => ?_, fun g => ⟨I.π.piCongrLeft S.K fun i => I.φ i (g i), funext fun i => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := I.π.surjective j
    exact (I.φ i).symm.injective (congrFun h i)
  · exact (I.φ i).symm_apply_eq.2 (Equiv.piCongrLeft_apply_apply S.K I.π (fun i => I.φ i (g i)) i)

end ValuationOrder

theorem modular_independence_valuation_bound : polynomial_pair_of_gauss_factorization := by
  intro _ hM L Ω F _ _ _ _ _ _ t hb hg C b S M hm _ hk γ hγ
  choose σ hσ using hk γ hγ
  have hinj : Function.Injective σ := fun i i' h =>
    hm.inj (Valuation.ext fun f => by rw [← hσ i, h, hσ i'])
  obtain ⟨I, ist_101, ite_101, ite_102, fou_104, iterate_five_apply, iterate_six_apply, -⟩ := hM.action L Ω F t hb C.X b S M hm.pre S M hm.pre (symplectic_similitude_product_transport C γ)
    (fun x => γ.commutes ⟨_, C.N.1.algebraMap_mem (algebraMap L _ x)⟩) (fun c => (hγ c).symm)
    (.ofBijective σ hinj.bijective_of_finite) hσ
  have wed_100 : ∀ i f, M.v (I.π i) (C.ρ γ f) = M.v i f := ist_101 ▸ hσ
  let G : ProductFieldAutomorphism S := ⟨I, (AlgEquiv.ofBijective _ (ValuationOrder.bijective_generator_comparison I)).symm, .ofBijective _ iterate_six_apply, fun f i => by
    have := congrFun ((AlgEquiv.ofBijective _ (ValuationOrder.bijective_generator_comparison I)).apply_symm_apply f) i
    exact (I.φ i).symm_apply_eq.1 this, fun _ => rfl, ite_102⟩
  refine ⟨G, fun k => ?_, iterate_five_apply⟩
  have hρ : ∀ (k : ℕ) f, (symplectic_similitude_product_transport C (γ ^ (k + 1))).σ f = C.ρ γ ((symplectic_similitude_product_transport C (γ ^ k)).σ f) := fun k f => by
    change C.ρ _ f = (C.ρ γ * C.ρ (γ ^ k)) f
    rw [← map_mul, pow_succ']
  have h0 : (symplectic_similitude_product_transport C (γ ^ 0)).σ = 1 := by
    change C.ρ _ = 1
    rw [pow_zero, map_one]
  induction k with
  | zero =>
    refine ⟨fun i f => by rw [h0]; rfl, fun i i' f y hi _ hy => ?_, fun β x => ?_⟩
    · obtain rfl : i = i' := hi
      rw [h0]
      exact hy
    · have : x.eventually_siegel_family_estimate (symplectic_similitude_product_transport C (γ ^ 0)) = x := Place_1.place_ext_of_ring_eq_1 (by
        ext a
        change (symplectic_similitude_product_transport C (γ ^ 0)).σ.symm a ∈ x.R ↔ _
        rw [h0]
        rfl)
      rw [this]
      rfl
  | succ k ih =>
    refine ⟨fun i f => ?_, fun i i' f y hi hf hy => ?_, fun β x => ?_⟩
    · rw [hρ, pow_succ', Equiv.Perm.mul_apply, ← ih.v i f]
      exact wed_100 _ _
    · rw [pow_succ', Equiv.Perm.mul_apply] at hi
      subst hi
      rw [hρ, pow_succ', AlgEquiv.mul_apply]
      refine (G.map _ _).trans ?_
      rw [ih.red i _ f y rfl hf hy]
      exact (ite_101 _ _ ((ih.v i f).trans_le hf)).symm
    · have : x.eventually_siegel_family_estimate (symplectic_similitude_product_transport C (γ ^ (k + 1))) = (x.eventually_siegel_family_estimate (symplectic_similitude_product_transport C (γ ^ k))).eventually_siegel_family_estimate (symplectic_similitude_product_transport C γ) :=
        Place_1.place_ext_of_ring_eq_1 (by
          ext a
          obtain ⟨a, rfl⟩ := (symplectic_similitude_product_transport C (γ ^ (k + 1))).σ.surjective a
          change (symplectic_similitude_product_transport C (γ ^ (k + 1))).σ.symm _ ∈ x.R ↔ (symplectic_similitude_product_transport C (γ ^ k)).σ.symm ((C.ρ γ).symm _) ∈ x.R
          rw [RingEquiv.symm_apply_apply, hρ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      rw [this, pow_succ', Equiv.Perm.mul_apply, ← ih.cls β x]
      exact fou_104 _ _

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
