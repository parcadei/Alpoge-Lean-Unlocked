import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace auxiliary_hypothesis_holds_1

theorem alternating_map_eq_det_smul_basis {R M N ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M) (f : M [⋀^ι]→ₗ[R] N)
    (v : ι → M) : f v = e.det v • f e := by
  have : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = (e.det.smulRight (f e)) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self, AlternatingMap.smulRight_apply]
  rw [this]; simp [AlternatingMap.smulRight_apply, Module.Basis.det_self]

theorem coordinate_differential_expansion {L E : Type} [Field L] [Field E] [Algebra L E] {p : ℕ} (τ y : Fin p → E)
    (c : Fin p → Fin p → E)
    (hc : ∀ i, KaehlerDifferential.D L E (y i) = ∑ a, c i a • KaehlerDifferential.D L E (τ a)) :
    wedgeD_1 L p y = (Matrix.of c).det • wedgeD_1 L p τ := by
  let g : (Fin p → E) →ₗ[E] Ω[E⁄L] :=
    ∑ a, (LinearMap.proj a : (Fin p → E) →ₗ[E] E).smulRight (KaehlerDifferential.D L E (τ a))
  have hg : ∀ v : Fin p → E, g v = ∑ a, v a • KaehlerDifferential.D L E (τ a) := by
    intro v; simp [g]
  let f := (exteriorPower.ιMulti E p).compLinearMap g
  have key := alternating_map_eq_det_smul_basis (Pi.basisFun E (Fin p)) f c
  have h1 : f c = wedgeD_1 L p y := by
    simp only [f, AlternatingMap.compLinearMap_apply, wedgeD_1]
    congr 1; funext i; rw [hg, hc]
  have h2 : f (Pi.basisFun E (Fin p)) = wedgeD_1 L p τ := by
    simp only [f, AlternatingMap.compLinearMap_apply, wedgeD_1]
    congr 1; funext i; rw [hg]; simp [Pi.single_apply]
  have h3 : (Pi.basisFun E (Fin p)).det c = (Matrix.of c).det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]; congr 1
  rw [← h1, ← h2, ← h3, key]

end auxiliary_hypothesis_holds_1

theorem auxiliary_hypothesis_holds_1 : kobayashi_chain_of_valuation_growth := by
  intro hD L K _ _ _ _ E p τ y hτ
  obtain ⟨-, hB, -⟩ := hD L E p
  have hlo_136 := (hB τ hτ).1
  have hc : ∀ i, ∃ c : Fin p → E,
      ∑ a, c a • KaehlerDifferential.D L E (τ a) = KaehlerDifferential.D L E (y i) := by
    intro i
    have : KaehlerDifferential.D L E (y i) ∈
        Submodule.span E (Set.range fun a => KaehlerDifferential.D L E (τ a)) := by
      rw [hlo_136]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun E).mp this
  choose c hc using hc
  refine ⟨(Matrix.of c).det, auxiliary_hypothesis_holds_1.coordinate_differential_expansion τ y c (fun i => (hc i).symm), ?_⟩
  intro D
  have hlo_117 : ∀ a i, D a (y i : K) = ∑ b, (c i b : K) * D a (τ b : K) := by
    intro a i
    let D' : Derivation L E K := (D a).compAlgebraMap E
    have h := congrArg D'.liftKaehlerDifferential (hc i)
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at h
    rw [← show D' (y i) = D a (y i : K) from rfl, ← h]
    rfl
  dsimp only [row_100]
  have h_loc_21243 : (Matrix.of fun a i => D a (y i : K)) =
      (Matrix.of fun a i => D a (τ i : K)) * (Matrix.of fun i b => (c i b : K)).transpose := by
    ext a i; simp [Matrix.mul_apply, hlo_117, mul_comm]
  rw [h_loc_21243, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  congr 1
  rw [show ((Matrix.of c).det : K) = algebraMap E K (Matrix.of c).det from rfl, RingHom.map_det]
  rfl

end w_arith.ValuedFieldExtensions_1
