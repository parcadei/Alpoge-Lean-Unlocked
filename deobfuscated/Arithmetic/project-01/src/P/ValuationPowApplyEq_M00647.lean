module
public import P.FiniteFieldConditionOfPolynomialData_M50270
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial TensorProduct curve_open_pair_data

section Transport

variable {C R R' M M' F : Type*} [LinearOrder C] [CommRing R] [CommRing R'] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R' M'] [FunLike F M M'] [AddMonoidHomClass F M M']

omit [AddMonoidHomClass F M M'] in
private lemma valuation_pow_apply_eq (g : F) {f : Module.End R M} {f' : Module.End R' M'}
    (h : ∀ z, g (f z) = f' (g z)) (n : ℕ) (z : M) : g ((f ^ n) z) = (f' ^ n) (g z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

omit [AddMonoidHomClass F M M'] in
private lemma map_finset_endomorphism (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (I : Finset C) (z : M) :
    g (finset_endomorphism y I z) = finset_endomorphism y' I (g z) := by
  unfold finset_endomorphism
  induction I.sort (· ≤ ·) generalizing z with
  | nil => simp
  | cons c l ih => simp [Module.End.mul_apply, h, ih]

private lemma alternating_sum_quotient_formula (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (N : ℕ) (c : Finset C → M) (J : Finset C) :
    g (finset_operator_sum y N c J) = finset_operator_sum y' N (fun I => g (c I)) J := by
  simp [finset_operator_sum, valuation_pow_apply_eq g (h _)]

private theorem witt_growth_transport (y : C → Module.End R M) (ℳ : ℕ → Submodule R M)
    (y' : C → Module.End R' M') (ℳ' : ℕ → Submodule R' M') (e : M ≃+ M')
    (hy : ∀ c z, e (y c z) = y' c (e z)) (h_arg_5170 : ∀ d z, z ∈ ℳ d ↔ e z ∈ ℳ' d) (q m : ℕ)
    (h : witt_growth_condition y ℳ q m) : witt_growth_condition y' ℳ' q m := by
  intro N c hc hcyc
  obtain ⟨N', b, hb, hcb⟩ := h N (fun I => e.symm (c I))
    (fun I hI => (h_arg_5170 _ _).2 (by simpa using hc I hI)) fun J blo_104 => by
      obtain ⟨N', hN'⟩ := hcyc J blo_104
      refine ⟨N', e.injective ?_⟩
      rw [valuation_pow_apply_eq e (map_finset_endomorphism e hy J), alternating_sum_quotient_formula e hy, map_zero]
      simpa using hN'
  refine ⟨N', fun I => e (b I), fun I hI => (h_arg_5170 _ _).1 (hb I hI), fun I hI => ?_⟩
  have := congrArg e (hcb I hI)
  rw [valuation_pow_apply_eq e (map_finset_endomorphism e hy I), alternating_sum_quotient_formula e hy] at this
  simpa using this

end Transport

section BaseChange

variable {ι B T : Type} [CommRing B] [CommRing T] [Algebra B T] (𝔞 : Ideal (MvPolynomial ι B))

private def quotient_base_change_equiv :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] T ≃+*
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B T _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ T).toRingEquiv.trans
        (algebraTensorAlgEquiv B T).toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma quotient_tensor_map (p : MvPolynomial ι B) (b : T) :
    quotient_base_change_equiv 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B T) p) := by
  simp [quotient_base_change_equiv]

private def quotient_tensor_add_equiv :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (Unit →₀ T) ≃+
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (LinearEquiv.lTensor _ (Finsupp.uniqueLinearEquiv B T ())).toAddEquiv.trans
    (quotient_base_change_equiv 𝔞).toAddEquiv

private lemma quotient_tensor_apply (p : MvPolynomial ι B) (f : Unit →₀ T) :
    quotient_tensor_add_equiv 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) =
      Ideal.Quotient.mk _ (f () • MvPolynomial.map (algebraMap B T) p) := by
  simp [quotient_tensor_add_equiv, quotient_tensor_map]

private lemma tensor_eval_mul_var (c : ι) (z) :
    quotient_tensor_add_equiv 𝔞 (tensor_mul_var 𝔞 (Unit →₀ T) c z) =
      Ideal.Quotient.mk _ (X c) * quotient_tensor_add_equiv 𝔞 z := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [tensor_mul_var, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
    rw [← map_mul, quotient_tensor_apply, quotient_tensor_apply,
      map_mul (MvPolynomial.map _), map_X, ← mul_smul_comm, map_mul (Ideal.Quotient.mk _)]
  | add z w hz hw => simp_all [mul_add]

private lemma mem_tensor_filtration_iff (d : ℕ) (z) :
    z ∈ tensor_degree_filtration 𝔞 (Unit →₀ T) d ↔ quotient_tensor_add_equiv 𝔞 z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ T (𝔞.map (MvPolynomial.map (algebraMap B T)))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι T d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B T)
      refine ⟨⟨f () • MvPolynomial.map (algebraMap B T) s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [quotient_tensor_apply]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · rintro ⟨⟨s, hs⟩, lie_weight_generator⟩
    have hz : z = (quotient_tensor_add_equiv 𝔞).symm (Ideal.Quotient.mk _ s) := by
      rw [AddEquiv.eq_symm_apply, ← lie_weight_generator]
      rfl
    have hmono : ∀ (μ : ι →₀ ℕ) (b : T), μ.degree = d →
        (quotient_tensor_add_equiv 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) ∈
          tensor_degree_filtration 𝔞 (Unit →₀ T) d := by
      intro μ b hμ
      have : (quotient_tensor_add_equiv 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single () b := by
        rw [AddEquiv.symm_apply_eq, quotient_tensor_apply]
        simp [smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single () b, by simp⟩
    rw [hz, s.as_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

end BaseChange

theorem polynomial_tensor_quotient_identity : multivariate_relation_condition_3 := by
  intro B T ι _ _ _ _ 𝔞 q m h
  exact witt_growth_transport _ _ _ _ (quotient_tensor_add_equiv 𝔞)
    (tensor_eval_mul_var 𝔞) (mem_tensor_filtration_iff 𝔞) q m h

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
