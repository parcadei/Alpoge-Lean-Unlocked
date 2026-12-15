module

public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

variable {p : ℕ} {V K : Type} [CommRing V] [CommRing K] {first : V →+* K} {second : V → K}
  {ε : K}

private theorem first_symm_eq_fst (hbij : Function.Bijective fun v => (first v, second v)) (x : K × K) :
    first ((Equiv.ofBijective _ hbij).symm x) = x.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem second_symm_pair (hbij : Function.Bijective fun v => (first v, second v))
    (x : K × K) : second ((Equiv.ofBijective _ hbij).symm x) = x.2 :=
  congrArg Prod.snd ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem eq_of_first_second_eq (hbij : Function.Bijective fun v => (first v, second v))
    {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
  hbij.1 (Prod.ext h₁ h₂)

private noncomputable def hom_of_frobenius_derivation (hV : FrobeniusDerivation p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : FrobeniusDerivation p π ε δ) : B →+* V where
  toFun b := (Equiv.ofBijective _ hbij).symm (π b, δ b)
  map_one' := eq_of_first_second_eq hbij (by simp [first_symm_eq_fst])
    (by rw [second_symm_pair hbij, hV.map_one_1, hδ.map_one_1])
  map_mul' a b := eq_of_first_second_eq hbij (by simp [first_symm_eq_fst])
    (by simp only [second_symm_pair, hV.map_mul, hδ.map_mul, first_symm_eq_fst])
  map_zero' := eq_of_first_second_eq hbij (by simp [first_symm_eq_fst])
    (by rw [second_symm_pair hbij, hV.map_zero_1, hδ.map_zero_1])
  map_add' a b := eq_of_first_second_eq hbij (by simp [first_symm_eq_fst])
    (by simp only [second_symm_pair, hV.map_add, hδ.map_add, first_symm_eq_fst, map_add])

private theorem first_frobenius_lift (hV : FrobeniusDerivation p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : FrobeniusDerivation p π ε δ) (b : B) :
    first (hom_of_frobenius_derivation hV hbij π δ hδ b) = π b :=
  first_symm_eq_fst hbij _

private theorem second_frobenius_lift (hV : FrobeniusDerivation p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : FrobeniusDerivation p π ε δ) (b : B) :
    second (hom_of_frobenius_derivation hV hbij π δ hδ b) = δ b :=
  second_symm_pair hbij _

private theorem is_nilpotent_ker_first [Fact p.Prime] (hV : FrobeniusDerivation p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) : IsNilpotent (RingHom.ker first) := by
  refine ⟨2, le_bot_iff.1 ?_⟩
  rw [sq, Ideal.mul_le]
  intro v wed_100 w hw
  rw [RingHom.mem_ker] at wed_100 hw
  refine (Submodule.mem_bot _).2 (eq_of_first_second_eq hbij ?_ ?_)
  · rw [map_mul, wed_100, zero_mul, map_zero]
  · rw [hV.map_mul, wed_100, hw, zero_pow (Fact.out : p.Prime).ne_zero, hV.map_zero_1]
    ring

theorem polynomial_interpolation_condition_holds : polynomial_interpolation_condition_2 := by
  intro h_loc_16034 p _ B A K _ _ _ _ _ _ π ε δ hδ
  obtain ⟨V, _, first, second, hV, hbij⟩ := h_loc_16034 p K ε
  let := (hom_of_frobenius_derivation hV hbij _ δ hδ).toAlgebra
  let := (π.comp (algebraMap B A)).toAlgebra
  let f : A →ₐ[B] K := { π with commutes' := fun _ => rfl }
  let g : V →ₐ[B] K := { first with commutes' := first_frobenius_lift hV hbij _ δ hδ }
  have hg : Function.Surjective g := fun k =>
    ⟨(Equiv.ofBijective _ hbij).symm (k, 0), first_symm_eq_fst hbij _⟩
  let L := Algebra.FormallySmooth.liftOfSurjective f g hg (is_nilpotent_ker_first hV hbij)
  have hL : first.comp (L : A →+* V) = π :=
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hg _)
  exact ⟨fun a => second (L a), hL ▸ hV.comp (L : A →+* V), fun b =>
    (congrArg second (L.commutes b)).trans (second_frobenius_lift hV hbij _ δ hδ b)⟩

end w_arith.AbelianHeights_1.valuation_level_condition
