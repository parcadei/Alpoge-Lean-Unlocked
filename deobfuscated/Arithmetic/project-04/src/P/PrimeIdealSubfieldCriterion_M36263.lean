module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open ProperIntegralSchemeData

private def subalgebra_equiv_of_carrier_eq {K F G : Type} [Field K] [Field F] [Field G] [Algebra F K] [Algebra G K]
    (A : Subalgebra F K) (S : Subalgebra G K) (h : (A : Set K) = S) : A ≃+* S where
  toFun a := ⟨a, by rw [← SetLike.mem_coe, ← h]; exact a.2⟩
  invFun s := ⟨s, by rw [← SetLike.mem_coe, h]; exact s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem exists_corresponding_prime {K F G : Type} [Field K] [Field F] [Field G]
    [Algebra F K] [Algebra G K] (A : Subalgebra F K) (S : Subalgebra G K)
    (h : (A : Set K) = S) (q : PrimeSpectrum A) :
    ∃ q' : PrimeSpectrum S, ∀ y : K,
      (∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A) ↔
        (∃ s : S, s ∉ q'.asIdeal ∧ (s : K) * y ∈ S) := by
  let e := subalgebra_equiv_of_carrier_eq A S h
  refine ⟨⟨q.asIdeal.comap e.symm, Ideal.comap_isPrime _ _⟩, fun y => ?_⟩
  have hm : ∀ z : K, z ∈ A ↔ z ∈ S := fun z => by
    rw [← SetLike.mem_coe, h, SetLike.mem_coe]
  constructor
  · rintro ⟨s, hs, hy⟩
    exact ⟨e s, by simpa [Ideal.mem_comap] using hs, (hm _).1 hy⟩
  · rintro ⟨s, hs, hy⟩
    exact ⟨e.symm s, by simpa [Ideal.mem_comap] using hs, (hm _).2 hy⟩

theorem prime_ideal_subfield_criterion : number_field_extension_condition_68 := by
  intro h_arg_10818 h_loc_19655 k _ _ V D d j q
  obtain ⟨q', hq'⟩ := exists_corresponding_prime (K := V.K) (d.unit_torsion_decomposition.exists_chart_for_parameter_fiber j) _
    (h_arg_10818 k V d.θ d.theta_ne_zero d.adjoin_theta_eq_top j) q
  obtain ⟨x, hx, hreg⟩ := h_loc_19655 k V ⟨j / 2, by have := j.isLt; omega⟩ q'
  exact ⟨x, hx, fun y => (hq' y).trans (hreg y)⟩

end w_arith.V.SchemeSetting_1
