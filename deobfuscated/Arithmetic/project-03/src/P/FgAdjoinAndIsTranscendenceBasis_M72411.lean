module

public import P.MemLocalRingOfMemRing_M30828

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace PolynomialFinset

open Polynomial IntermediateFieldAdjoin_2 FinitePolynomialIdentities IntermediateFieldRoots

section AuxiliarySizeBounds

variable {L : Type} [Field L]

def AuxiliarySizeBounds (c : L[X]) (d N : ℕ) : Prop := c = 0 ∨ c.natDegree + d ≤ N

theorem auxiliary_size_bounds_zero (d N : ℕ) : AuxiliarySizeBounds (0 : L[X]) d N := Or.inl rfl

theorem AuxiliarySizeBounds.mono {c : L[X]} {d d' N N' : ℕ} (h : AuxiliarySizeBounds c d N) (hd : d' ≤ d) (hN : N ≤ N') : AuxiliarySizeBounds c d' N' :=
  h.imp id fun h => by omega

theorem AuxiliarySizeBounds.add {a b : L[X]} {d N : ℕ} (ha : AuxiliarySizeBounds a d N) (hb : AuxiliarySizeBounds b d N) : AuxiliarySizeBounds (a + b) d N := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right
  have := (natDegree_add_le a b).trans (max_le (Nat.le_sub_of_add_le ha) (Nat.le_sub_of_add_le hb))
  omega

theorem AuxiliarySizeBounds.exi_106 {a : L[X]} {d N : ℕ} (ha : AuxiliarySizeBounds a d N) : AuxiliarySizeBounds (-a) d N := by
  rcases ha with rfl | ha
  · simp [auxiliary_size_bounds_zero]
  · exact Or.inr (by rwa [natDegree_neg])

theorem AuxiliarySizeBounds.fg_adjoin_and_is_transcendence_basis {a b : L[X]} {d N : ℕ} (ha : AuxiliarySizeBounds a d N) (hb : AuxiliarySizeBounds b d N) : AuxiliarySizeBounds (a - b) d N := by
  rw [sub_eq_add_neg]; exact ha.add hb.exi_106

theorem AuxiliarySizeBounds.pol_100 {α : Type} (s : Finset α) (f : α → L[X]) {d N : ℕ} (h : ∀ i ∈ s, AuxiliarySizeBounds (f i) d N) :
    AuxiliarySizeBounds (∑ i ∈ s, f i) d N :=
  Finset.sum_induction _ (fun c => AuxiliarySizeBounds c d N) (fun _ _ => AuxiliarySizeBounds.add) (auxiliary_size_bounds_zero d N) h

theorem AuxiliarySizeBounds.height_one_mul_of_valuation_le_one {c : L[X]} {d N : ℕ} (Q : L[X]) (h : AuxiliarySizeBounds c d N) : AuxiliarySizeBounds (Q * c) d (Q.natDegree + N) := by
  rcases h with rfl | h
  · simp [auxiliary_size_bounds_zero]
  · exact Or.inr (by have := natDegree_mul_le (p := Q) (q := c); omega)

theorem AuxiliarySizeBounds.mul {a b : L[X]} {d₁ d₂ N₁ N₂ d : ℕ} (ha : AuxiliarySizeBounds a d₁ N₁) (hb : AuxiliarySizeBounds b d₂ N₂) (r : L[X])
    (hr : r = 0 ∨ r.natDegree + d ≤ d₁ + d₂) : AuxiliarySizeBounds (a * b * r) d (N₁ + N₂) := by
  rcases ha with rfl | ha
  · simp [auxiliary_size_bounds_zero]
  rcases hb with rfl | hb
  · simp [auxiliary_size_bounds_zero]
  rcases hr with rfl | hr
  · simp [auxiliary_size_bounds_zero]
  right
  have h1 := natDegree_mul_le (p := a * b) (q := r)
  have h2 := natDegree_mul_le (p := a) (q := b)
  omega

theorem AuxiliarySizeBounds.auxiliary_size_bounds_cancel {c Q : L[X]} {d N : ℕ} (hQ : Q ≠ 0) (h : AuxiliarySizeBounds (Q * c) d (Q.natDegree + N)) :
    AuxiliarySizeBounds c d N := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact auxiliary_size_bounds_zero d N
  rcases h with h | h
  · exact absurd h (mul_ne_zero hQ hc)
  · rw [natDegree_mul hQ hc] at h
    exact Or.inr (by omega)

end AuxiliarySizeBounds

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)

theorem auxiliary_size_bounds_mul {a b : Fin (𝓑.m + 1) → P.L[X]} {N N' : ℕ} (ha : ∀ l, AuxiliarySizeBounds (a l) (𝓑.d l) N)
    (hb : ∀ l, AuxiliarySizeBounds (b l) (𝓑.d l) N') (c : Fin (𝓑.m + 1)) : AuxiliarySizeBounds (auxiliary_difference_polynomial 𝓑 a b c) (𝓑.d c) (N + N') := by
  refine AuxiliarySizeBounds.pol_100 _ _ fun l _ => AuxiliarySizeBounds.pol_100 _ _ fun l' _ => AuxiliarySizeBounds.mul (ha l) (hb l') _ ?_
  by_cases h : 𝓑.table l l' c = 0
  · left; simp [h]
  · right
    rw [natDegree_map_eq_of_injective (algebraMap k P.L).injective]
    exact 𝓑.transition_compatibility l l' c h

def point_subalgebra : Subalgebra P.L Y.E where
  carrier := {f | ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, AuxiliarySizeBounds (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = exists_simultaneous_valuation_witness 𝓑 Y.y c}
  mul_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', auxiliary_difference_polynomial 𝓑 c c', fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']; exact auxiliary_size_bounds_mul hc hc' l
    · rw [← siegel_interpolation_relation, ← hf, ← hg, map_mul]; ring
  add_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', fun l => Q' * c l + Q * c' l, fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']
      exact (((hc l).height_one_mul_of_valuation_le_one Q').add (((hc' l).height_one_mul_of_valuation_le_one Q).mono le_rfl (by omega))).mono le_rfl (by omega)
    · rw [show (fun l => Q' * c l + Q * c' l) = (fun l => Q' * c l) + (fun l => Q * c' l) from rfl, weierstrass_operator_add,
        witness_mul_coeff, witness_mul_coeff, ← hf, ← hg, map_mul]
      ring
  algebraMap_mem' c := ⟨1, one_ne_zero, fun l => if l = 0 then C c else 0, fun l => by
      by_cases h : l = 0
      · subst h; right; simp [𝓑.d_zero]
      · left; simp [h],
    by rw [valuation_witness_const, map_one, one_mul]⟩

theorem exists_auxiliary_polynomial_multiplier {f : Y.E} : f ∈ point_subalgebra Y ↔ ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, AuxiliarySizeBounds (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = exists_simultaneous_valuation_witness 𝓑 Y.y c := Iff.rfl

theorem partial_mem_coordinate_space (j : 𝓑.sta_100 ⊕ ι) {f : Y.E} (hf : f ∈ point_subalgebra Y) : Y.pd j f ∈ point_subalgebra Y := by
  obtain ⟨Q, hQ, c, hc, hf⟩ := hf
  refine ⟨Q * Q, mul_ne_zero hQ hQ, fun l => Q * polynomial_field_transform (P.pd j) (c l) - polynomial_field_transform (P.pd j) Q * c l,
    fun l => ?_, ?_⟩
  · rw [natDegree_mul hQ hQ]
    refine AuxiliarySizeBounds.fg_adjoin_and_is_transcendence_basis (AuxiliarySizeBounds.height_one_mul_of_valuation_le_one Q ?_) (((hc l).height_one_mul_of_valuation_le_one _).mono le_rfl ?_)
    · rcases hc l with h | h
      · left; rw [h]; ext n; simp [coeff_coefficient_derivation_1]
      · right; have := nat_degree_coefficient_derivation_le (P.pd j) (c l); omega
    · have := nat_degree_coefficient_derivation_le (P.pd j) Q; omega
  · have e := congrArg (Y.pd j) hf
    rw [Derivation.leibniz, partial_basis_expansion, standard_monomial_eval, smul_eq_mul, smul_eq_mul] at e
    rw [show (fun l => Q * polynomial_field_transform (P.pd j) (c l) - polynomial_field_transform (P.pd j) Q * c l) =
      (fun l => Q * polynomial_field_transform (P.pd j) (c l)) - (fun l => polynomial_field_transform (P.pd j) Q * c l) from rfl, valuation_witness_reindex,
      witness_mul_coeff, witness_mul_coeff, ← e, ← hf, map_mul]
    ring

end PolynomialFinset
end Corollaries_1.Curves_1
