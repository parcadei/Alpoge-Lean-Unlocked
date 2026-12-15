import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace ValuedRoots
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem le {O : ValuationSubring L} {d : Derivation K L L} {κ a a' : L} (com_109 : κ ≠ 0)
    (h : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (ha : O.valuation (d a) = O.valuation κ)
    (h' : O.valuation a' < 1) : O.valuation a' ≤ O.valuation a := by
  by_contra n
  rw [not_le] at n
  have p : 0 < O.valuation a' := zero_le.trans_lt n
  have a0 : a' ≠ 0 := fun e => by simp [e] at p
  have exists_integral_regular_representation : 0 < O.valuation κ := (Valuation.pos_iff _).2 com_109
  have hw : O.valuation (a / a') < 1 := by rwa [map_div₀, div_lt_one₀ p]
  have small : ∀ x y : L, O.valuation x < 1 → O.valuation y < 1 → O.valuation (x • d y) < O.valuation κ := by
    intro x y hx hy
    rw [smul_eq_mul, map_mul]
    exact (mul_le_mul_right (h y ((O.valuation_le_one_iff y).1 hy.le)) _).trans_lt (mul_lt_of_lt_one_left exists_integral_regular_representation hx)
  have e : d a = a' • d (a / a') + (a / a') • d a' := by rw [← d.leibniz, mul_div_cancel₀ _ a0]
  exact (e ▸ ha).not_lt (Valuation.map_add_lt _ (small _ _ h' hw) (small _ _ hw h'))

theorem sta_101 {O : ValuationSubring L} {d : Derivation K L L} {κ κ' a a' : L} (com_109 : κ / a ≠ 0) (m : a ∈ O) (m' : a' ∈ O)
    (h₁ : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (h₂ : ∃ f ∈ O, O.valuation (d f) = O.valuation κ)
    (h₃ : O.valuation a < 1 → O.valuation (d a) = O.valuation κ)
    (h₁' : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ') (h₂' : ∃ f ∈ O, O.valuation (d f) = O.valuation κ')
    (h₃' : O.valuation a' < 1 → O.valuation (d a') = O.valuation κ') (i : O.valuation a < 1 ↔ O.valuation a' < 1) :
    O.valuation (κ / a) = O.valuation (κ' / a') := by
  obtain ⟨f, hf, e⟩ := h₂
  obtain ⟨f', hf', e'⟩ := h₂'
  have prime_bound_of_valuation_reduction : O.valuation κ = O.valuation κ' := le_antisymm (e ▸ h₁' f hf) (e' ▸ h₁ f' hf')
  have shifted_commutator_sandwich_eq_zero := (div_ne_zero_iff.1 com_109).1
  rw [map_div₀, map_div₀, prime_bound_of_valuation_reduction]
  congr 1
  by_cases c : O.valuation a < 1
  · exact le_antisymm (le shifted_commutator_sandwich_eq_zero h₁ ((h₃' (i.1 c)).trans prime_bound_of_valuation_reduction.symm) c) (le shifted_commutator_sandwich_eq_zero h₁ (h₃ c) (i.1 c))
  · rw [((O.valuation_le_one_iff a).2 m).antisymm (not_lt.1 c),
      ((O.valuation_le_one_iff a').2 m').antisymm (not_lt.1 (mt i.2 c))]

theorem period_derivation [CharZero K] (C : SmoothCurve_1 K) : ∃ d : Derivation K C.field C.field, d ≠ 0 := by
  obtain ⟨-, ⟨t, ht⟩, h⟩ := bound_index.finite_index_condition_42 K C.field (bound_index.dedekind_domain_data_1 K C).1
  have n : D K C.field t ≠ 0 := fun e => one_ne_zero (α := C.field) ((h t ht).1 (by simp [e]))
  rw [Ne, ← Module.forall_dual_apply_eq_zero_iff C.field, not_forall] at n
  obtain ⟨l, hl⟩ := n
  exact ⟨LinearMap.compDer l (D K C.field), fun e => hl (Derivation.congr_fun e t)⟩

theorem eval_ne_zero_iff_eventually {E : Type} [Field E] {σ : E →+* K} {n : ℕ} {a : Fin n → E} (h : σ ∘ a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h (funext fun _ => map_zero σ)

end ValuedRoots
open ValuedRoots

theorem local_valuation_transfer_of_bounds (h : HomogeneousSpanBounds) : Moc_101 := by
  intro Φ Φ' g m _
  obtain ⟨N, hN⟩ := h.bounded_data_1 Φ Φ'
  obtain ⟨c, hc⟩ := h.number_field_zeta_condition_1 Φ.k Φ'.k N Φ.pos Φ'.pos
  refine ⟨c, fun F _ _ P w w' _ hw hw' => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨⟨C, p, hp⟩, -⟩ := bound_index.sharp_mordell_conjecture_holds_3 F K P.C
  obtain ⟨x, hx⟩ : ∃ x : C.FieldValuedPoint, p x.exists_balanced_affine_rescaling = P.x.exists_balanced_affine_rescaling := ⟨_, finiteness_condition_holds_1.rescaling_preserved_by_extension hp P.x⟩
  obtain ⟨t, i, hi, int_109, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.measure_data Φ m F K P w C p x hw hp hx
  obtain ⟨t', i', hi', hZ', E', _, _, σ', a', b', ha', hb', rfl⟩ := h.measure_data Φ' m F K P w' C p x hw' hp hx
  obtain ⟨d, hd⟩ := period_derivation C
  have off : x.exists_balanced_affine_rescaling ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  obtain ⟨S, hq, hS⟩ := h.valued_field_condition_19 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (int_109 ▸ e))
  obtain ⟨S', hq', hS'⟩ := h.valued_field_condition_19 Φ' K ⟨C, t', i', hi'⟩ x d hd (fun e => off (hZ' ▸ e))
  have both : ∀ O : ValuationSubring C.field, Over K O → S.Le S' O ∧ S'.Le S O := fun O hO => by
    obtain ⟨-, e, he⟩ := bound_index.dedekind_domain_data_1 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨O, hO⟩
    have hz' : O.toSubring = localRing_1 z := by rw [← (he z).1, hz]
    obtain ⟨κ, α, m₁, s, h₁, h₂, h₃, h₄⟩ := hS z O hz'
    obtain ⟨κ', α', m₁', s', h₁', h₂', h₃', h_le_5040⟩ := hS' z O hz'
    have e := sta_101 s.1 m₁ m₁' h₁ h₂ h₃ h₁' h₂' h₃' (h₄.trans ((Set.ext_iff.1 (int_109.trans hZ'.symm) z).trans h_le_5040.symm))
    exact ⟨((h.uniform_basis_bound_1 _ O _ _ _ _ _ _ Φ.pos S.ideal_finset_identity s).2 _ _ _ _ _ _ Φ'.pos S'.ideal_finset_identity s').2 e.le,
      ((h.uniform_basis_bound_1 _ O _ _ _ _ _ _ Φ'.pos S'.ideal_finset_identity s').2 _ _ _ _ _ _ Φ.pos S.ideal_finset_identity s).2 e.ge⟩
  have all := hN K C.field d S S' (hq ▸ (field_relation_of_valuation bound_index _ K ⟨C, t, i, hi⟩).1.2.1)
    (hq' ▸ (field_relation_of_valuation bound_index _ K ⟨C, t', i', hi'⟩).1.2.1) fun O hO => (both O hO).1
  obtain ⟨e, he⟩ := bound_index.adapted_family_of_theta_relations K C
  obtain ⟨r₁, r₂⟩ := h.field_valuation_compatibility_1 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (he x) ha hb
  obtain ⟨r₃, r₄⟩ := h.field_valuation_compatibility_1 Φ' K ⟨C, t', i', hi'⟩ x d S' _ _ _ hq' (he x) ha' hb'
  obtain ⟨l, analytic_at_of_local_condition, hl⟩ := h.submodule_exponential_condition K C.field _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ (e x).2 r₁ r₂ r₃ r₄ (both _ (e x).2.1).1
    (both _ (e x).2.1).2 all
  exact hc K E E' σ σ' _ _ _ _ a b a' b' l (eval_ne_zero_iff_eventually ha.1) (eval_ne_zero_iff_eventually hb.1) (eval_ne_zero_iff_eventually ha'.1) (eval_ne_zero_iff_eventually hb'.1) analytic_at_of_local_condition hl

end w_arith.UniformTestBounds.separates_subsets
