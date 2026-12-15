module

public import P.Value_M88451

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

section
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

def cone_coordinates_1 (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) : Fin (n + 2) → L := filtered_piece_le_homogeneous_image C.ℓ ρ θ u (derivation_minor_term T w)

def eval_nested_mv_polynomial (C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) : L :=
  P.eval₂ (aeval (cone_coordinates_1 C)).toRingHom C.y

end

def ValuationUnitChart : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ n : ℕ) (ι α β : Type)
  [Fintype α] [Fintype β] (w : ι → K) (θ : α → ι) (u : β → ι) (T : L), Transcendental K T →
    ∀ C : local_bound_of_relation_and_growth.Cone s ρ w θ u T n, ∃ c : K, C.y = algebraMap K L c * T ^ C.wt

def integral_polynomial_condition : Prop := ValuationUnitChart → ∀ G, Num_100 G → w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G → ∀ (E : FinitelyIndexedField) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.Inv_100 s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : local_bound_of_relation_and_growth.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ) (N : ℕ)
    (exists_finite_bihomogeneous_relations eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (base : Fin (n + 2) → Fin N)
    (product : β × α × α → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ),
    (Bounded_1 (G^[2000] s) D ∧ N ≤ G^[2000] s ∧
      (∀ k, height_polynomial_bound (G^[2000] s) (exists_finite_bihomogeneous_relations k) ∧ height_polynomial_bound (G^[2000] s) (eqn k)) ∧
      (∀ i, Bounded_1 (G^[2000] s) (rel i)) ∧ ∀ i, G^[2000] s ≤ i → rel i = 0) ∧
    D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ Polynomial.C D ∈ Ideal.span {C.F, C.F.derivative} ∧
    (∀ k, (eqn k).Monic) ∧
    (∀ j, eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations (base j)) = aeval (cone_coordinates_1 C) D * cone_coordinates_1 C j) ∧
    (∀ q, eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations (product q)) = aeval (cone_coordinates_1 C) D * ((C.lead : L) * exists_homogeneous_tensor_poly ρ θ u (derivation_minor_term X w) q)) ∧
    (∀ k, (eqn k).eval₂ (aeval (cone_coordinates_1 C)).toRingHom (eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations k) / aeval (cone_coordinates_1 C) D) = 0) ∧
    RingHom.ker (aeval (R := ℚ) fun k => eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations k) / aeval (cone_coordinates_1 C) D) =
      Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∧
    IsIntegrallyClosed (number_field_absolute_value_condition_33.rat_adjoin_range fun k => eval_nested_mv_polynomial C (exists_finite_bihomogeneous_relations k) / aeval (cone_coordinates_1 C) D)

def invariant_pair_family : Prop := ValuationUnitChart → ∀ G, Num_100 G → w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G → ∀ (E : FinitelyIndexedField) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.Inv_100 s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : local_bound_of_relation_and_growth.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    Bounded_1 (G^[2000] s) D ∧ (∀ o, height_polynomial_bound (G^[2000] s) (num o)) ∧ D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) ∧
    ∀ o, eval_nested_mv_polynomial C (num o) = aeval (cone_coordinates_1 C) D * derivation_minor_term X w o

def cone_evaluation_after_clearing_minors : Prop := ValuationUnitChart → ∀ G, Num_100 G → w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G → ∀ (E : FinitelyIndexedField) (s g ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.Inv_100 s w → card α + card β + ρ ≤ s → s ≤ g → Transcendental E.K X →
  ∀ (C : local_bound_of_relation_and_growth.Cone s ρ w θ u X n) (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    Bounded_1 g D → (∀ o, height_polynomial_bound g (num o)) → D ≠ 0 → D.IsHomogeneous D.totalDegree →
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) →
    (∀ o, eval_nested_mv_polynomial C (num o) = aeval (cone_coordinates_1 C) D * derivation_minor_term X w o) →
    ∀ a b : ι, w a ≠ 0 → w b ≠ 0 → ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ)
      (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      Bounded_1 (G^[2000] g) D' ∧ height_polynomial_bound (G^[2000] g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      eval_nested_mv_polynomial C p * (derivation_minor_term X w none * derivation_minor_term X w (some a) * derivation_minor_term X w (some b)) = aeval (cone_coordinates_1 C) D'

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10
