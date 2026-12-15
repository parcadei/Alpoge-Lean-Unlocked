module

public import P.DifferentialExactness_M81153

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

variable {ι α β γ : Type} [Fintype α] [Fintype β]

def derivation_minor_term {K L : Type} [Field K] [Field L] [Algebra K L] (T : L) (w : ι → K) : Option ι → L :=
  fun o => o.elim T fun i => algebraMap K L (w i)

def filtered_piece_le_homogeneous_image {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S]
    (x : Option ι → S) : Fin m → S :=
  fun j => ∑ q, (ℓ j q : S) * exists_homogeneous_tensor_poly ρ θ u x q

structure Cone {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  y : L
  Y : MvPolynomial (Option ι) ℤ
  den : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ height_polynomial_bound s F ∧ (∀ j q, (ℓ j q).natAbs ≤ s) ∧ Bounded_1 s Y ∧ Bounded_1 s den
  ne_zero : 0 < wt ∧ 0 < lead ∧ aeval w den ≠ 0
  monic : F.Monic
  homogeneous : ∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)
  indep : AlgebraicIndependent ℚ (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y = 0 ↔ F ∣ P
  integral : ∀ q, ∃ W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), W.Monic ∧ height_polynomial_bound s W ∧
    W.eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom ((lead : L) * exists_homogeneous_tensor_poly ρ θ u (derivation_minor_term T w) q) = 0
  exists_relation_nonzero_mod_residue : (algebraMap K L (aeval w den)) * y = aeval (derivation_minor_term T w) Y ∧
    ∀ o, derivation_minor_term T w o ∈ IntermediateField.adjoin (gen (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))) {y}

structure ProjectiveImageCriterion {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (v : γ → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  exists_finite_bihomogeneous_relations : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  off : MvPolynomial ι ℤ
  y : L
  size : n + wt + lead ≤ s ∧ height_polynomial_bound s F ∧ Bounded_1 s Δ ∧ (∀ o, height_polynomial_bound s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ Bounded_1 s off ∧ N ≤ s ∧ (∀ k, height_polynomial_bound s (exists_finite_bihomogeneous_relations k) ∧ height_polynomial_bound s (eqn k)) ∧
    (∀ i, Bounded_1 s (rel i)) ∧ ∀ i, s ≤ i → rel i = 0
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  indep : AlgebraicIndependent ℚ (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y = 0 ↔ F ∣ P
  count_eq_sum_card : ∀ o, (num o).eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y =
    aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w)) Δ * derivation_minor_term T w o
  unit : ∃ (i : β) (j : γ) (a : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (k : ℕ),
    a.eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y *
      (derivation_minor_term T w none * derivation_minor_term T w (some (u i)) * derivation_minor_term T w (some (v j))) =
        aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w)) Δ ^ k
  integral_polynomial_condition_79 : (∀ j, (exists_finite_bihomogeneous_relations (base j)).eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y =
      aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w)) Δ * filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w) j) ∧
    ∀ q, (exists_finite_bihomogeneous_relations (product q)).eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y =
      aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w)) Δ * ((lead : L) * exists_homogeneous_tensor_poly ρ θ u (derivation_minor_term T w) q)
  integral_polynomial_eq : ∀ k, (eqn k).eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom
    ((exists_finite_bihomogeneous_relations k).eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y / aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w)) Δ) = 0
  relations : RingHom.ker (aeval (R := ℚ) fun k => (exists_finite_bihomogeneous_relations k).eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y /
      aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w)) Δ) =
    Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i))
  closed : IsIntegrallyClosed (number_field_absolute_value_condition_33.rat_adjoin_range fun k => (exists_finite_bihomogeneous_relations k).eval₂ (aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w))).toRingHom y /
      aeval (filtered_piece_le_homogeneous_image ℓ ρ θ u (derivation_minor_term T w)) Δ)
  exists_theta_mem_mul_with_smul_identity : ∀ (L' : Type) [Field L'] (x : ι → L'), Specialises_1 w x → aeval x off ≠ 0 →
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

section
variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {v : γ → ι} {T : L}

def ProjectiveImageCriterion.value_1 (M : ProjectiveImageCriterion s ρ w θ u v T n) : Fin M.N → L :=
  fun k => (M.exists_finite_bihomogeneous_relations k).eval₂ (aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w))).toRingHom M.y /
    aeval (filtered_piece_le_homogeneous_image M.ℓ ρ θ u (derivation_minor_term T w)) M.Δ

structure The_100 (s' : ℕ) (M : ProjectiveImageCriterion s ρ w θ u v T n) where
  res : MvPolynomial (Fin (n + 1)) ℤ
  rel : ℕ → MvPolynomial (Fin M.N) ℤ
  size : Bounded_1 s' res
  ne_zero : res ≠ 0
  frobenius_lift_approximation : ∀ i, aeval M.value_1 (rel i) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin M.N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ M.base) M.Δ = 0 →
    aeval (z ∘ M.base ∘ Fin.succ) res ≠ 0 → integer_polynomial_relations_at_tuple (n + 2) rel z (· ≠ 0)
end

def framed_cone_existence : Prop := ∀ G, Num_100 G → w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G → ∀ (E : FinitelyIndexedField) (s ρ : ℕ) (ι α β : Type) [Fintype ι]
  [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (T : E.τ → α), E.Inv_100 s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra E.K L) (X : L) (n : ℕ), Transcendental E.K X ∧
      Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u X n)

def integral_extension_condition_10 : Prop := ∀ G, Num_100 G → w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G → ∀ (E : FinitelyIndexedField) (s ρ n : ℕ) (ι α β γ L : Type)
  [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (X : L), E.Inv_100 s w → card α + card β + ρ ≤ s → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    Transcendental E.K X →
    Cone s ρ w θ u X n → Nonempty (ProjectiveImageCriterion (G^[99 ^ 2] s) ρ w θ u v X n)

def integral_extension_condition_53 : Prop := ∀ G, Num_100 G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type) [Fintype α] [Fintype β] [Field K]
  [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (X : L),
    ProjectiveImageCriterion s ρ w θ u v X n → ∃ M : ProjectiveImageCriterion (G^[99 ^ 2] s) ρ w θ u v X n,
      M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0

def substitution_of_integral_polynomial_tests : Prop := local_relation_bound → ∀ G, Num_100 G → w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type)
  [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι)
  (v : γ → ι) (X : L) (M : ProjectiveImageCriterion s ρ w θ u v X n), M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0 →
    Nonempty (The_100 (G^[99 ^ 2] s) M)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth
