module
public import P.LocalValuationCondition_M30898
public import P.IsAlgebraicAdjoinOfAlgOfSize_M37561
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction
open AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.bombieri_lang_height_hypothesis

theorem transcendence_basis_valuation_bound {G : ℕ → ℕ} (alg : differential_point_height_condition G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)}
    (h_loc_17789 : IsTranscendenceBasis ℚ (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x ∘ T))
    (O : ValuationSubring P.K) (O' : ValuationSubring (AlgebraicClosure P.K))
    (h_loc_12522 : ∀ a : P.K, algebraMap P.K _ a ∈ O' ↔ a ∈ O) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) {g : ℕ}
    (hn : P.n ≤ g) (hM : P.M + 1 ≤ g) (hx : ∀ l, Alg_102 g (P.x ∘ T) (P.x l))
    (θ : Derivation ℚ P.K P.K) (hθ : ∀ a, Alg_102 (G g) (P.x ∘ T) a → θ a / a ∈ O)
    (D : Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K))
    (hD : ∀ a, D (algebraMap P.K _ a) = algebraMap P.K _ (θ a)) (z : AlgebraicClosure P.K)
    (hz : Alg_102 g (algebraMap P.K _ ∘ P.x ∘ T) z) : D z / z ∈ O' := by
  let E : FinitelyIndexedField := ⟨AlgebraicClosure P.K, Fin P.n, algebraMap P.K _ ∘ P.x ∘ T, h_loc_17789.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = algebraMap P.K _ q from (map_ratCast _ q).symm, h_loc_12522]
    exact hQ q
  have map_product_le_add_degree_1 : E.Inv_100 g (algebraMap P.K E.K ∘ P.x) := by
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩
    exact (log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_size_map_iff _ _ _).2 (hx l)
  have hB : derivation_size_condition E O' False D (gen (algebraMap P.K E.K ∘ P.x)) (G g) := by
    intro a ha hs
    obtain ⟨a₀, rfl⟩ := log_derivative_unit_det_criterion.MatrixNormConvexity.exists_preimage_of_mem_generated P ha
    refine ⟨?_, fun h => h.elim⟩
    rw [hD, ← map_div₀, O'.valuation_le_one_iff, h_loc_12522]
    exact hθ a₀ ((log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_size_map_iff _ _ _).1 hs)
  have h := (alg E O' g (Fin (P.M + 1)) (algebraMap P.K E.K ∘ P.x) hQ' map_product_le_add_degree_1 False D hB z
    (log_derivative_unit_det_criterion.MatrixNormConvexity.algebraic_over_generators_and_basis P z) hz).1
  exact (O'.valuation_le_one_iff _).1 h

theorem algebraic_of_basis_or_inv_mem {M : Type} [Field M] [CharZero M] {s : ℕ} {y : Fin s → M}
    (hy : IsTranscendenceBasis ℚ y) (R : Subalgebra ℚ M) (hR : ∀ c, y c ∈ R ∨ (y c)⁻¹ ∈ R)
    (x : M) : IsAlgebraic R x := by
  set F := IntermediateField.adjoin ℚ (R : Set M)
  have definable_irreducible_chart_criterion : ∀ c, y c ∈ F := by
    intro c
    rcases hR c with h | h
    · exact IntermediateField.subset_adjoin ℚ _ h
    · simpa using F.inv_mem (IntermediateField.subset_adjoin ℚ (R : Set M) h)
  have hle : IntermediateField.adjoin ℚ (Set.range y) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 definable_irreducible_chart_criterion)
  have h₁ := hy.isAlgebraic_field
  let : Algebra (IntermediateField.adjoin ℚ (Set.range y)) F :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin ℚ (Set.range y)) F M :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h₂ : Algebra.IsAlgebraic F M :=
    Algebra.IsAlgebraic.tower_top (K := IntermediateField.adjoin ℚ (Set.range y)) F
  have h₃ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (R : Set M)) M :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 h₂
  rw [Algebra.adjoin_eq] at h₃
  exact h₃.isAlgebraic x

theorem transcendence_basis_of_algebraic_tower {M ι κ : Type} [Field M] [CharZero M] [Fintype ι] [Fintype κ]
    {x : ι → M} {y : κ → M} (hx : IsTranscendenceBasis ℚ x) (hy : IsTranscendenceBasis ℚ y) :
    Fintype.card ι = Fintype.card κ := by
  have h := hx.cardinalMk_eq hy
  simpa [Cardinal.mk_fintype] using h

theorem two_sided_phase_product_identity {M : Type} [Field M] (O : ValuationSubring M) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M) (h : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  let B : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨_, h i j⟩
  have hB : A = O.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

theorem is_integral_det {M : Type} [Field M] [CharZero M] (R : Subalgebra ℚ M) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M) (h : ∀ i j, IsIntegral R (A i j)) : IsIntegral R A.det := by
  let S := integralClosure R M
  let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨_, h i j⟩
  have hB : A = S.val.toRingHom.mapMatrix B := by
    ext i j
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction
