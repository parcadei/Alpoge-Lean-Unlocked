module
public import P.LocalValuationCondition_M30898
public import P.AlgOfSizeMono_M83915

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction
open AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds.HeightTransfer_1

variable {G : ℕ → ℕ}

theorem maj_100 (hG : Num_100 G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG.weight_lt_of_boundary_bound _).le

def indexed_field_of_independent_coords (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    FinitelyIndexedField :=
  ⟨P.K, Fin P.n, P.x ∘ T, h⟩

theorem independent_germ_family_bound {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  obtain ⟨j₀, -⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
  have := Fintype.card_le_of_injective T hinj
  simp only [Fintype.card_fin] at this
  exact ⟨by omega, hM⟩

theorem bounded_quotient_algebraic_size (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (E : FinitelyIndexedField) {g : ℕ} {a b : E.K}
    (ha : Alg_102 g E.y a) (hb : Alg_102 g E.y b) : Alg_102 (G (G g)) E.y (a / b) := by
  have hb' := (exists_bihomogeneous_coordinates.1 E g b b hb hb).2.2.2.1
  have ha' := log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 ha (hG.weight_lt_of_boundary_bound g).le
  rw [div_eq_mul_inv]
  exact (exists_bihomogeneous_coordinates.1 E (G g) a b⁻¹ ha' hb').2.1

theorem alg_of_size_inv_1 (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (E : FinitelyIndexedField) {g : ℕ} {a : E.K} (ha : Alg_102 g E.y a) :
    Alg_102 (G g) E.y a⁻¹ :=
  (exists_bihomogeneous_coordinates.1 E g a a ha ha).2.2.2.1

theorem alg_of_size_coordinate_and_inv (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : height_index_condition g P T) (c : Fin P.n) :
    Alg_102 (G g) (P.x ∘ T) (P.x (T c)) ∧ Alg_102 (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := by
  set E := indexed_field_of_independent_coords P T hP.2.1
  have h : Alg_102 (G g) E.y (P.x (T c)) :=
    (exists_bihomogeneous_coordinates.1 E g (P.x 0) (P.x 0) (hP.2.2.1 0) (hP.2.2.1 0)).2.2.2.2.1 c
  exact ⟨h, alg_of_size_inv_1 exists_bihomogeneous_coordinates E h⟩

theorem alg_size_mul_inverse_monomial (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) {e : ℕ} (he : e ≤ g) {a : P.K}
    (ha : Alg_102 g (P.x ∘ T) a) :
    Alg_102 (G (G (G g))) (P.x ∘ T) (a * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  set E := indexed_field_of_independent_coords P T hP.2.1
  let d : Option (Fin P.n × Fin e) → P.K := fun o => o.elim a fun p => (P.x (T p.1))⁻¹
  have dif_105 : (Matrix.diagonal d).det = a * (∏ c, (P.x (T c))⁻¹) ^ e := by
    rw [Matrix.det_diagonal, Fintype.prod_option, Fintype.prod_prod_type, ← Finset.prod_pow]
    simp [d]
  have hg₁ : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have ha₁ : Alg_102 (G g) E.y a := log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 ha hg₁
  have ha₂ : Alg_102 (G (G g)) E.y a := log_derivative_unit_det_criterion.MatrixNormConvexity.alg_111 ha₁ (hG.weight_lt_of_boundary_bound _).le
  have house_zero_2 : Alg_102 (G (G g)) E.y 0 := by
    simpa using (exists_bihomogeneous_coordinates.1 E (G g) a a ha₁ ha₁).2.2.2.2.2 0 (by simp)
  have hentry : ∀ i j, Alg_102 (G (G g)) E.y (Matrix.diagonal d i j) := by
    intro i j
    show Alg_102 (G (G g)) (P.x ∘ T) (Matrix.diagonal d i j)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rcases i with _ | p
      · exact ha₂
      · exact (alg_of_size_coordinate_and_inv exists_bihomogeneous_coordinates hP p.1).2
    · exact house_zero_2
  have hcard : Fintype.card (Option (Fin P.n × Fin e)) ≤ G (G g) := by
    have hn := (independent_germ_family_bound hP).1
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h₁ : P.n * e + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h₂ : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h₁.trans (h₂.trans ((hG.2 g).trans (hG.weight_lt_of_boundary_bound _).le))
  rw [← dif_105]
  exact (exists_bihomogeneous_coordinates.2.1 E (G (G g)) _).2 (Matrix.diagonal d) hcard hentry

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction
