module
public import P.PointTransferHypotheses_M87404
public import P.EffectiveFormBoundMono_M83746

public section

namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

variable {a : ℕ} {G G' : ℕ → ℕ}

namespace SublatticeShiftAndTailConditions

theorem lev_100 (h : SublatticeShiftAndTailConditions a G) (b : ℕ) : a + b + 2 ≤ G b := (Nat.le_self_pow (by norm_num) _).trans (h.scaled_span_pow_mul_mem b)

theorem maj_100 (h : SublatticeShiftAndTailConditions a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  have le : id ≤ G := fun x => le_trans (by change x ≤ a + x + 2; omega) (h.lev_100 x)
  (h.mono.iterate i hb).trans (Function.monotone_iterate_of_id_le le hij b')

theorem le_iterate_of_growth (h : SublatticeShiftAndTailConditions a G) (i b : ℕ) : b ≤ G^[i] b := h.maj_100 (Nat.zero_le i) le_rfl

theorem add_le_iterate_succ_of_le_iterate_2 (h : SublatticeShiftAndTailConditions a G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := h.lev_100 (G^[i] b)
    rw [Function.iterate_succ_apply']
    omega

theorem apply_le_iterate_succ (h : SublatticeShiftAndTailConditions a G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.mono hx

theorem pow_le_span_bounded_monomials (h : SublatticeShiftAndTailConditions a G) {x i b : ℕ} (hx : x ≤ a + G^[i] b + 2) : x ^ 4 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_left hx 4).trans (h.scaled_span_pow_mul_mem _)

theorem add_mul_le_iterate (h : SublatticeShiftAndTailConditions a G) {x y i b : ℕ} (hx : x ≤ a + G^[i] b) (hy : y ≤ a + G^[i] b) :
    4 * (x * y + x + y + 1) ≤ G^[i + 1] b := by
  refine le_trans ?_ (h.pow_le_span_bounded_monomials le_rfl)
  generalize a + G^[i] b = t at hx hy
  have h₁ : (x + 1) * (y + 1) ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 2 * 2 ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  calc 4 * (x * y + x + y + 1) = 2 * 2 * ((x + 1) * (y + 1)) := by ring
    _ ≤ (t + 2) * (t + 2) * ((t + 2) * (t + 2)) := Nat.mul_le_mul h₂ h₁
    _ = (t + 2) ^ 4 := by ring

theorem specialization_bound_of_alg_size (h : SublatticeShiftAndTailConditions a G) {K F τ : Type} [Field K] [CharZero K] [Field F] [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g s : ℕ} (hs : G g ≤ s) {z : FieldValuedPoint K F} (hz : point_complexity_bound s y z) {x : K}
    (hx : Alg_102 g y x) (hx₀ : x ≠ 0) : z.val x * z.val x⁻¹ = 1 := by
  have inv := (h.alg_size_arithmetic ⟨K, τ, y, hy⟩ g x x hx hx).2.2.2.1
  have hg : g ≤ s := le_trans (by have := h.lev_100 g; omega) hs
  have h₁ := hz x (alg_111 hg hx)
  have h₂ := hz x⁻¹ (alg_111 hs inv)
  rw [val_eq_hom_of_mem z h₁, val_eq_hom_of_mem z h₂, ← map_mul, ← map_one z.φ]
  exact congrArg z.φ (Subtype.ext (mul_inv_cancel₀ hx₀))

theorem derivation_basis_consequence (h : SublatticeShiftAndTailConditions a G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : admissible_pair_indices a P T)
    (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {g : ℕ} {u : Fin P.n → P.K} (hu : ∀ l, Alg_102 g (P.x ∘ T) (u l)) :
    Alg_102 (G^[4] g) (P.x ∘ T) (P.der_117 u) := by
  have law := h.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := h.alg_size_arithmetic ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have entry : ∀ i j, Alg_102 (G (G (G g))) (P.x ∘ T) (P.aev_100 j (u i) / u i) := fun i j => by
    obtain ⟨-, -, -, inv, -, int⟩ := am g (u i) (u i) (hu i) (hu i)
    have aev_100 := law.deriv (G g) (P.aev_100 j) (u i) (fun l => by
      change Alg_102 _ _ (P.aev_100 j (P.x (T l)))
      rw [hD l j]
      split_ifs
      · simpa using int 1 Nat.one_le_two_pow
      · simpa using int 0 (Nat.zero_le _)) (alg_111 (h.le_iterate_of_growth 1 g) (hu i))
    rw [div_eq_mul_inv]
    exact (am _ _ _ aev_100 (alg_111 (h.le_iterate_of_growth 1 _) inv)).2.1
  exact law.det _ _ fun i j => entry _ _

end SublatticeShiftAndTailConditions

namespace SiegelGeneratorStep

theorem le (h : SiegelGeneratorStep a G G') {i b b' : ℕ} (hi : i ≤ 99) (hb : b ≤ b') : G^[i] b ≤ G' b' :=
  (h.1.maj_100 hi hb).trans (h.2 b')

theorem iterate_le_size_add_mul (h : SiegelGeneratorStep a G G') {i L : ℕ} (hi : i ≤ 99 * L) (b : ℕ) : G^[i] b ≤ G'^[L] b := by
  refine (h.1.maj_100 hi le_rfl).trans ?_
  rw [Function.iterate_mul]
  exact (h.1.mono.iterate 99).iterate_le_of_le h.2 L b

end SiegelGeneratorStep

end w_arith.LogarithmicHeights_1
