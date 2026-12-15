module

public import P.ControlledDifferential_M72641
public import P.SupportTransferOfAdmissible_M21893
public import P.TendstoOfFlatValuationTransfer_M55284
import P.CompatibleTorsionAction_M92246

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev finite_index_bound_2 (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def trace_square_real_le {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F)
    (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def monomial_parameter_count_condition (D i : ℕ) (p : MonomialParameters) (x x' w s q C : ℕ) : Prop :=
  ∀ (J PrimeAdicLiftingHypotheses : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card PrimeAdicLiftingHypotheses ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ CompatibleTorsionAction : ((J × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ J × BranchedFiberData x' w) ⊕ (J × finite_index_bound_2 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → DifferentialHeightData,
  joint_weight_filtration (C * N * (s + w)) CompatibleTorsionAction ∧ (∀ z, LieSupportProjector i (i + 1) (CompatibleTorsionAction z) ∧ isi_100 D (CompatibleTorsionAction z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F, lifting_coefficient_condition (fun j k => c (j, k)) →
    finite_family_count_condition D i p (2 * N) (N * (x * w))
      (fun z : J × BranchedFiberData x' w → F => algebraic_independent_of_adjoin_eq_top (∀ a b, compatible_rows (fun j k => c (j, k)) a b →
        ∀ k, z (a, k) = z (b, k)))
      (fun z y => CompatibleTorsionAction (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) (fun _ y => trace_square_real_le y) ∧
    (∀ z y, CompatibleTorsionAction (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * trace_square_real_le y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, CompatibleTorsionAction (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × finite_index_bound_2 x → F, CutOutInWeight_1 (fun r : J × BranchedFiberData x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) *
        (CompatibleTorsionAction (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y)

private def reassociate_height_indices (R : Type) : HeightTransfer_1.EvenHeightInequalities (Bool ⊕ R) ≃ (Bool × Bool) ⊕ HeightTransfer_1.EvenHeightInequalities R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma encoding_card_bound {PrimeAdicLiftingHypotheses : Type} [Fintype PrimeAdicLiftingHypotheses] {x k τ C w : ℕ} (h1 : card PrimeAdicLiftingHypotheses ≤ τ)
    (h2 : 2 * k ≤ τ) (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransfer_1.FiniteAdditiveEncoding PrimeAdicLiftingHypotheses (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1)
      w) := by
  have e {α β : Type} [Fintype α] [Fintype β] (h : card α ≤ card β) : α ↪ β :=
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨e (by simp <;> omega), e (by simp <;> omega), e (by simp <;> omega),
    e (by simp <;> omega), e (by simp <;> omega), (reassociate_height_indices _).trans ((Equiv.refl _).sumCongr
      (Fintype.equivFinOfCardEq (by simp <;> omega))), e (by simp <;> omega), fun _ _ => rfl⟩

private lemma index_card_add_error_bound {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w)
    (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a) (hC : C = 10 ^ 5 * (x + 1) * a) (tez_100 : C + 99 * τ ≤ w) :
    card (finite_index_bound_2 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) +
      50 * a * (k + 1 + card (HeightTransfer_1.RationalMatrixFamilyBounds (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransfer_1.EvenHeightInequalities (Bool ⊕ Fin (2 * x + 1)) ×
        HeightTransfer_1.differential_growth_estimate (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransfer_1.ApproximateDerivation_1 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransfer_1.ApproximateDerivation_1 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have h_le_6298 : 10 ^ 5 * (x + 1) ≤ C := by rw [hC]; exact Nat.le_mul_of_pos_right _ a1
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option]
  have hlo_156 : 4 * x + 10 ≤ 10 * (x + 1) := by omega
  have vector_submodule_of_matrix := Nat.mul_le_mul hlo_156 (show τ + C + 2 + w ≤ 3 * w by omega)
  have block_matrix_data := Nat.mul_le_mul hlo_156 (show 4 * x + 13 + τ + w ≤ 3 * w by omega)
  have hxw : x ≤ x * w := Nat.le_mul_of_pos_right x (by omega)
  have differential_field_condition_11 := Nat.mul_le_mul_left a (show k + 2 * τ + 7 + 2 * card L ≤ 2 * ((x + 1) * w) by linarith)
  have h_loc_13343 : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  have hCs : 1000 * s ≤ C * s := Nat.mul_le_mul_right s (by omega)
  have hay : (x + 1) * w ≤ a * ((x + 1) * w) := Nat.le_mul_of_pos_left _ a1
  have hy : 1000 ≤ (x + 1) * w := by linarith [Nat.zero_le (x * w)]
  constructor <;> linarith

private lemma weighted_product_le_of_bounds {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) :
    (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at hq h1 h2 hx
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : (f * (x + 3) * w : ℝ) ≤ N * w / q := by rw [le_div_iff₀ hq]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w),
    (by positivity : (0 : ℝ) ≤ n * w),
    mul_nonneg (by positivity : (0 : ℝ) ≤ f * w) (sub_nonneg.2 hx)]

theorem transfer (x q : ℕ) (hq : 0 < q) :
    ∃ C, ∀ (V : Val) (D i : ℕ) (p : MonomialParameters) (x' w s : ℕ), x' ≤ x →
    monomial_parameter_condition D i p x x' w s → monomial_parameter_count_condition D i p x x' w s q C := by
  obtain ⟨C, hC⟩ : ∃ C,
      C = 10 ^ 5 * (x + 1) * 2 ^ HeightTransfer_1.finite_degree_bound (2 * (q * (x + 3)) * (q * (x + 3))) := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, hA1, hA2, complex_derivative_eq, matrix_differential_eq, matrix_submodule_law⟩ J PrimeAdicLiftingHypotheses _ _ N k τ blo_104 hN hK hk hw => ?_⟩
  have a1 : 1 ≤ 2 ^ HeightTransfer_1.finite_degree_bound (2 * (q * (x + 3)) * (q * (x + 3))) := Nat.one_le_two_pow
  have integral_finset : 100 * (x + 1) ≤ C := by rw [hC]; nlinarith
  have tez_100 : C + 99 * τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 99 ≤ C by omega)]
  obtain ⟨E⟩ := encoding_card_bound (x := x) hK hk integral_finset tez_100
  obtain ⟨g, hg⟩ := exists_map_hitting_large_finsets (J := J) (q * (x + 3))
  let g' : ℕ → Equiv.Perm J := fun r =>
    if h : r < 2 * (q * (x + 3)) * (q * (x + 3)) then g ⟨r, h⟩ else 1
  have hg' : ∀ A B : Finset J, card J < q * (x + 3) * #A → card J < q * (x + 3) * #B →
      ∃ r < 2 * (q * (x + 3)) * (q * (x + 3)), ∃ a ∈ A, g' r a ∈ B := fun A B h1 h2 => by
    obtain ⟨r, a, ha, hb⟩ := hg A B h1 h2
    exact ⟨r, r.2, a, ha, by simpa [g', r.2] using hb⟩
  have hk' : card J ≤ 2 ^ k := blo_104.trans hN
  have hn : card J < 2 ^ (k + 1) := hk'.trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
  have eL : (card (BranchedFiberData x' w) : ℝ) = x' * w := by simp [BranchedFiberData]
  have hL : card (BranchedFiberData x' w) ≤ x * w := by simpa [BranchedFiberData] using Nat.mul_le_mul_right w hx
  have hH : HeightTransfer_1.MaskedCoefficientBounds D i p ((x + 1) * w : ℝ) A := ⟨fun b a θ y h => (complex_derivative_eq b a θ y h).1,
    fun b a θ y h => (complex_derivative_eq b a θ y h).2, matrix_differential_eq, fun a => (matrix_submodule_law a).mono (by rw [eL]; linarith)⟩
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := index_card_add_error_bound (s := s) hL hk a1 hC tez_100
  refine ⟨E.CompatibleTorsionAction g' _ A, (HeightTransfer_1.joint_filtration_of_card_bound E g' _ hA1 hk' hn).mono
    ((Nat.mul_le_mul blo_104 hs1).trans_eq (by ring)) fun _ => rfl, fun z => ?_, fun c hc => ?_⟩
  · exact (HeightTransfer_1.representation_count_le_pow E g' _ hA2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul blo_104 det_eq_weight_two_minor).trans_eq (by ring)))
  obtain ⟨μ, hμ⟩ := HeightTransfer_1.exists_matching_of_lifting hc
  refine ⟨(HeightTransfer_1.finite_count_of_weighted_sum E g' _ hk' hn hH hμ).mono (by omega) (Nat.mul_le_mul blo_104 hL),
    HeightTransfer_1.slice_weight_le_twice_count E g' _ hk' hn hH hμ, HeightTransfer_1.coordinates_eq_of_nonzero_realization E g' _ hk' hn hH hμ, fun α => ?_⟩
  refine (HeightTransfer_1.weighted_cutout_bound E g' _ hk' hn hH hμ (by positivity) α).mono ?_
  have := weighted_product_le_of_bounds (w := w) hq hx
    (hμ.block_weight_le E.e₄ E.e₅ (HeightTransfer_1.weighted_product_pos_and_bound g' (2 * (q * (x + 3)) * (q * (x + 3))) c (k + 1)))
    ((hμ.integral_coordinate_specialization (g := g') hg').trans blo_104)
  rw [eL]; linarith

end
end Ari_102.PolynomialEliminationData
