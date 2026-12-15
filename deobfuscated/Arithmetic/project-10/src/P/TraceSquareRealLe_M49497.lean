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
def trace_square_real_le {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def monomial_parameter_count_condition (D i : ℕ) (p : MonomialParameters) (x x' w s q C : ℕ) : Prop := ∀ (J PrimeAdicLiftingHypotheses : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card PrimeAdicLiftingHypotheses ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ CompatibleTorsionAction : ((J × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ J × BranchedFiberData x' w) ⊕ (J × finite_index_bound_2 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → DifferentialHeightData,
  joint_weight_filtration (C * N * (s + w)) CompatibleTorsionAction ∧ (∀ z, LieSupportProjector i (i + 1) (CompatibleTorsionAction z) ∧ isi_100 D (CompatibleTorsionAction z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F, lifting_coefficient_condition (fun j k => c (j, k)) →
    finite_family_count_condition D i p (2 * N) (N * (x * w)) (fun z : J × BranchedFiberData x' w → F => algebraic_independent_of_adjoin_eq_top (∀ a b, compatible_rows (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => CompatibleTorsionAction (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y) (fun _ y => trace_square_real_le y) ∧
    (∀ z y, CompatibleTorsionAction (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * trace_square_real_le y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, CompatibleTorsionAction (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × finite_index_bound_2 x → F, CutOutInWeight_1 (fun r : J × BranchedFiberData x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) * (CompatibleTorsionAction (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y)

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

private lemma encoding_card_bound {PrimeAdicLiftingHypotheses : Type} [Fintype PrimeAdicLiftingHypotheses] {x k τ C w : ℕ} (h1 : card PrimeAdicLiftingHypotheses ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransfer_1.FiniteAdditiveEncoding PrimeAdicLiftingHypotheses (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (reassociate_height_indices _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma index_card_add_error_bound {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (tez_100 : C + 99 * τ ≤ w) :
    card (finite_index_bound_2 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (HeightTransfer_1.RationalMatrixFamilyBounds (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransfer_1.EvenHeightInequalities (Bool ⊕ Fin (2 * x + 1)) × HeightTransfer_1.differential_growth_estimate (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransfer_1.ApproximateDerivation_1 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransfer_1.ApproximateDerivation_1 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have evr_100 : card (HeightTransfer_1.ApproximateDerivation_1 (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have blm_100 : card (finite_index_bound_2 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have def_100 : card (HeightTransfer_1.EvenHeightInequalities (Bool ⊕ Fin (2 * x + 1)) × HeightTransfer_1.differential_growth_estimate (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have par_102 : k + 1 + card (HeightTransfer_1.RationalMatrixFamilyBounds (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have auxiliary_height_bound : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have polynomial_matrix_data_1 := Nat.mul_le_mul_left (50 * a) par_102
  have ideal_polynomial_data := Nat.mul_le_mul_right ((x + 1) * w) a1
  have hlo_149 := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have assemble_block_matrix : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, assemble_block_matrix]
  constructor <;> linarith

private lemma weighted_product_le_of_bounds {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : MonomialParameters) (x' w s : ℕ), x' ≤ x →
    monomial_parameter_condition D i p x x' w s → monomial_parameter_count_condition D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ HeightTransfer_1.finite_degree_bound M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, root_pairing_trichotomy_2, derivative_independence, differential_independence_3⟩ J PrimeAdicLiftingHypotheses _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have tez_100 : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (BranchedFiberData x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := encoding_card_bound (x := x) h3 h4 (by omega) tez_100
  obtain ⟨g₀, hg₀⟩ := hM ▸ exists_map_hitting_large_finsets (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : HeightTransfer_1.MaskedCoefficientBounds D i p ((x + 1) * w) A := ⟨fun b a θ y h => (root_pairing_trichotomy_2 b a θ y h).1, fun b a θ y h => (root_pairing_trichotomy_2 b a θ y h).2,
    derivative_independence, fun a => (differential_independence_3 a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := index_card_add_error_bound (s := s) hL h4 a1 hC tez_100
  refine ⟨E.CompatibleTorsionAction g M A, growth_le_of_power_bound (HeightTransfer_1.joint_filtration_of_card_bound E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (HeightTransfer_1.representation_count_le_pow E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c wed_100 => ?_⟩
  obtain ⟨μ, hμ⟩ := HeightTransfer_1.exists_matching_of_lifting wed_100
  refine ⟨(HeightTransfer_1.finite_count_of_weighted_sum E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), HeightTransfer_1.slice_weight_le_twice_count E g M hk hn host hμ,
    HeightTransfer_1.coordinates_eq_of_nonzero_realization E g M hk hn host hμ, fun α => (HeightTransfer_1.weighted_cutout_bound E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := weighted_product_le_of_bounds hq hx (hμ.block_weight_le (g := g) (D := M) E.e₄ E.e₅ (HeightTransfer_1.weighted_product_pos_and_bound g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.integral_coordinate_specialization hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end Ari_102.PolynomialEliminationData
