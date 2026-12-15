module

public import P.ChainOfInjectiveReindexing_M07105

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop}

lemma ClosedProjectiveEmbedding.mono {𝒜 c nR N K log_growth_bound_1 s measure_element Φ c' h_arg_14474 N' K' h_loc_16005 h_loc_8299 Φ'} (h : ClosedProjectiveEmbedding 𝒜 c D nR N K log_growth_bound_1 s measure_element Φ) (hc : c ≤ c')
    (hR : nR ≤ h_arg_14474) (hN : N ≤ N') (hK : K ≤ K') (hY : log_growth_bound_1 ≤ h_loc_16005) (hX : measure_element ≤ h_loc_8299) (hΦ : Φ ≤ Φ') :
    ClosedProjectiveEmbedding 𝒜 c' D h_arg_14474 N' K' h_loc_16005 s h_loc_8299 Φ' := by
  obtain ⟨X, _, _, π, Ψ, h_arg_4041, ⟨Y, _, e, h_arg_8994, comm⟩, state, wedge_derivative_formula⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h_arg_4041.trans hX, ⟨Y, _, e, h_arg_8994.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    wedge_derivative_formula.trans hΦ⟩

lemma ClosedProjectiveEmbedding.measure_element_nonneg {𝒜 c nR N K log_growth_bound_1 s measure_element Φ} (h : ClosedProjectiveEmbedding 𝒜 c D nR N K log_growth_bound_1 s measure_element Φ) : 0 ≤ measure_element := by
  obtain ⟨X, _, _, _, _, h_arg_4041, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) h_arg_4041

lemma ClosedProjectiveEmbedding.up {𝒜 c q nR N K log_growth_bound_1 s measure_element Φ} (h : ClosedProjectiveEmbedding 𝒜 c D nR N K log_growth_bound_1 s measure_element Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    ClosedProjectiveEmbedding (𝒜.up q) 0 D nR N K log_growth_bound_1 s measure_element Φ := by
  obtain ⟨X, _, _, π, Ψ, h_arg_4041, sym, state, wedge_derivative_formula⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h_arg_4041, sym, state.up hK hq, wedge_derivative_formula⟩

lemma PeriodDomainRepresentation.next_next_eq_self (𝒜 : PeriodDomainRepresentation) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [PeriodDomainRepresentation.next, Nat.add_assoc]

structure PeriodDomainCapacityBounds (𝒜 : PeriodDomainRepresentation) (c nR K log_growth_bound_1 s B : ℕ) (measure_element : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  exists_finite_invariant_extension : c * log_growth_bound_1 < 2 ^ s
  nodes : measure_element ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.hom_100 c ≤ 𝒜.nb
  lattice_height_data_1 : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ measure_element

def finite_pair_substitution_estimate (hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : PeriodDomainRepresentation) nR N K log_growth_bound_1 s (B : ℕ) (measure_element Φ : ℝ), 𝒜.AffineRelationSystem → 𝒜.CubicSplittingHeightData hyp → 𝒜.k + e ≤ 𝒜.km →
    PeriodDomainCapacityBounds 𝒜 c' nR K log_growth_bound_1 s B measure_element → Φ ≤ B ^ 2 → ClosedProjectiveEmbedding 𝒜 c D nR N K log_growth_bound_1 (s + f) measure_element Φ →
    ClosedProjectiveEmbedding (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * log_growth_bound_1) s (w * measure_element) (l * Φ + c' * measure_element ^ 2)

lemma orbit_approximation_iff_eq {e l w} : orbit_approximation hyp D D' e l w ↔ ∀ c, ∃ c' f, finite_pair_substitution_estimate hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy hk sd.load sd.exists_finite_invariant_extension sd.nodes hΦ sd.index sd.size sd.lattice_height_data_1
  · intro 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy hk h1 h2 h3 hΦ h4 h5 abv_100
    exact h 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy hk ⟨h1, h2, h3, h4, h5, abv_100⟩ hΦ

namespace PeriodDomainCapacityBounds
variable {𝒜 : PeriodDomainRepresentation} {t c nR K log_growth_bound_1 s s' B : ℕ} {measure_element : ℝ}

lemma mul_succ_lt_capacity (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma mul_log_growth_lt_pow (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (hc : c ≤ t) : c * log_growth_bound_1 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.exists_finite_invariant_extension

lemma witt_substitution_bound (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma mul_vanishing_bound_le_capacity (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.hom_100 c ≤ 𝒜.nb := (Nat.mul_le_mul hn (homogeneous_vanishing_bound_mono hc)).trans h.size

lemma scale_product_le_measure (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ measure_element :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.lattice_height_data_1

lemma sum_lattice_height_sq_le (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ measure_element := by
  simpa using h.scale_product_le_measure ht

lemma mono (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (hc : c ≤ t) (hs : s ≤ s') : PeriodDomainCapacityBounds 𝒜 c nR K log_growth_bound_1 s' B measure_element where
  load := h.mul_succ_lt_capacity hc
  exists_finite_invariant_extension := (h.mul_log_growth_lt_pow hc).trans_le (ana_101 hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.mul_vanishing_bound_le_capacity (by gcongr) hc
  lattice_height_data_1 := h.scale_product_le_measure hc

end PeriodDomainCapacityBounds

structure LoadBounds (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  ultrascale_sqrt_bound : l + a ≤ m
  local_exponent_sum_sub_correction : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  wedge_derivative_formula : a * m + b ≤ t
  lattice_height_data_1 : b ≤ w * t

lemma exists_load_bounds {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, LoadBounds l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace LoadBounds
variable {l l' w : ℝ} {a b m t : ℕ} (h : LoadBounds l l' w a b m t)
include h

lemma residue_model_sum_bound (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma mul_mul_le_of_product_le (log_growth_bound_1 : ℕ) : b * (a * log_growth_bound_1) ≤ t * log_growth_bound_1 := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma period_series_relation (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma witt_substitution_bound (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.period_series_relation B)) _

lemma max_101 {𝒜 : PeriodDomainRepresentation} {nR K log_growth_bound_1 s B : ℕ} {measure_element : ℝ} (sd : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ measure_element) :
    PeriodDomainCapacityBounds (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * log_growth_bound_1) s (m * B) (w * measure_element) where
  load := (h.residue_model_sum_bound K).trans_lt sd.load
  exists_finite_invariant_extension := (h.mul_mul_le_of_product_le log_growth_bound_1).trans_lt sd.exists_finite_invariant_extension
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.witt_substitution_bound nR B 𝒜.z).trans sd.index
  size := sd.mul_vanishing_bound_le_capacity ((Nat.le_add_left _ _).trans (h.period_series_relation B)) ((Nat.le_add_left _ _).trans h.load)
  lattice_height_data_1 := by
    have lattice_height_data_1 := sd.lattice_height_data_1
    push_cast at lattice_height_data_1 ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.lattice_height_data_1 (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * measure_element := mul_le_mul_of_nonneg_left lattice_height_data_1 hw0

lemma negative_power_error_bound {B : ℕ} {measure_element Φ : ℝ} (hl : 0 ≤ l) (h_loc_24386 : 0 ≤ measure_element) (hX : measure_element ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * measure_element ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * measure_element ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.ultrascale_sqrt_bound.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma quadratic_error_composition {measure_element Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ measure_element) :
    l' * (l * Φ + a * measure_element ^ 2) + b * (w * measure_element) ^ 2 ≤ l' * l * Φ + t * measure_element ^ 2 := by
  have h_mem_432 : w * measure_element ≤ measure_element := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.wedge_derivative_formula
  calc l' * (l * Φ + a * measure_element ^ 2) + b * (w * measure_element) ^ 2 = l' * l * Φ + (a * l' * measure_element ^ 2 + b * (w * measure_element) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * measure_element ^ 2 + b * measure_element ^ 2) := by gcongr; exact h.local_exponent_sum_sub_correction
    _ = l' * l * Φ + (a * m + b) * measure_element ^ 2 := by ring
    _ ≤ l' * l * Φ + t * measure_element ^ 2 := by gcongr

end LoadBounds

lemma finite_pair_substitution_estimate.exists_root_reflection_matrix (c : ℕ) : finite_pair_substitution_estimate hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K log_growth_bound_1 s B measure_element Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma finite_pair_substitution_estimate.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : finite_pair_substitution_estimate hyp D D' e l w c a f)
    (h' : finite_pair_substitution_estimate hyp D' D'' e' l' w' a b g) (hc : LoadBounds l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : finite_pair_substitution_estimate hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K log_growth_bound_1 s B measure_element Φ ok hy hk sd hΦ H
  have hX := H.measure_element_nonneg
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K log_growth_bound_1 (s + g) B measure_element Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.max_101 sd e hw0 hw hX) (hc.negative_power_error_bound hl hX sd.nodes hΦ) first
  rw [PeriodDomainRepresentation.next_next_eq_self] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.witt_substitution_bound ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.period_series_relation B) _)) (hc.residue_model_sum_bound K) (hc.mul_mul_le_of_product_le log_growth_bound_1)
    (mul_assoc ..).ge (hc.quadratic_error_composition hw0 hw hX)

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
