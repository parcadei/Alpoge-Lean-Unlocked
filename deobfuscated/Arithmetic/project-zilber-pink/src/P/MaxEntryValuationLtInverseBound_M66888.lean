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

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D'']
  {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop}

lemma ClosedProjectiveEmbedding.mono {𝒜 c nR N K log_growth_bound_1 s measure_element Φ c' h_arg_14474 N' K' h_loc_16005 h_loc_8299 Φ'}
    (h : ClosedProjectiveEmbedding 𝒜 c D nR N K log_growth_bound_1 s measure_element Φ) (hc : c ≤ c') (hR : nR ≤ h_arg_14474) (hN : N ≤ N') (hK : K ≤ K')
    (hY : log_growth_bound_1 ≤ h_loc_16005) (hX : measure_element ≤ h_loc_8299) (hΦ : Φ ≤ Φ') :
    ClosedProjectiveEmbedding 𝒜 c' D h_arg_14474 N' K' h_loc_16005 s h_loc_8299 Φ' := by
  obtain ⟨X, _, hn, π, Ψ, h1, ⟨Y, _, eq, hY', hs⟩, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1.trans hX, ⟨Y, _, eq, hY'.trans hY, hs⟩, h3.mono hc hR hN hK le_rfl,
    h4.trans hΦ⟩

lemma ClosedProjectiveEmbedding.measure_element_nonneg {𝒜 c nR N K log_growth_bound_1 s measure_element Φ} (h : ClosedProjectiveEmbedding 𝒜 c D nR N K log_growth_bound_1 s measure_element Φ) : 0 ≤ measure_element := by
  obtain ⟨X, _, _, π, Ψ, h1, -⟩ := h
  exact (Nat.cast_nonneg _).trans h1

lemma ClosedProjectiveEmbedding.up {𝒜 c q nR N K log_growth_bound_1 s measure_element Φ} (h : ClosedProjectiveEmbedding 𝒜 c D nR N K log_growth_bound_1 s measure_element Φ) (hK : K < 𝒜.z)
    (hq : 2 * c + 412 ≤ q) :
    ClosedProjectiveEmbedding (𝒜.up q) 0 D nR N K log_growth_bound_1 s measure_element Φ := by
  obtain ⟨X, _, hn, π, Ψ, h1, h2, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1, h2, h3.up hK hq, h4⟩

lemma PeriodDomainRepresentation.next_next_eq_self (𝒜 : PeriodDomainRepresentation) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp [add_assoc]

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
    ClosedProjectiveEmbedding (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * log_growth_bound_1) s (w * measure_element)
      (l * Φ + c' * measure_element ^ 2)

lemma orbit_approximation_iff_eq {e l w} : orbit_approximation hyp D D' e l w ↔ ∀ c, ∃ c' f, finite_pair_substitution_estimate hyp D D' e l w c c' f := by
  constructor <;> intro h c <;> obtain ⟨c', f, h⟩ := h c <;>
    refine ⟨c', f, fun 𝒜 nR N K log_growth_bound_1 s B measure_element Φ h1 h2 h3 => ?_⟩
  · exact fun sd hΦ => h 𝒜 nR N K log_growth_bound_1 s B measure_element Φ h1 h2 h3 sd.1 sd.2 sd.3 hΦ sd.4 sd.5 sd.6
  · exact fun bracket_quadratic_form_le definable_formula_exists_arrays eva_104 hΦ definable_exists_finite_coefficient_data normal_level_polynomial_bound definable_determinant_product_equations => h 𝒜 nR N K log_growth_bound_1 s B measure_element Φ h1 h2 h3 ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ hΦ

namespace PeriodDomainCapacityBounds
variable {𝒜 : PeriodDomainRepresentation} {t c nR K log_growth_bound_1 s s' B : ℕ} {measure_element : ℝ}

lemma mul_succ_lt_capacity (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma mul_log_growth_lt_pow (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (hc : c ≤ t) : c * log_growth_bound_1 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.exists_finite_invariant_extension

lemma witt_substitution_bound (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) : nR ≤ 𝒜.nb :=
  (Nat.le_add_right _ _).trans h.index

lemma mul_vanishing_bound_le_capacity (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.hom_100 c ≤ 𝒜.nb :=
  (Nat.mul_le_mul hn (homogeneous_vanishing_bound_mono hc)).trans h.size

lemma scale_product_le_measure (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ measure_element :=
  le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hc) h.lattice_height_data_1

lemma sum_lattice_height_sq_le (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ measure_element :=
  le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (𝒜.z * 𝒜.σ₁) ht) h.lattice_height_data_1

lemma mono (h : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (hc : c ≤ t) (hs : s ≤ s') :
    PeriodDomainCapacityBounds 𝒜 c nR K log_growth_bound_1 s' B measure_element :=
  ⟨h.mul_succ_lt_capacity hc, (h.mul_log_growth_lt_pow hc).trans_le (Nat.pow_le_pow_right two_pos hs), h.nodes,
    le_trans (by gcongr) h.index,
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (homogeneous_vanishing_bound_mono hc)).trans h.size,
    h.scale_product_le_measure hc⟩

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
  obtain ⟨t, ht⟩ : ∃ t, t = a * b + b + (a + b * m) + (a * m + b) + u := ⟨_, rfl⟩
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hut : (u : ℝ) ≤ t := by exact_mod_cast (by omega : u ≤ t)
  rw [div_le_iff₀ hw] at hu
  exact ⟨m, t, by exact_mod_cast (by linarith : (1 : ℝ) ≤ m), by linarith, by linarith, by omega,
    by omega, by omega, by nlinarith⟩

namespace LoadBounds
variable {l l' w : ℝ} {a b m t : ℕ} (h : LoadBounds l l' w a b m t)
include h

lemma residue_model_sum_bound (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) h.load, Nat.zero_le (b * K)]

lemma mul_mul_le_of_product_le (log_growth_bound_1 : ℕ) : b * (a * log_growth_bound_1) ≤ t * log_growth_bound_1 := by
  calc b * (a * log_growth_bound_1) = (a * b) * log_growth_bound_1 := by ring
    _ ≤ t * log_growth_bound_1 := Nat.mul_le_mul_right _ (by   have := h.load; omega)

lemma period_series_relation (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  calc a * B + b * (m * B) = (a + b * m) * B := by ring
    _ ≤ t * B := Nat.mul_le_mul_right _ h.count

lemma witt_substitution_bound (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  calc nR + a * B * z + b * (m * B) * z = nR + (a * B + b * (m * B)) * z := by ring
    _ ≤ nR + t * B * z := Nat.add_le_add_left (Nat.mul_le_mul_right z (h.period_series_relation B)) nR

lemma max_101 {𝒜 : PeriodDomainRepresentation} {nR K log_growth_bound_1 s B : ℕ} {measure_element : ℝ} (sd : PeriodDomainCapacityBounds 𝒜 t nR K log_growth_bound_1 s B measure_element) (e : ℕ)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ measure_element) :
    PeriodDomainCapacityBounds (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * log_growth_bound_1) s (m * B) (w * measure_element) := by
  refine ⟨(h.residue_model_sum_bound K).trans_lt sd.load, (h.mul_mul_le_of_product_le log_growth_bound_1).trans_lt sd.exists_finite_invariant_extension,
    (mul_le_of_le_one_left hX hw).trans
      (sd.nodes.trans (by exact_mod_cast Nat.le_mul_of_pos_left B h.one_le)),
    (h.witt_substitution_bound nR B 𝒜.z).trans sd.index,
    sd.mul_vanishing_bound_le_capacity (by have := h.period_series_relation B; omega) (by have := h.load; omega), ?_⟩
  show ((b * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ w * measure_element
  have h1 := mul_le_mul_of_nonneg_left sd.lattice_height_data_1 hw0
  have h2 := mul_le_mul_of_nonneg_right h.lattice_height_data_1 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
  push_cast at h1 ⊢
  linarith

lemma negative_power_error_bound {B : ℕ} {measure_element Φ : ℝ} (hl : 0 ≤ l) (h_loc_24386 : 0 ≤ measure_element) (hX : measure_element ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * measure_element ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  push_cast
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  linarith [mul_le_mul_of_nonneg_left hΦ hl,
    mul_le_mul_of_nonneg_right h.ultrascale_sqrt_bound (sq_nonneg (B : ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_loc_24386 hX 2) a.cast_nonneg,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hm two_ne_zero) (sq_nonneg (B : ℝ))]

lemma quadratic_error_composition {measure_element Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ measure_element) :
    l' * (l * Φ + a * measure_element ^ 2) + b * (w * measure_element) ^ 2 ≤ l' * l * Φ + t * measure_element ^ 2 := by
  have spe_100 : ((a * m + b : ℕ) : ℝ) ≤ t := by exact_mod_cast h.wedge_derivative_formula
  push_cast at spe_100
  linarith [mul_le_mul_of_nonneg_right h.local_exponent_sum_sub_correction (by positivity : (0 : ℝ) ≤ a * measure_element ^ 2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0 hX) (mul_le_of_le_one_left hX hw) 2)
      b.cast_nonneg, mul_le_mul_of_nonneg_right spe_100 (sq_nonneg measure_element)]

end LoadBounds

lemma finite_pair_substitution_estimate.exists_root_reflection_matrix (c : ℕ) : finite_pair_substitution_estimate hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K log_growth_bound_1 s B measure_element Φ _ _ _ _ _ hP
  exact hP.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (one_mul measure_element).ge
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))

lemma finite_pair_substitution_estimate.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : finite_pair_substitution_estimate hyp D D' e l w c a f)
    (h' : finite_pair_substitution_estimate hyp D' D'' e' l' w' a b g) (hc : LoadBounds l l' w a b m t) (hl : 0 ≤ l)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) : finite_pair_substitution_estimate hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K log_growth_bound_1 s B measure_element Φ hO hH hk sd hΦ hP
  have h_loc_24386 := hP.measure_element_nonneg
  have h1 := h 𝒜 nR N K log_growth_bound_1 (s + g) B measure_element Φ hO hH (by omega) (sd.mono (by have := hc.count; omega)
    (Nat.le_add_right s g)) hΦ (by rwa [add_assoc])
  have h2 := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ hO hH (by show 𝒜.k + e + e' ≤ 𝒜.km; omega)
    (hc.max_101 sd e hw0 hw h_loc_24386) (hc.negative_power_error_bound hl h_loc_24386 sd.nodes hΦ) h1
  rw [← PeriodDomainRepresentation.next_next_eq_self]
  exact h2.mono (by have := hc.load; omega) (hc.witt_substitution_bound nR B 𝒜.z)
    (by have := hc.period_series_relation B; omega) (hc.residue_model_sum_bound K) (hc.mul_mul_le_of_product_le log_growth_bound_1) (mul_assoc _ _ _).symm.le
    (hc.quadratic_error_composition hw0 hw h_loc_24386)

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
