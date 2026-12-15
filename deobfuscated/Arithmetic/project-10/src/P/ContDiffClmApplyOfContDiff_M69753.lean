module

public import P.MaxEntryValuationLtInverseBound_M66888

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop}

structure CountingBoundParameters (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace CountingBoundParameters
variable {c q C : ℕ} (h : CountingBoundParameters c q C)
include h

lemma pow_le_span_bounded_monomials : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma negative_power_error_bound : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma parameter_le_constant : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.pow_le_span_bounded_monomials
  omega
lemma lev_100 : c + 8 ≤ C := by
  have := h.reset
  have := h.parameter_le_constant
  omega
lemma constant_pow_pos (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.lev_100)

lemma residue_model_sum_bound (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.lev_100]

lemma period_series_relation (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.negative_power_error_bound

lemma valuation_lift_bound {z : ℕ} [Fact (2 ≤ z)] (Γ : BlockMatrixModel (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := padic_matrix_norm_le_one h.parameter_le_constant
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [BlockMatrixModel.up, BlockMatrixModel.hom_100]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.pow_le_span_bounded_monomials

lemma vanishing_bound_le_of_approx {z : ℕ} [Fact (2 ≤ z)] (Γ : BlockMatrixModel (Fin z) z) : Γ.hom_100 c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (homogeneous_vanishing_bound_mono hq).trans ((Nat.le_add_right _ _).trans (h.valuation_lift_bound Γ))

end CountingBoundParameters

structure PeriodDomainBounds (𝒜 : PeriodDomainRepresentation) (C e I nR K log_growth_bound_1 s B : ℕ) (x : ℝ) : Prop where
  index_budget : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  exists_finite_invariant_extension : C ^ I * log_growth_bound_1 < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  lattice_height_data_1 : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace PeriodDomainBounds
variable {𝒜 : PeriodDomainRepresentation} {c q C e I nR K log_growth_bound_1 s B : ℕ} {x : ℝ} (hc : CountingBoundParameters c q C)
  (sd : PeriodDomainBounds 𝒜 C e (I + 1) nR K log_growth_bound_1 s B x)
include hc sd

omit sd in
lemma place_increment_dimension_bound (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.period_series_relation B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma log_growth_mul_le : C ^ I * (c * log_growth_bound_1) ≤ C ^ (I + 1) * log_growth_bound_1 := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.lev_100

lemma scaled_bound_le_threshold : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.residue_model_sum_bound K)

lemma move (s' : ℕ) : PeriodDomainCapacityBounds 𝒜 c nR K log_growth_bound_1 (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.constant_pow_pos I)
    have := sd.scaled_bound_le_threshold hc
    omega
  exists_finite_invariant_extension := ((Nat.le_mul_of_pos_left _ (hc.constant_pow_pos I)).trans (log_growth_mul_le hc)).trans_lt
    (sd.exists_finite_invariant_extension.trans_le (ana_101 (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((place_increment_dimension_bound hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.hom_100 c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.period_series_relation B) (hc.vanishing_bound_le_of_approx _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.lev_100, by omega]
      _ ≤ 𝒜.nb := sd.size
  lattice_height_data_1 := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.lattice_height_data_1
    exact ((Nat.le_add_right _ _).trans hc.lev_100).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma con_101 : PeriodDomainBounds ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * log_growth_bound_1) s B (x / 2) where
  index_budget := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.index_budget
  load := scaled_bound_le_threshold (𝒜 := 𝒜) hc sd
  exists_finite_invariant_extension := (log_growth_mul_le hc).trans_lt sd.exists_finite_invariant_extension
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.lattice_height_data_1
    linarith [sd.nodes]
  index := (place_increment_dimension_bound hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.valuation_lift_bound _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  lattice_height_data_1 := by
    have lattice_height_data_1 := sd.lattice_height_data_1
    push_cast at lattice_height_data_1 ⊢
    rw [pow_succ] at lattice_height_data_1
    linarith

end PeriodDomainBounds

private lemma quadratic_contraction_bound {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma finite_pair_substitution_estimate.modular_transition {c q C e f I : ℕ} {l w : ℝ} (h : finite_pair_substitution_estimate hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : CountingBoundParameters c q C) {𝒜 : PeriodDomainRepresentation} {nR N K log_growth_bound_1 s s' B : ℕ} {x : ℝ} (ok : 𝒜.AffineRelationSystem) (hy : 𝒜.CubicSplittingHeightData hyp)
    (sd : PeriodDomainBounds 𝒜 C e (I + 1) nR K log_growth_bound_1 s B x) (H : ClosedProjectiveEmbedding 𝒜 0 D nR N K log_growth_bound_1 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    ClosedProjectiveEmbedding ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * log_growth_bound_1) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.measure_element_nonneg
  have index_budget : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.index_budget
  have ultrascale_sqrt_bound : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have exists_full_root_presentation := h 𝒜 nR N K log_growth_bound_1 (s + s') ((c + 8) * B) x _ ok hy index_budget (sd.move hc s') ultrascale_sqrt_bound H
  exact (exists_full_root_presentation.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (quadratic_contraction_bound hl)

lemma finite_pair_substitution_estimate.valuation_bound_near_unity {c q C e f : ℕ} {l w : ℝ} (h : finite_pair_substitution_estimate hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : CountingBoundParameters c q C) (I : ℕ) : ∀ (𝒜 : PeriodDomainRepresentation) (nR N K log_growth_bound_1 s B k' : ℕ) (x : ℝ), 𝒜.AffineRelationSystem → 𝒜.CubicSplittingHeightData hyp →
    k' = 𝒜.k + e * I → PeriodDomainBounds 𝒜 C e I nR K log_growth_bound_1 s B x → ClosedProjectiveEmbedding 𝒜 0 D nR N K log_growth_bound_1 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : BlockMatrixModel (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      ClosedProjectiveEmbedding { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * log_growth_bound_1) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K log_growth_bound_1 s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K log_growth_bound_1 s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.con_101 hc)
      (h.modular_transition hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (PeriodDomainBounds.place_increment_dimension_bound hc _) ?_ le_rfl (PeriodDomainBounds.log_growth_mul_le hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.valuation_lift_bound _)
    · simpa only [mul_one] using PeriodDomainBounds.place_increment_dimension_bound (nR := N) (I := I) (B := B) hc 1

lemma finite_pair_substitution_estimate.weighted_monomial_mem {c e f : ℕ} {l w : ℝ} (h : finite_pair_substitution_estimate hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, WeightFiltrationSplitting hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, CountingBoundParameters c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K log_growth_bound_1 s B ok hy index_budget load exists_finite_invariant_extension index size lattice_height_data_1 H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.valuation_bound_near_unity hl hw hc I 𝒜 nR N K log_growth_bound_1 s B _ B ok hy rfl
    ⟨index_budget, load, exists_finite_invariant_extension, le_rfl, index, size, Nat.cast_le.2 lattice_height_data_1⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.lev_100

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
