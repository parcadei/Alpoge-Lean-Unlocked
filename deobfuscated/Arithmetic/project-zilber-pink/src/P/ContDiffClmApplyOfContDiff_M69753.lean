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

lemma pow_le_span_bounded_monomials : 2 * 2 ^ q ≤ C := by
  rw [h.eq]; exact Nat.le_add_right _ _
lemma negative_power_error_bound : c * (c + 8) ≤ C := by
  rw [h.eq]; exact Nat.le_add_left _ _
lemma parameter_le_constant : q ≤ C := by
  have := h.pow_le_span_bounded_monomials; have : q < 2 ^ q := Nat.lt_two_pow_self; omega
lemma lev_100 : c + 8 ≤ C := by
  have := h.parameter_le_constant; have := h.reset; omega
lemma constant_pow_pos (I : ℕ) : 0 < C ^ I :=
  Nat.pow_pos (by have := h.lev_100; omega)

lemma residue_model_sum_bound (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.lev_100; nlinarith

lemma period_series_relation (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right B h.negative_power_error_bound

lemma valuation_lift_bound {z : ℕ} [Fact (2 ≤ z)] (Γ : BlockMatrixModel (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (padic_matrix_norm_le_one (z := z) h.parameter_le_constant) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) h.pow_le_span_bounded_monomials
  rw [mul_assoc] at h3; omega

lemma vanishing_bound_le_of_approx {z : ℕ} [Fact (2 ≤ z)] (Γ : BlockMatrixModel (Fin z) z) : Γ.hom_100 c ≤ C * (Γ.S + z ^ C) :=
  (FiniteCombinatorics_1.vanishing_bound_le_of_approx (Γ := Γ) (by have := h.reset; omega : c ≤ q)).trans
    ((Nat.le_add_right _ _).trans (h.valuation_lift_bound Γ))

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
lemma place_increment_dimension_bound (z : ℕ) :
    nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z := by
  have := Nat.mul_le_mul_right z (hc.period_series_relation B)
  have e : C * (I + 1) * B * z = C * I * B * z + C * B * z := by ring
  omega

omit sd in
lemma log_growth_mul_le : C ^ I * (c * log_growth_bound_1) ≤ C ^ (I + 1) * log_growth_bound_1 := by
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := hc.lev_100; omega))

lemma scaled_bound_le_threshold : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z :=
  calc _ ≤ C ^ I * (C * (K + 2)) := Nat.mul_le_mul_left _ (hc.residue_model_sum_bound K)
    _ = C ^ (I + 1) * (K + 2) := by ring
    _ ≤ _ := sd.load

lemma move (s' : ℕ) : PeriodDomainCapacityBounds 𝒜 c nR K log_growth_bound_1 (s + s') ((c + 8) * B) x where
  load := lt_of_lt_of_le (by omega)
    ((Nat.le_mul_of_pos_left _ (hc.constant_pow_pos I)).trans (scaled_bound_le_threshold hc sd))
  exists_finite_invariant_extension := ((Nat.le_mul_of_pos_left _ (hc.constant_pow_pos I)).trans (log_growth_mul_le hc)).trans_lt
    (sd.exists_finite_invariant_extension.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((place_increment_dimension_bound hc _).trans sd.index)
  size := calc _ ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul (hc.period_series_relation B) (hc.vanishing_bound_le_of_approx _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
        have := hc.lev_100; gcongr <;> omega
      _ ≤ _ := sd.size
  lattice_height_data_1 := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ ((Nat.le_add_right c 8).trans
    (hc.lev_100.trans (Nat.le_mul_of_pos_right _ (by positivity))))) sd.lattice_height_data_1

lemma con_101 : PeriodDomainBounds ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * log_growth_bound_1) s B (x / 2) where
  index_budget := by have := sd.index_budget; rw [mul_add_one] at this; show 𝒜.k + e + e * I ≤ 𝒜.km; omega
  load := (scaled_bound_le_threshold hc sd).trans le_rfl
  exists_finite_invariant_extension := (log_growth_mul_le hc).trans_lt sd.exists_finite_invariant_extension
  nodes := by have := (Nat.cast_nonneg _).trans sd.lattice_height_data_1; linarith [sd.nodes]
  index := (place_increment_dimension_bound hc _).trans sd.index
  size := calc _ ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul_left _ (hc.valuation_lift_bound _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ _ := sd.size
  lattice_height_data_1 := by
    have := sd.lattice_height_data_1; show ((C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ x / 2
    rw [pow_succ] at this; push_cast at this ⊢; linarith

end PeriodDomainBounds

private lemma quadratic_contraction_bound {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((c + 8) * x)), sq_nonneg ((c : ℝ) * x),
    sq_nonneg x, c.cast_nonneg (α := ℝ)]

lemma finite_pair_substitution_estimate.modular_transition {c q C e f I : ℕ} {l w : ℝ} (h : finite_pair_substitution_estimate hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : CountingBoundParameters c q C) {𝒜 : PeriodDomainRepresentation} {nR N K log_growth_bound_1 s s' B : ℕ} {x : ℝ}
    (ok : 𝒜.AffineRelationSystem) (hy : 𝒜.CubicSplittingHeightData hyp) (sd : PeriodDomainBounds 𝒜 C e (I + 1) nR K log_growth_bound_1 s B x)
    (H : ClosedProjectiveEmbedding 𝒜 0 D nR N K log_growth_bound_1 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    ClosedProjectiveEmbedding ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B))
      (c * (K + 1)) (c * log_growth_bound_1) (s + s') (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.measure_element_nonneg
  have mv := PeriodDomainBounds.move hc sd s'
  refine ((h 𝒜 nR N K log_growth_bound_1 (s + s') ((c + 8) * B) x _ ok hy ?_ mv ?_ H).up mv.load hc.reset).mono
    le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (quadratic_contraction_bound hl)
  · exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right e I.succ_pos) _).trans sd.index_budget
  · have h1 : (c + 8 : ℝ) * x ≤ (c + 8) * B := mul_le_mul_of_nonneg_left sd.nodes (by positivity)
    have h0 : 0 ≤ (c + 8 : ℝ) * x := mul_nonneg (by positivity) hx
    push_cast; nlinarith

lemma finite_pair_substitution_estimate.valuation_bound_near_unity {c q C e f : ℕ} {l w : ℝ} (h : finite_pair_substitution_estimate hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : CountingBoundParameters c q C) (I : ℕ) :
    ∀ (𝒜 : PeriodDomainRepresentation) (nR N K log_growth_bound_1 s B k' : ℕ) (x : ℝ), 𝒜.AffineRelationSystem → 𝒜.CubicSplittingHeightData hyp →
    k' = 𝒜.k + e * I → PeriodDomainBounds 𝒜 C e I nR K log_growth_bound_1 s B x →
    ClosedProjectiveEmbedding 𝒜 0 D nR N K log_growth_bound_1 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : BlockMatrixModel (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      ClosedProjectiveEmbedding { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * log_growth_bound_1) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    intro 𝒜 nR N K log_growth_bound_1 s B k' x ok hy hk sd H
    subst hk
    refine ⟨𝒜.Γ, by rw [pow_zero, one_mul]; exact Nat.le_add_right _ _, ?_⟩
    have := sd.load
    simp only [mul_zero, add_zero, zero_mul, pow_zero, one_mul, div_one] at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K log_growth_bound_1 s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by rw [hk, mul_add_one]; show _ = 𝒜.k + e + e * I; omega) (sd.con_101 hc)
      (finite_pair_substitution_estimate.modular_transition h hl hw hc ok hy sd H)
    have hN := PeriodDomainBounds.place_increment_dimension_bound (nR := N) (B := B) (I := I) hc 1
    simp only [mul_one] at hN
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.valuation_lift_bound _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (PeriodDomainBounds.place_increment_dimension_bound hc _) hN le_rfl (PeriodDomainBounds.log_growth_mul_le hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

lemma finite_pair_substitution_estimate.weighted_monomial_mem {c e f : ℕ} {l w : ℝ} (h : finite_pair_substitution_estimate hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, WeightFiltrationSplitting hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, CountingBoundParameters c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K log_growth_bound_1 s B ok hy hk hK hY hR hS hH H => ?_⟩
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Γ, hΓ, H'⟩ := finite_pair_substitution_estimate.valuation_bound_near_unity h hl hw hc I 𝒜 nR N K log_growth_bound_1 s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by exact_mod_cast hH⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr; exact le_mul_of_one_le_left hB (by linarith [c.cast_nonneg (α := ℝ)])))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.lev_100

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
