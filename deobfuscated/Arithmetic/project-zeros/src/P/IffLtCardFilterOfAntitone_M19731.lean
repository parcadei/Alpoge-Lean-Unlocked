module

public import P.ScaleStepHypotheses_M34784
public import P.FiniteFamilyType_M31606
public import P.DyadicRootCertificates_M44890
public import P.RootCertificateAffineRelations_M94009
public import P.FamilyCoordinateLeRank_M49100

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteIndexCriteria

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open Classical

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem iff_lt_card_filter_of_antitone {p : ℕ → Prop} [DecidablePred p] {r : ℕ} (hp : ∀ a b, a ≤ b → p b → p a)
    (hr : ∀ ν, r ≤ ν → ¬ p ν) (ν : ℕ) : p ν ↔ ν < ((Finset.range r).filter p).card := by
  have hex : ∃ m, ¬ p m := ⟨r, hr r le_rfl⟩
  obtain ⟨m, key, h_loc_16964⟩ : ∃ m, (∀ n, p n ↔ n < m) ∧ m ≤ r := by
    refine ⟨Nat.find hex, fun n => ⟨fun hn => ?_, fun hn => not_not.mp (Nat.find_min hex hn)⟩,
      Nat.find_min' hex (hr r le_rfl)⟩
    by_contra hlt
    push_neg at hlt
    exact Nat.find_spec hex (hp _ _ hlt hn)
  have hS : (Finset.range r).filter p = Finset.range m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, key]
    omega
  rw [hS, Finset.card_range, key]

theorem dyadic_root_certificate_of_scale {h₀ : ℕ} (hN : FiniteScaleParameters h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (coordinates_of_weight_operator β r + 1))
    (lv : Fin (2 ^ h₀)) :
    dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      RootEnumerationCertificate.exists_refined_invariant_approximation (fun k => dyadic_coordinate_index η β r h₀ (l, lv) k - i) := by
  have hl : (l : ℕ) ≤ coordinates_of_weight_operator β r := Nat.lt_succ_iff.mp l.isLt
  have h_loc_2816 := affine_relations_of_negative_eigenspace hN hl
  rw [projection_eq_unit_scale_1 hN.h_pos] at h_loc_2816
  funext j k
  have key := iff_lt_card_filter_of_antitone
    (p := fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * projections_preserve_neg_eigenspace 1 η β r (l : ℕ) ν k) (r := r)
    (fun a b hab hb => le_trans hb (mul_le_mul_of_nonneg_left (h_loc_2816.1 k hab) zero_le))
    (fun ν hν hp => by
      have h0 := h_loc_2816.2.2.1 ν k hν
      simp only [h0, mul_zero, nonpos_iff_eq_zero] at hp
      exact (by positivity : ((lv : ℕ) : ℝ≥0) + 1 ≠ 0) hp)
    ((i : ℕ) + j)
  have hd : dyadic_coordinate_index η β r h₀ (l, lv) k =
      ((Finset.range r).filter fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * projections_preserve_neg_eigenspace 1 η β r (l : ℕ) ν k).card := by
    unfold dyadic_coordinate_index
    congr 1
  have e : (((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * projections_preserve_neg_eigenspace 1 η β r (l : ℕ) ((i : ℕ) + j) k) ↔
      j < dyadic_coordinate_index η β r h₀ (l, lv) k - i := by
    rw [hd]
    exact key.trans (by omega)
  rw [← projection_eq_unit_scale_1 hN.h_pos] at e
  simp only [dyadic_root_certificates, root_certificate_of_scale_2, RootEnumerationCertificate.exists_refined_invariant_approximation]
  exact if_congr e rfl rfl

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteIndexCriteria
