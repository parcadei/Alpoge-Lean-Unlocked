module

public import P.CombineCoordinateFamilies_M58192
public import P.JointUniformizationModulusBound_M61650
public import P.ExistsUniformAffineRelationBound_M42479
public import P.ResidueAlgebraMapMul_M37888
public import P.CardCoordinateExtension_M32419
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

theorem card_domain_div_scale_le (E : BlowupSequenceOpenCover L) (hc : 1 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ≤ E.sc.τ / 8 := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have h_mem_1684 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_6179 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.log_terms_le_fractional_powers.1.2.2.2.2.1
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have h_mem_2083 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_6179
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    unfold BlowupSequenceOpenCover.Υ
    push_cast
    exact this
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.five_le_of_matrix_bound) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have h_le_4907 : 0 ≤ E.sc.τ := le_trans (inv_pos.2 h_ne_zero_1056).le h_mem_1684
  have hlo : 0 < E.sc.lo := by nlinarith
  have h_lt_473 : (0 : ℝ) < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) h_le_468
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * (E.Υ : ℝ) :=
    mul_le_mul h_mem_1684 (le_trans (pow_le_pow_left₀ (by positivity) h_mem_2083 2) h_le_468) (by positivity) h_le_4907
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = (E.g.β⁻¹ * E.g.β) * E.g.β * E.sc.T ^ 2 := by ring
  rw [inv_mul_cancel₀ h_ne_zero_1056.ne', one_mul] at h2
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) h_le_1699
  rw [div_le_div_iff₀ h_lt_473 (by norm_num)]
  nlinarith

theorem neg_residual_comp_uniformization (E : BlowupSequenceOpenCover L) {q q' : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q') :
    combine_coordinate_families X Y = E.w.galois_translate 1 X ((fun y => -exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) y) ∘ Y) := by
  funext o j
  show X o j - (((Y o j).val : ℕ) : ZMod q) =
    X o j + (((E.w.is_transcendence_basis_sum_elim 1).repr (-exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (Y o)) j : ℤ) : ZMod q)
  rw [map_neg, Finsupp.neg_apply, E.w.coordinate_apply 1]
  push_cast
  ring

theorem neg_residual_bound (E : BlowupSequenceOpenCover L) {q : ℕ} [NeZero q] (y : mem_of_coordinate_extension E.w.D q) :
    basis_coordinate_size (E.w.is_transcendence_basis_sum_elim 1) (-exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) y) ≤ q := by
  unfold basis_coordinate_size
  refine Finset.sup_le fun j _ => ?_
  rw [map_neg, Finsupp.neg_apply, E.w.coordinate_apply 1, Int.natAbs_neg, Int.natAbs_natCast]
  exact (ZMod.val_lt _).le

theorem siegel_uniformization_coordinate_extension {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q i)} {Y : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q' i)}
    (h : siegel_uniformization_1 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) (i : ι) : siegel_uniformization_1 (exi_114 (X i) (Y i)) := by
  obtain ⟨hX, hY, hXY⟩ := uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
  exact uniform_pair_iff.2 ⟨(joint_iff_marginals_and_independence.1 hX).1 i, (joint_iff_marginals_and_independence.1 hY).1 i,
    hXY.mono (fun ω ω' e => congrFun e i) (fun ω ω' e => congrFun e i)⟩

theorem siegel_uniformization_coordinate_restriction {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q i)} {Y : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q' i)}
    (h : siegel_uniformization_1 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) :
    siegel_uniformization_1 (exi_114 (fun ω i => combine_coordinate_families (X i) (Y i) ω) (fun ω i => Y i ω)) := by
  have h' := siegel_uniformization_1.siegel_uniformization_add_right_function (show siegel_uniformization_1 (exi_114 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
    (fun y i j => -(((y i j).val : ℕ) : ZMod (q i)))
  have e : (fun ω i => combine_coordinate_families (X i) (Y i) ω) =
      fun ω => (fun i => X i ω) + (fun y i j => -(((y i j).val : ℕ) : ZMod (q i))) (fun i => Y i ω) := by
    funext ω i j
    simp only [combine_coordinate_families, Pi.add_apply, sub_eq_add_neg]
  rw [e]
  exact h'

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
