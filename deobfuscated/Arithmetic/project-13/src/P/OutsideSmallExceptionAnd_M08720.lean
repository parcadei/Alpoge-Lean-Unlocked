import P.PrimeResidueOfResidueMeasure_M44110
import P.MatrixFamilyPairingComm_M10674
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.prime_place_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

section hol_101
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n)

theorem outside_small_exception_and {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.hol_101 m q) (h' : S.hol_101 m' q') :
    S.hol_101 (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
    exact_mod_cast Finset.card_union_le B B'
  linarith

theorem exists_prime_of_small_exception {m : ℝ} {q : Nat.Primes → Prop} (h : S.hol_101 m q) (hlt : m < S.W.card) :
    ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra eva_108
  push_neg at eva_108
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact eva_108 P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end hol_101

theorem residue_compatibility_of_weight_sum_estimate : residue_compatibility_of_weight_sum := by
  intro _ _ h_loc_17789 A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := h_loc_17789 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : siegel_uniformization_1 (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.map_105 P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.moment_bounds_of_normalization P hP).add E a b hU]
  exact t

theorem prime_selection_condition : realization_condition_2 := by
  intro _ _ analytic_continuity_21 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := exists_prime_of_small_exception S (outside_small_exception_and S h hF) hlt
  have hd : dist (A.map_105 P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : siegel_uniformization_1 (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := analytic_continuity_21 S P E a a hP hU
  have hm : (S.ζ P E a).mul_volume_ball_le_lintegral_of_circle_average = 0 := (S.moment_bounds_of_normalization P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |isi_100 x - isi_100 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← DenseRationalPlaceSystem.integrality_test_map_residue P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.map_105 P y.exists_maximal_ideal_of_valuation = (A.map_105 P y).exists_maximal_ideal_of_valuation := by
      rw [show y.exists_maximal_ideal_of_valuation = y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average) from rfl, DenseRationalPlaceSystem.residue_map_commutes_with_scaling, ← DenseRationalPlaceSystem.residue_map_preserves_invariants P y]
      rfl
    have hz : (S.ζ P E a).exists_maximal_ideal_of_valuation = S.ζ P E a := by
      rw [show (S.ζ P E a).exists_maximal_ideal_of_valuation = (S.ζ P E a).represents_ultralimit_scalar_action (-(S.ζ P E a).mul_volume_ball_le_lintegral_of_circle_average) from rfl, hm, neg_zero]
      simp
    rw [← DenseRationalPlaceSystem.integrality_test_map_residue P y.exists_maximal_ideal_of_valuation, hc, ← hn, ← hz]
    exact (key _ _).trans ((Mri_100.dist_normalize_le_of_zero (L := (A.res P).M.Sub Unit)
        (A.res P).mass _ _).trans hd)
  · have t := Mri_100.abs_sub_le_dist_of_normalized (L := (A.res P).M.Sub Unit) (A.res P).mass (A.map_105 P y)
        (S.ζ P E a)
    rw [DenseRationalPlaceSystem.residue_map_preserves_invariants, hm, sub_zero] at t
    exact t.trans hd

theorem prime_modulus_condition_of_height_transfer : prime_modulus_of_height_transfer_and_reduction := by
  intro _ _ h_loc_8922 analytic_continuity_21 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    exists_prime_of_small_exception S (outside_small_exception_and S (outside_small_exception_and S (outside_small_exception_and S h h') hF) (h_loc_8922 S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.map_105 P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.map_105 P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : siegel_uniformization_1 (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, length_condition⟩ := analytic_continuity_21 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := analytic_continuity_21 S P E b a hP hU
  have exists_eval_growth_lipschitz : dist (A.map_105 P y) (A.map_105 P y') ≤ dist y y' := by
    simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le (A := A) P).dist_le_mul y y'
  have h_loc_16241 := DenseRationalPlaceSystem.pairing_le_residue_pairing (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.map_105 P y) (A.map_105 P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← length_condition]
    have ist_101 := pairing_sub_profile_bound (A.map_105 P y) (A.map_105 P y') (S.ζ P E b)
    have ite_101 := pairing_sub_profile_bound (S.ζ P E b) (A.map_105 P y) (S.ζ P E a)
    rw [matrix_family_pairing_comm (S.ζ P E b) (A.map_105 P y), matrix_family_pairing_comm (S.ζ P E b) (S.ζ P E a), hnb] at ite_101
    rw [DenseRationalPlaceSystem.integrality_test_map_residue] at ist_101
    have hg : 0 ≤ g_of_lefschetz_and_symmetric_operators S b 0 := Real.sqrt_nonneg _
    have m1 : isi_100 y * dist (A.map_105 P y') (S.ζ P E b) ≤ e' * isi_100 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (matrix_norm_nonneg _)
    have dot_product_singleton_words : g_of_lefschetz_and_symmetric_operators S b 0 * dist (A.map_105 P y) (S.ζ P E a) ≤ e * g_of_lefschetz_and_symmetric_operators S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have derivation_coordinate_eq_sum := abs_le.1 ist_101
    have deriv_eq_sub_base_value := abs_le.1 ite_101
    rw [abs_le]
    constructor <;> linarith [derivation_coordinate_eq_sum.1, derivation_coordinate_eq_sum.2, deriv_eq_sub_base_value.1, deriv_eq_sub_base_value.2]

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.prime_place_bound
