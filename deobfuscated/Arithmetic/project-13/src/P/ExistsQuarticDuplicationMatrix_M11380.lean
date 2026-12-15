import P.PrimePowerConditionOfResidueConditions_M39488
import P.DistNormalizedEqAbsShift_M98400
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.DistNormalizeLeOfZero_M88122

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices.InseparableResidueComparison.residue_weight_bounds_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem exists_quartic_duplication_matrix (h_arg_4206 : modular_observable_update_pair) (h_arg_5194 : modular_observable_transfer_add_error) (h_arg_7936 : modular_distribution_condition) (hCA : sharp_mordell_bound_1)
    {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (h_loc_4741 : 2 * k + 8 ≤ S.pmin)
    (hint : weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)))
    (h_loc_10707 : ∀ (g : configuration_permutation_subgroup) E, modular_observable_condition ((P : ℕ) ^ n) (permute_configuration g Z) E p →
        dist (A.map_105 P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (h_loc_10644 : dist (A.map_105 P (F.exi_113 s)) (perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P
        (fun v => residue_point_over_closure (N v : ZMod P))
        (fun v => A.map_105 P (F.E.z v)) (residue_point_over_closure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : modular_observable_condition ((P : ℕ) ^ n) Z E (p - π')) :
    let adjoin_complex_parameters := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := isi_100 (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n S.κ (fun j => a (γ, j)) + S.residue_map k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ matrix_family_bilinear_form (A.map_105 P (F.exi_113 s)) (S.ζ P adjoin_complex_parameters a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.map_105 P (F.exi_113 s)) (S.ζ P adjoin_complex_parameters a) ≤ δ / k + √(2 * μ / k) ∧
      isi_100 (A.map_105 P (F.exi_113 s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.map_105 P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := h_arg_4206 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := h_arg_5194 ((P : ℕ) ^ n) _ (permute_configuration (F.g v) Z) _ (p - π') π' h1 (h_arg_7936 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := h_loc_10707 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.scaled_pair_sum v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.residue_map k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.map_105 P (F.E.z v)) (A.map_105 P (F.exi_113 s))
    (S.moment_bounds_of_normalization P hP) (S.valuation_det_le_of_span P hP α γ a k hαγ hint h_loc_4741) hn hαγ hk hE.1 hinj hnd hu h_loc_10644

theorem is_unit_cast_prime_power (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

theorem residue_weight_bounds_of_congruence : residue_weight_bounds_of_mordell_bound := by
  intro hV hW hR _ _ _ _ hCA h_loc_21359
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_5194, -, -, h_arg_4206, h_arg_14687, -,
      h_arg_7936, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, h_arg_13566, -, h_arg_4223, -⟩ := hW
  obtain ⟨-, -, -, -, -, h_arg_2554, -, -, -, h_arg_1755, -, -, h_arg_6472, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ h_loc_20694 _ hrep hint hk projection_intertwines_matrix h_loc_852 hT
  obtain ⟨h_loc_4741, h_loc_530⟩ := projection_intertwines_matrix
  intro δ μ m'
  have h1 := h_arg_6472 S Z (fun P E => S.ζ P E a) y e p m hrep (h_arg_1755 S a).1 h_loc_20694
  have h2 := h_loc_21359 F S s T h_loc_852 h_loc_530 hT
  obtain ⟨B, hB, hlo_168⟩ := h_arg_13566 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP h_loc_24806 E' hle_121 => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨h_loc_10707, hnd, hinj, -, h_loc_10644⟩ := hlo_168 P hP h_loc_24806
    obtain ⟨E, hE, rfl⟩ := h_arg_14687 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (is_unit_cast_prime_power P n s.2 hnd) hle_121
    have hc := exists_quartic_duplication_matrix h_arg_4206 h_arg_5194 h_arg_7936 hCA F S s a e p P hP hn hαγ hk h_loc_4741 hint h_loc_10707 hnd hinj
        h_loc_10644 E hE
    dsimp only at hc
    show dist (A.map_105 P ((k : ℝ≥0)⁻¹ • F.exi_113 s)) _ ≤ _
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨h_loc_10707, hnd, hinj, -, h_loc_10644⟩, E, hE⟩ :=
      h_arg_4223 S _ _ (h_arg_13566 S _ _ _ _ ⟨B, hB', hlo_168⟩ hF) hcard
    have hc := exists_quartic_duplication_matrix h_arg_4206 h_arg_5194 h_arg_7936 hCA F S s a e p P hP hn hαγ hk h_loc_4741 hint h_loc_10707 hnd hinj
        h_loc_10644 E hE
    dsimp only at hc
    obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := hc
    have h_mem_2178 := (h_arg_4206 _ Z E (p - π') α γ s.2 s.1 hE hαγ (is_unit_cast_prime_power P n s.2 hnd)).1
    obtain ⟨adjoin_complex_parameters, h_arg_11034⟩ : ∃ adjoin_complex_parameters, adjoin_complex_parameters = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← h_arg_11034] at h_mem_2178 c1
    have hr : isi_100 (S.ζ P E a) = g_of_lefschetz_and_symmetric_operators S a 0 := (h_arg_2554 S P E a a hP hE.1).2.1
    have hrs := (h_arg_2554 S P _ a a hP h_mem_2178).2.1
    have h_loc_21451 := (S.moment_bounds_of_normalization P hP).mean _ a h_mem_2178
    have hip := Mri_100.bilinear_form_centered (L := (A.res P).M.Sub Unit) (A.res P).mass (A.map_105 P (F.exi_113 s))
        (S.ζ P adjoin_complex_parameters a)
    rw [h_loc_21451, mul_zero, sub_zero] at hip
    have e2 : isi_100 (A.map_105 P (F.exi_113 s)).exists_maximal_ideal_of_valuation = isi_100 (F.exi_113 s).exists_maximal_ideal_of_valuation := by
      rw [← PrimeLocalAnalysis.Lift.map_residue_centered, DenseRationalPlaceSystem.integrality_test_map_residue]
    rw [hr] at c1 curve_point_vanishing_of_fiber_hypotheses
    refine ⟨c1.trans ?_, (Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (Mri_100.size_le_of_bounded_filtration (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (matrix_norm_nonneg _)
    · rw [← DenseRationalPlaceSystem.integrality_test_map_residue P (F.exi_113 s)]
      exact curve_point_vanishing_of_fiber_hypotheses

end w_arith.E.ResidueIndices.InseparableResidueComparison.residue_weight_bounds_1
