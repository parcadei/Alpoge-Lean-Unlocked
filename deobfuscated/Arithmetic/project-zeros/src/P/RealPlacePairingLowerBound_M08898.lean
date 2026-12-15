module

public import P.ExistsPowBoundEntries_M37435

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidues_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.PrimeResidues_8

open Classical in
theorem real_place_pairing_lower_bound_1 (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (derivation_expansion_with_integral_remainder : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ matrix_family_bilinear_form (real_place_factor (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) derivation_expansion_with_integral_remainder)
    (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F) {δ δ' : ℝ} (prime_bound_le : 0 ≤ δ)
    (hz : ∀ v, dist (z (projective_residue_tuple P ν v)) ((w.core P).exi_102 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).exi_102 derivation_expansion_with_integral_remainder) ≤ δ') :
    b - (k * δ * isi_100 y + δ' * ∑ v ∈ (Finset.univ.image fun v =>
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), isi_100 (zc v)) ≤
      matrix_family_bilinear_form (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P ν)) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_loc_13171
  set MonotoneOrbitBounds : Finset (OnePoint (prime_field_alg_closure P)) := Finset.univ.image (projective_residue_tuple P ν) with h_loc_15795
  set r := Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have h_lt_1259 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = projective_residue_tuple P ν v := fun v => by
    rw [hr, exists_prime_frame_representative]; rfl
  have hC : C.map r = MonotoneOrbitBounds := by
    rw [h_loc_13171, h_loc_15795, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun t => (w.core P).exi_102 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
    rw [hr, exists_prime_frame_representative]
  have e1 : matrix_family_bilinear_form (real_place_factor (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) derivation_expansion_with_integral_remainder =
      matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ((w.core P).exi_102 derivation_expansion_with_integral_remainder) := by
    rw [ExtendedRiemannHypothesis_1.BlockNormalForm.matrix_measure_condition.real_place_pairing w P C zc _ derivation_expansion_with_integral_remainder, hC, hs]
  have parameter_le : 0 ≤ δ' := dist_nonneg.trans hy
  have ind_103 : ∀ t ∈ MonotoneOrbitBounds, dist (z t) (z' t) ≤ δ := by
    intro t ht
    rw [h_loc_15795, Finset.mem_image] at ht
    obtain ⟨v, -, rfl⟩ := ht
    have : z' (projective_residue_tuple P ν v) = (w.core P).exi_102 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
      rw [← h_lt_1259 v]
      exact congrArg (fun x => (w.core P).exi_102 (zc x)) (hinv _)
    rw [this]; exact hz v
  have hcard : (MonotoneOrbitBounds.card : ℝ) ≤ k := by
    have h2 : MonotoneOrbitBounds.card ≤ k := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := projective_residue_tuple P ν)
    exact_mod_cast h2
  have hlip : dist (finite_point_modification (P : ℕ) MonotoneOrbitBounds z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
      (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤ k * δ := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    calc ∑ t ∈ MonotoneOrbitBounds, dist (z t) (z' t) ≤ ∑ _t ∈ MonotoneOrbitBounds, δ := Finset.sum_le_sum ind_103
      _ = MonotoneOrbitBounds.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * δ := mul_le_mul_of_nonneg_right hcard prime_bound_le
  have hn' : isi_100 (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤ ∑ v ∈ C, isi_100 (zc v) := by
    refine (finite_modification_le_sum _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show isi_100 ((w.core P).exi_102 (zc (Function.invFun r (r v)))) = isi_100 (zc v)
    rw [hinv]
    exact (Core.preserves_pairing_and_invariant (w.core P) (zc v) (zc v)).2
  have m1 := pairing_sub_profile_bound y (finite_point_modification (P : ℕ) MonotoneOrbitBounds z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
    (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
  have dot_product_singleton_words := pairing_sub_profile_bound (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y ((w.core P).exi_102 derivation_expansion_with_integral_remainder)
  rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y] at m1
  have a1 := neg_abs_le (matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y -
    matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y)
  have a2 := neg_abs_le (matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y -
    matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ((w.core P).exi_102 derivation_expansion_with_integral_remainder))
  have hny := matrix_norm_nonneg y
  have evr_100 : isi_100 y * dist (finite_point_modification (P : ℕ) MonotoneOrbitBounds z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
      (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤ isi_100 y * (k * δ) :=
    mul_le_mul_of_nonneg_left hlip hny
  have blm_100 : isi_100 (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) * dist y ((w.core P).exi_102 derivation_expansion_with_integral_remainder) ≤
      (∑ v ∈ C, isi_100 (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((matrix_norm_nonneg _).trans hn')
  rw [e1] at hwit
  nlinarith

end ExtendedRiemannHypothesis_1.PrimeResidues_5
