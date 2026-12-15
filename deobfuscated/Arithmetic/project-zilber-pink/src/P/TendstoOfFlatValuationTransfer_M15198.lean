module
public import P.LieRepresentationOfAdjointGeneration_M73837
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)

include hA in
theorem residue_measure_zero (a : ℕ) : residue_measure_condition_2 d n C₀ 0 a 0 := by
  filter_upwards [eventually_scale_bounds, eventually_pos_and_antitone] with s ht pos 𝒮 V _ _
  refine ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by linarith [ht.1]) (by simp),
    hol_101.pri_100 (pos.1 a).le fun p E hE => le_of_eq_of_le ?_ (pos.1 a).le⟩
  change dist _ ((𝒮 p).exi_102 ((𝒮 p).T.G 0 E)) = 0
  rw [(𝒮 p).T.residue_sum_zero_index E hE.1, EquivariantResidueModel.relation_at_zero, ← isi_100, (residue_map_preserves_invariants p.1 0).2]
  simp [isi_100]

include h₀
theorem eventually_exists_prime_measure_data {j a c : ℕ} (h : residue_measure_condition_2 d n C₀ j a c) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ 𝒮 : Inv_100 A n C₀ s,
    ∃ (B : modular_scale_family s n C₀ j) (G : A.M.F), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) := by
  filter_upwards [h, geometric_bound_of_generators n h₀] with s hL h_loc_15316 𝒮
  set q := s.hom_100 n C₀ (ex n j + 1)
  set q' := s.hom_100 n C₀ (ex n j)
  have : NeZero q' := ⟨by have := s.two_le_homogeneous_vanishing_bound n C₀ (ex n j); omega⟩
  have hV : ∀ ω, |(exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q' 0) ω : ℝ)| ≤ q' := fun ω => by
    rw [exists_uniform_adjoint_residual_bound, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨G, hG, lift⟩ := hL 𝒮 _ (h_loc_15316 _ 0 (one_le_exponent_1 n j)) hV
  obtain ⟨I, hI⟩ := exists_finite_variable_support hG.fin
  obtain ⟨prime_level, hX⟩ := exists_factorial_index_outside q (insert (sum_sq_norm_inner_matrix_mul_vec_eq q' 0) I)
  obtain ⟨B, rfl, hY⟩ := exists_box_of_factorial_bound_ne (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ _)
    (fun e => hX (Finset.mem_insert.2 (Or.inl e)))
  refine ⟨B, G, hG, ?_, I, hI, fun e => hX (Finset.mem_insert_of_mem e)⟩
  rw [Box.Y, hY]
  exact lift

theorem eventually_compatible_reduction_lift : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ)
    (G : A.M.F), 1 ≤ k → ε < 1 →
    CompatibleReductionLift 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ k) l)) → isi_100 G ≤ 2 := by
  filter_upwards [eventually_prime_weight_pos h₀, adjoint_residual_estimate_1 n h₀, eventually_integral_uniformization_tests n]
    with s hP hat hG 𝒮 j hj k l ε G hk hε hL
  obtain ⟨p, hp⟩ := hol_101.weighted_finset_estimate hL hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  rw [← (residue_map_preserves_invariants p.1 G).2]
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1, ((𝒮 p).projection_preserves_invariants ((𝒮 p).T.G j E)).2,
    cone_norm_le_add_dist (A.map_105 p.1 G) ((𝒮 p).exi_102 ((𝒮 p).T.G j E))]

include hA
theorem rat_of_projective_point_conditions (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s)
    {q q' : ℕ} (B : Box q q') (z : A.M.F) (R : ℝ) (nonpos_of_binary_coordinates : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    projective_point_field_condition s q → projective_point_field_condition s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, bou_100 (exi_114 B.X B.Y) (nonpos_of_binary_coordinates p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (filtration_level_condition_bounded_filtration_map B.X w) ≤ s.inu_100 2 ∧
      isi_100 w ≤ 3 * isi_100 z + s.lam * s.t / 5 + 20 ∧ hol_101 (s.inu_100 1) fun p =>
        let e := 3 * dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) + 20
        let u := differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (nonpos_of_binary_coordinates p)
        dist (B.g 6 • A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e ∧ isi_100 (exi_148 u) ≤ e ∧
          isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := siegel_family_level_comparison (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [eventually_counting_scale_bounds, hQ, eventually_mul_pow_le_scale 1 c] with s hs hQ blo_104 𝒮 q q' B z R nonpos_of_binary_coordinates hq hq' sq sq' hz hR fix
  unfold projective_point_field_condition at sq sq'
  have ht := hs.prime_measure_estimate_pos
  have root : √(Real.log q + Real.log q') ≤ s.t / 10 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  obtain ⟨w, hw, hX, hn, h_loc_10644⟩ := hQ 𝒮 B z R _ nonpos_of_binary_coordinates hq hq' (by nlinarith) hz
    (by linarith [hs.one_le_relation_prime_pow k]) (by linarith) fix
  refine ⟨w, hw.mono (by linarith [hs.scaled_square_le_lambda_sq, hs.pow_le_span_bounded_monomials hk, hs.one_le_relation_prime_pow k]) ?_,
    hX.trans (hs.inverse_unit_intertwines_antitone hk), by nlinarith [hs.eventually_lambda_pos], h_loc_10644.mono (hs.inverse_unit_intertwines_antitone (by omega)) fun _ h => h⟩
  linarith [hs.norm_pow_sub_pow_lt_one (show c < c + C₁ + 1 by omega), hs.norm_pow_sub_pow_lt_one (show C₁ < c + C₁ + 1 by omega),
    hs.one_le_relation_prime_pow (c + C₁ + 1)]

omit hA h₀ in
theorem equivariant_residue_model_estimate {p : Nat.Primes} {lam η : ℝ} (S : EquivariantResidueModel (p := p) (A.res p) n lam η) {q q' : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0}
    (hw : filtration_level_condition w R) (h_loc_20222 : HomogeneousMonomialCircuit S.T j δ (transport_along_observable B.box_residue (filtration_level_condition_bounded_filtration_map B.box_residue u)))
    (mab_100 : dist (B.g 6 • A.map_105 p w) (S.exi_102 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e) :
    ∃ yo, HomogeneousMonomialCircuit S.T j (δ + 4 * e) yo ∧ filtration_level_condition (yo B.X) R ∧
      dist (A.map_105 p w) (S.exi_102 (yo B.X)) ≤ e := by
  set v := filtration_level_condition_bounded_filtration_map B.box_residue u
  have exists_adic_conjugate : bou_100 B.box_residue v := bounded_filtration_map_mem B.box_residue u
  have back : transport_along_observable B.box_residue v B.X = (B.g 6)⁻¹ • v := by
    have := residue_reindex_eq_smul exists_adic_conjugate (B.g 6)⁻¹
    rwa [show prime_power_lift_condition_reindex (B.g 6)⁻¹ B.box_residue = B.X by rw [Box.box_residue, reindex_inv_reindex_1]] at this
  set r := A.map_105 p w
  have hr : r.prime_weight_bound_of_uniform_estimate R = r := filtration_level_condition.truncate_normalized_eq ((scale_radius_map_residue p (δ := 0)).1 hw)
  have hx : dist r (S.exi_102 (transport_along_observable B.box_residue v B.X)) ≤ e := by
    rwa [back, EquivariantResidueModel.relation_map_smul, ← dist_smul (B.g 6), smul_inv_smul]
  have exists_eval_growth_lipschitz : ∀ x y : (A.res p).M.F, dist (x.prime_weight_bound_of_uniform_estimate R) (y.prime_weight_bound_of_uniform_estimate R) ≤ dist x y := fun x y => by
    simpa using (Mri_100.lipschitz_scaled_projection R).dist_le_mul x y
  have hc : dist r (S.exi_102 ((transport_along_observable B.box_residue v B.X).prime_weight_bound_of_uniform_estimate R)) ≤ e := by
    rw [EquivariantResidueModel.relation_prime_weight_bound, ← hr]
    exact (exists_eval_growth_lipschitz _ _).trans (hr.symm ▸ hx)
  have move : dist (transport_along_observable B.box_residue v B.X) ((transport_along_observable B.box_residue v B.X).prime_weight_bound_of_uniform_estimate R) ≤ 2 * e := by
    rw [← EquivariantResidueModel.dist_embedding_eq S, EquivariantResidueModel.relation_prime_weight_bound]
    linarith [dist_triangle_left (S.exi_102 (transport_along_observable B.box_residue v B.X)) ((S.exi_102 (transport_along_observable B.box_residue v B.X)).prime_weight_bound_of_uniform_estimate R) r,
      (EquivariantResidueModel.relation_prime_weight_bound S R _) ▸ hc]
  have eqv : Eqv fun X : characteristic_locus → ZMod q => (transport_along_observable B.box_residue v X).prime_weight_bound_of_uniform_estimate R := fun g X hX => by
    rw [prime_weight_smul_1, h_loc_20222.eqv g X hX]
  refine ⟨fun X => (transport_along_observable B.box_residue v X).prime_weight_bound_of_uniform_estimate R, ?_, filtration_level_of_weight_bound R _, hc⟩
  exact (HomogeneousMonomialCircuit.mab_100 h_loc_20222 eqv (residue_generator_uniformization hq _) move).mono (by linarith)

theorem tendsto_of_flat_valuation_transfer (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ),
    j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G : A.M.F), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) →
    ∃ y, RationalShadowApproximation d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.eval_append_rename_right a') ∧ isi_100 y ≤ s.t * s.lam := by
  obtain ⟨a₁, loc⟩ := exists_uniform_box_bound n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, box⟩ := exists_prime_measure_data hA h₀ 2
  obtain ⟨C₂, word⟩ := rat_of_projective_point_conditions (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [eventually_counting_scale_bounds, loc, box, word, eventually_homogeneous_vanishing_bound n h₀, adjoint_residual_estimate_1 n h₀,
    eventually_compatible_reduction_lift (A := A) (n := n) h₀, eventually_mul_pow_le_scale 1 (c + 1), eventually_one_le_scaled_weight (a₁ + a' + 2), eventually_scale_multiple_le 1 (a' + 1)]
    with s hs loc box word small hat valuation_matrix_bound_2 blo_104 one inu_100 𝒮 j hj B G hG
  set ε := s.eval_append_rename_right (a₁ + a' + 2)
  have hl := hs.eventually_lambda_pos
  have hq := s.two_le_homogeneous_vanishing_bound n C₀ (ex n j + 1)
  have h_loc_18083 : 100 ≤ s.t := by nlinarith [hs.prime_measure_le_square, hs.prime_measure_estimate_pos]
  have e₂ := hs.hundred_mul_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)
  have e₃ := hs.hundred_mul_succ_le a'
  have h_loc_21043 := hG.rat.smul hA s.height_one_prime_weight
  rw [hs.height_one_prime_weight, ← pow_succ'] at h_loc_21043
  obtain ⟨z, hz, nz, sum_mul_vec_smul⟩ := box B.X _ _ _ (residue_generator_uniformization hq _) (small _ (ex_le_exp_mul n j)) h_loc_21043
    (by nlinarith [hs.scaled_square_le_lambda_sq, hs.prime_measure_estimate_pos]) (by linarith)
  rw [gauss_valuation_smul, hs.height_one_prime_weight] at nz
  have h_le_391 := valuation_matrix_bound_2 𝒮 j hj.le _ B.prime_exponent ε G (one_le_exponent_1 n j)
    (by linarith [hs.scaled_evaluation_le_one (show 0 < a₁ + a' + 2 by omega)]) hG.lift
  choose nonpos_of_binary_coordinates fix h_arg_8651 h_arg_4271 using fun p => loc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, dist_map_le, ny, ry⟩ := word 𝒮 B z _ nonpos_of_binary_coordinates hq (s.two_le_homogeneous_vanishing_bound n C₀ _) (small _ (ex_le_exp_mul n j))
    (small _ ((Nat.le_succ _).trans (ex_le_exp_mul n j)))
    (hz.mono le_rfl (hs.abs_add_pow_le (by omega) (by omega)))
    (by nlinarith [hs.scaled_square_le_lambda_sq, hs.exi_138, hs.prime_measure_estimate_pos]) fix
  refine ⟨y, ⟨hy, dist_map_le, ((sum_mul_vec_smul.eve_100 hG.lift).eve_100 ry).mono (by linarith [hs.scale_function_pos (a' + 1)])
    fun p hp => ?_⟩, by nlinarith [hs.exi_138]⟩
  obtain ⟨⟨h_arg_1801, lift⟩, h_arg_4738, h_arg_14275, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.prime_exponent (one_le_exponent_1 n j) p
  have derivation_eq_on_transcendence_basis : dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) ≤ 4 * (ε * s.lam) := by
    have a := h_arg_8651 p E hE
    rw [← (𝒮 p).dist_embedding_eq, binary_sum_comm, EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_nnreal_smul,
      EquivariantResidueModel.map_valuation_matrix_of_loc _ (residue_generator_uniformization hq _).1, dist_comm] at a
    have b := dist_translate_scaled_sum (A.map_105 p.1 (s.height_one_prime_weight • G)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) B.X)
      (s.height_one_prime_weight • (𝒮 p).exi_102 ((𝒮 p).T.G j E)) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) B.X)
    rw [dist_self, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, hs.height_one_prime_weight, ← DenseRationalPlaceSystem.map_to_residue_field_smul_2] at b
    have c := mul_le_mul_of_nonneg_left (lift E hE) hl.le
    linarith [dist_triangle4 (A.map_105 p.1 z) (A.map_105 p.1 (s.height_one_prime_weight • G) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) B.X)
      (s.height_one_prime_weight • (𝒮 p).exi_102 ((𝒮 p).T.G j E) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) B.X) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p))]
  have m₁ := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have m₂ := mul_le_mul_of_nonneg_right e₂ hl.le
  have m₃ := mul_le_mul_of_nonneg_right e₃ hl.le
  have has_prescribed_valuation_weights_1 : filtration_level_condition y (s.lam ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, sh, h_loc_8718, exists_gl_of_dyadic_inverse⟩ := equivariant_residue_model_estimate (𝒮 p) hq B has_prescribed_valuation_weights_1 (h_arg_4271 p (by linarith))
    (h_arg_4738.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at h_loc_8718
  exact ⟨yo, sh.mono (by linarith), h_loc_8718, by linarith⟩

end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
