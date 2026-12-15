module
public import P.WittGaloisParameters_M21911
public import P.BlockWeightEqIte_M50857
public import P.ExistsWittRootExponent_M70759
public import P.MemRealSliceIff_M14346
public import P.ReprNatCastMul_M66825

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.GaloisDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem residue_representative_apply {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : mem_of_coordinate_extension D q)
    (j : D) : b.repr (exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  rw [com_125.Field.exists_uniform_adjoint_residual_bound, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem reconstruct_basis_coordinates_mod_1 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} [NeZero q]
    {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) : exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b q t) = t := by
  apply b.repr.injective
  ext j
  rw [residue_representative_apply b]
  simp only [basis_coordinates_mod]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem basis_coordinates_mod_mul_1 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {Q M' : ℕ} [NeZero Q]
    [NeZero M'] [NeZero (Q * M')] (x : mem_of_coordinate_extension D Q) (y : mem_of_coordinate_extension D M') :
    exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (Q * M') (exists_uniform_adjoint_residual_bound b x + (Q : 𝓞 L) * exists_uniform_adjoint_residual_bound b y)) = exists_uniform_adjoint_residual_bound b x + (Q : 𝓞 L) * exists_uniform_adjoint_residual_bound b y := by
  apply reconstruct_basis_coordinates_mod_1 b
  intro j
  have hQ : (Q : 𝓞 L) * exists_uniform_adjoint_residual_bound b y = (Q : ℤ) • exists_uniform_adjoint_residual_bound b y := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [hQ, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, residue_representative_apply b, residue_representative_apply b, smul_eq_mul]
  have hx : (x j).val < Q := ZMod.val_lt _
  have hy : (y j).val < M' := ZMod.val_lt _
  have hx' : ((x j).val : ℤ) < Q := by exact_mod_cast hx
  have hy' : ((y j).val : ℤ) + 1 ≤ M' := by exact_mod_cast hy
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [(Nat.cast_nonneg Q : (0 : ℤ) ≤ Q)]

theorem witt_root_step_bound (E : BlowupSequenceOpenCover L) (r : ℕ) (G : IntegralBasisPrimeParameters (E.w.is_transcendence_basis_sum_elim 1) E.w.extension_set_of_finset) (hq : (G.q₀ : ℕ) = E.P)
    (hn : G.n = r) (hN : G.N = 2) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hM : G.M 0 = E.top) (hr : 1 ≤ r)
    (h_loc_14692 : r ≤ ⌈E.Z ^ 5⌉₊) (hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4) :
    ∃ (g : Fin 2 → residue_coordinate_space) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H : Fin 2 → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      (∀ j : Fin 2, ∀ k < G.n,
        prime_power_lift_condition_reindex (g j) (G.X k) = E.w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * E.w.conjugate_integer_family 1 (G.admissible_parameter_pair j.1) o) ∧
      siegel_uniformization_1 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, thi_100 (fun ω => E.w.conjugate_integer_family 1 (prime_power_lift_condition_reindex (g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 ω)) ω ≠
        E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (H j) ω) ≤ E.sc.τ / 4 := by
  have key : ∀ (Q : ℕ) [NeZero Q], (G.q₀ : ℕ) ^ G.n = Q → G.M 0 = Q * E.slice_count r →
      ∃ (g : Fin 2 → residue_coordinate_space) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D Q) (H : Fin 2 → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
        (∀ j : Fin 2, ∀ k < G.n,
          prime_power_lift_condition_reindex (g j) (G.X k) = E.w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * E.w.conjugate_integer_family 1 (G.admissible_parameter_pair j.1) o) ∧
        siegel_uniformization_1 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
        ∀ j : Fin 2, thi_100 (fun ω => E.w.conjugate_integer_family 1 (prime_power_lift_condition_reindex (g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 ω)) ω ≠
          E.w.conjugate_integer_family 1 Ê ω + ((Q : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (H j) ω) ≤ E.sc.τ / 4 := by
    intro Q _ hQ h_loc_2104
    subst hQ
    obtain ⟨g, Ê, H, h_cont_63, hunif, h_loc_5136⟩ :=
      ResidueReduction.binary_integral_basis_decomposition G hπ hN (by omega) (E.slice_count r) h_loc_2104
    refine ⟨fun j => g j.1, Ê, H, fun j k hk => (h_cont_63 j.1 (by rw [hN]; exact j.2)).1 k hk, hunif, fun j => ?_⟩
    refine le_trans (locus_measure_mono fun ω hA => ?_) ((h_loc_5136 j).trans hu)
    intro hB
    apply hA
    haveI : NeZero ((G.q₀ : ℕ) ^ G.n * E.slice_count r) := ⟨by rw [← h_loc_2104]; exact NeZero.ne _⟩
    show exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (prime_power_lift_condition_reindex (g j.1) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 ω)) ω) = _
    rw [hB, h_loc_2104]
    have h := basis_coordinates_mod_mul_1 (E.w.is_transcendence_basis_sum_elim 1) (Ê ω) (H j ω)
    push_cast at h ⊢
    exact h
  have hM' : G.M 0 = E.P ^ r * E.slice_count r := by
    rw [hM]
    unfold BlowupSequenceOpenCover.top BlowupSequenceOpenCover.slice_count
    rw [← pow_add]
    congr 1
    omega
  exact key (E.P ^ r) (by rw [hq, hn]) hM'

theorem nonempty_witt_galois_parameters : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c' →
    ∀ (m r : ℕ) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.filtered_submodule_condition m r F → Nonempty (NumberFieldMeasure_4.WittGaloisParameters E m r F c) := by
  intro c
  obtain ⟨c', hc'⟩ := exists_witt_root_exponent (L := L) c
  refine ⟨c', fun E hE m r F hm1 h_loc_17113 hmn hr1 h_linIndep_34 hF => ?_⟩
  obtain ⟨scaled_pair_sum, outside_exceptional_primes⟩ := exists_galois_ball_family E hF
  obtain ⟨G, hq, hn, hN, hπ, hM, h_loc_15316, hadm⟩ := hc' E hE m r scaled_pair_sum hm1 h_loc_17113 hmn hr1 h_linIndep_34
  obtain ⟨C, hC⟩ := outside_exceptional_primes G.n (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T)) hn (by rw [hq])
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_loc_14692 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : (r : ℝ) ≤ E.Z ^ 5 := h_linIndep_34.trans (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4 := by
    have h_loc_9582 := h_loc_15316.residue_condition
    have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
    have hd : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    rw [div_le_iff₀ hu0] at h_loc_9582 ⊢
    change 8 * ((G.n : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * G.u at h_loc_9582
    nlinarith
  obtain ⟨g, Ê, H, h_cont_63, hunif, h_loc_19329⟩ := witt_root_step_bound E r G hq hn hN hπ hM hr1 h_loc_14692 hu
  have h_loc_3113 : ∀ i ≤ G.n, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (C.frame_vanishing_and_independence i) := by
    intro i hi
    rw [hC i hi]
    have hFi : E.filtered_submodule_condition m i F :=
      ⟨hF.1, fun i' hi' => hF.2.1 i' (by omega), fun i' hi' => hF.2.2 i' (by omega)⟩
    exact ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, NumberFieldMeasures.power_series_condition_of_eigenvalue E ⟨F, hFi, rfl⟩⟩
  exact ⟨⟨scaled_pair_sum, G, C, hq, hn, hN, hπ, hM, hC, h_loc_15316, h_loc_3113, hadm, g, h_cont_63, Ê, H, hunif, h_loc_19329⟩⟩

end ExtendedRiemannHypothesis_1.GaloisDistribution

namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nonempty_witt_galois_parameters : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c' →
    ∀ (m r : ℕ) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.filtered_submodule_condition m r F → Nonempty (WittGaloisParameters E m r F c) :=
  ExtendedRiemannHypothesis_1.GaloisDistribution.nonempty_witt_galois_parameters

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4

end
