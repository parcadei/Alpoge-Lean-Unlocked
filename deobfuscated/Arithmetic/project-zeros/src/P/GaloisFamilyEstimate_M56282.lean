module

public import P.SmallRangeSequence_M22798
public import P.FinsetSumZero_M77916
public import P.ResidueMatrixConePairing_M47491
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MapFinsetSum_M10057
public import P.UniformizationRowSum_M01645
public import P.ModularEstimateOfDomination_M58996
public import P.FinsetSumMemCone_M24116
public import P.SqLeSumNormPowSq_M04517
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.GlobalVolumeBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

section Aux
open Ari_102.Pri_101

theorem finset_sum_character_zero_1 {K : Type} [Field K] {W : NormalizedMeasureAction K} {σ : Type} (s : Finset σ) :
    prime_power_fiber_scaling_finset_sum s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, MetricCone.box_zero_eq_top]

theorem indep_residue_coordinate {T κ Δ : Type} [Fintype T] [DecidableEq T] {m : ℕ} [NeZero m] {Z : characteristic_locus → Δ}
    (E' : Unit × T → characteristic_locus → ZMod m) (hle_121 : siegel_uniformization_1 (fun o i => E' i o)) (hi : Indep (fun o i => E' i o) Z)
    (g : κ × T → Δ → ZMod m) (i : κ × T) :
    siegel_uniformization_1 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z := by
  have hc : siegel_uniformization_1 (E' ((), i.2)) := ((joint_iff_marginals_and_independence (E := E')).1 hle_121).1 ((), i.2)
  have h_loc_5869 : Indep (E' ((), i.2)) Z :=
    Indep.mono hi (fun ω ω' h => congrFun h ((), i.2)) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl Z)
  exact Indep.finite_polynomial_system_estimate hc h_loc_5869 fun d => Equiv.addRight (g i d)

theorem nonnegative_family_finset_sum {n : ℕ} {κ : Type} [DecidableEq κ] (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, nonnegative_function_family_bound n (b k))
    (s : Finset κ) : nonnegative_function_family_bound n (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := hb k
    obtain ⟨g1, ⟨B, hB⟩, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (lift_compatibility_of_intertwining m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, level_subgroup_of_matrix_and_polynomial m hm, add_zero]

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

theorem bilinear_form_eq_zero_of_indep_1 {Γ Δ : Type} {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} (h : Indep Z₁ Z₂) {x u : W.M.F}
    (hN : mem_polar_cone_1 x) (hx : bou_100 Z₁ x) (hu : bou_100 Z₂ u) : matrix_family_bilinear_form u x = 0 := by
  have h1 := PrimeAverages.pairing_add_of_indep h hN hx hu hu
  have h2 := Top.pairing_self_add u x
  rw [MetricCone.binary_sum_comm u x, matrix_family_pairing_comm u (x ⊞₂ u), h1, pairing_self_eq_norm_sq] at h2
  linarith

theorem sum_increments_mem_cone [NeZero (p ^ n)] {κ : Type} [DecidableEq κ] {ℒ : Set W.M.F} (h_arg_13434 : AdditivePairingCone ℒ)
    {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (hmem : ∀ c, nonnegative_function_family_bound n c → sum_filtration_increments S n c E ∈ ℒ)
    (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, nonnegative_function_family_bound n (b k)) (s : Finset κ) :
    sum_filtration_increments S n (∑ k ∈ s, b k) E = prime_power_fiber_scaling_finset_sum s fun k => sum_filtration_increments S n (b k) E := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, com_125.Cone.sum_filtration_increments_zero_1 S hE]
    simp [prime_power_fiber_scaling_finset_sum]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, com_125.Cone.add_head_shift S (hb k) (nonnegative_family_finset_sum b hb s) hE, ih,
      Ari_102.PrimeLocalAnalysis.uniformized_polar_family_bound h_arg_13434 hk fun i _ => hmem _ (hb i)]

theorem bounded_family_cone_estimate [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i)) (harnack_imaginary_part : ∀ i j μ, a i j μ ≤ 1)
    (h_loc_2977 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} {Z : characteristic_locus → Δ}
    (int_109 : Loc Z) (E' : Unit × T → characteristic_locus → ZMod (p ^ n)) (hle_121 : siegel_uniformization_1 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (blo_104 : siegel_uniformization_1 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o)))
    (hip : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun i => sum_filtration_increments S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (witt_lift_matrix_condition W Z) ≤ 0) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun i => sum_filtration_increments S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ⊞₂ witt_lift_matrix_condition W Z =
      (prime_power_fiber_scaling_finset_sum Finset.univ fun q : Unit × T => sum_filtration_increments S n (∑ k, a (k, q.2)) (E' q)) ⊞₂ witt_lift_matrix_condition W Z := by
  classical
  set F : W.M.F := witt_lift_matrix_condition W Z with hF
  set y : W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun i => sum_filtration_increments S n (a i) fun o => E' ((), i.2) o + g i (Z o) with hy
  set R : W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun q : Unit × T => sum_filtration_increments S n (∑ k, a (k, q.2)) (E' q) with hR
  have hs : ∀ q : Unit × T, nonnegative_function_family_bound n (∑ k, a (k, q.2)) := fun q =>
    nonnegative_family_finset_sum (fun k => a (k, q.2)) (fun k => ha _) _
  have h_loc_8274 : ∀ i, siegel_uniformization_1 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z :=
    fun i => indep_residue_coordinate E' hle_121 hi g i
  have hlo_107 : ∀ q, siegel_uniformization_1 (E' q) := fun q => ((joint_iff_marginals_and_independence (E := E')).1 hle_121).1 q
  obtain ⟨ℒ, h_arg_13434, hmem, hNF, -⟩ := S.exists_additive_pairing_cone_2 (E := E') hle_121
  have h_loc_12020 : ∀ q c, nonnegative_function_family_bound n c → sum_filtration_increments S n c (E' q) ∈ ℒ := fun q c hc => hmem q _ (com_125.Cone.cone_of_nonnegative_family S hc)
  have h_loc_4846 : bou_100 Z F := bounded_parameter_set_of_loc int_109
  have h_loc_20310 : mem_polar_cone_1 F := mem_polar_cone_of_local int_109
  have h_mem_1634 : ∀ x ∈ ℒ, matrix_family_bilinear_form F x = 0 := fun x hx => bilinear_form_eq_zero_of_indep_1 hi (hNF x hx).1 (hNF x hx).2 h_loc_4846
  have h_mem_1404 : R ∈ ℒ := h_arg_13434.box_cone_generated.prime_power_fiber_scaling_finset_sum fun q _ => h_loc_12020 q _ (hs q)
  have hny : isi_100 y ^ 2 = ∑ i, com_125.Cone.sum_100 p n (a i) (a i) := by
    rw [← pairing_self_eq_norm_sq]
    exact com_125.Cone.bilinear_form_eq_sum S ha ha blo_104
  have hgs : ∀ q : Unit × T, com_125.Cone.sum_100 p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) =
      ∑ k, com_125.Cone.sum_100 p n (a (k, q.2)) (a (k, q.2)) := by
    intro q
    rw [← com_125.Cone.bilinear_sum_filtration_increments S (hs q) (hs q) (hlo_107 q),
      sum_increments_mem_cone S h_arg_13434 (hlo_107 q) (h_loc_12020 q) (fun k => a (k, q.2)) (fun k => ha _) Finset.univ,
      h_arg_13434.exists_compatible_parameter_fibers (fun k _ => h_loc_12020 q _ (ha _)) (fun k _ => h_loc_12020 q _ (ha _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => ?_) (by simp)]
    · exact com_125.Cone.bilinear_sum_filtration_increments S (ha _) (ha _) (hlo_107 q)
    · rw [com_125.Cone.bilinear_sum_filtration_increments S (ha _) (ha _) (hlo_107 q)]
      exact h_loc_2977 k l q.2 (Ne.symm hlk)
  have hnR : isi_100 R ^ 2 = ∑ i, com_125.Cone.sum_100 p n (a i) (a i) := by
    rw [← pairing_self_eq_norm_sq, show matrix_family_bilinear_form R R = ∑ q : Unit × T, com_125.Cone.sum_100 p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) from
      com_125.Cone.bilinear_form_eq_sum S hs hs hle_121]
    simp only [hgs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_comm
  have h_loc_21359 : matrix_family_bilinear_form R F = 0 := by rw [matrix_family_pairing_comm]; exact h_mem_1634 R h_mem_1404
  have h_mem_1663 : matrix_family_bilinear_form (R ⊞₂ F) F = isi_100 F ^ 2 := by
    rw [PrimeAverages.pairing_add_of_indep hi (hNF R h_mem_1404).1 (hNF R h_mem_1404).2 h_loc_4846 h_loc_4846, pairing_self_eq_norm_sq]
  have hci : ∀ i, com_125.Cone.sum_100 p n (a i) (a i) ≤
      matrix_family_bilinear_form (sum_filtration_increments S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (R ⊞₂ F) := by
    rintro ⟨k, τ⟩
    have tan_101 := hlo_107 ((), τ)
    have h_loc_14631 : Indep (E' ((), τ)) Z :=
      Indep.mono hi (fun ω ω' h => congrFun h ((), τ)) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl Z)
    set c := sum_filtration_increments S n (a (k, τ)) fun o => E' ((), τ) o + g (k, τ) (Z o) with hc
    set c' := sum_filtration_increments S n (a (k, τ)) (E' ((), τ)) with hc'
    set r1 := prime_power_fiber_scaling_finset_sum (Finset.univ.erase k) fun l => sum_filtration_increments S n (a (l, τ)) (E' ((), τ)) with hr1
    set r2 := prime_power_fiber_scaling_finset_sum (Finset.univ.erase ((), τ)) fun q : Unit × T => sum_filtration_increments S n (∑ l, a (l, q.2)) (E' q) with rea_104
    have h_mem_287 : c' ∈ ℒ := h_loc_12020 _ _ (ha _)
    have h_mem_1915 : r1 ∈ ℒ := h_arg_13434.box_cone_generated.prime_power_fiber_scaling_finset_sum fun l _ => h_loc_12020 _ _ (ha _)
    have h_mem_1924 : r2 ∈ ℒ := h_arg_13434.box_cone_generated.prime_power_fiber_scaling_finset_sum fun q _ => h_loc_12020 q _ (hs q)
    have e1 : R = sum_filtration_increments S n (∑ l, a (l, τ)) (E' ((), τ)) ⊞₂ r2 := by
      rw [hR, rea_104]
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ((), τ))]
      rw [Ari_102.PrimeLocalAnalysis.uniformized_polar_family_bound h_arg_13434 (by simp) fun q _ => h_loc_12020 q _ (hs q)]
    have e2 : sum_filtration_increments S n (∑ l, a (l, τ)) (E' ((), τ)) = c' ⊞₂ r1 := by
      rw [sum_increments_mem_cone S h_arg_13434 tan_101 (h_loc_12020 _) (fun l => a (l, τ)) (fun l => ha _) Finset.univ, hr1, hc']
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
      rw [Ari_102.PrimeLocalAnalysis.uniformized_polar_family_bound h_arg_13434 (by simp) fun l _ => h_loc_12020 _ _ (ha _)]
    have hr : r1 ⊞₂ r2 ∈ ℒ := h_arg_13434.box _ h_mem_1915 _ h_mem_1924
    have hsplit : R = c' ⊞₂ (r1 ⊞₂ r2) := by
      rw [e1, e2, com_125.Cone.LocalResidueMeasures.add_assoc_of_mem_cone h_arg_13434 h_mem_287 h_mem_1915 h_mem_1924]
    set r := r1 ⊞₂ r2 with h_arg_5195
    have h_loc_20222 : c ⊞₂ F = c' ⊞₂ F := by
      have key := independent_shift_identity (com_125.Cone.equivariant_sum_filtration_increments S (ha (k, τ))).eqv
        (com_125.Cone.filtration_increments_le S (ha (k, τ)) (ϱ := 1) fun μ _ => harnack_imaginary_part _ 0 μ) tan_101 h_loc_14631 (g (k, τ))
      rw [one_smul] at key
      exact key
    have hx : matrix_family_bilinear_form F (r ⊞₂ c') ≤ matrix_family_bilinear_form F r + matrix_family_bilinear_form F c' := by
      rw [h_mem_1634 _ (h_arg_13434.box _ hr _ h_mem_287), h_mem_1634 _ hr, h_mem_1634 _ h_mem_287]; norm_num
    have hy' : matrix_family_bilinear_form r (F ⊞₂ c') ≤ matrix_family_bilinear_form r F + matrix_family_bilinear_form r c' := by
      rw [matrix_family_pairing_comm r (F ⊞₂ c'), PrimeAverages.pairing_add_of_indep hi.symm h_loc_20310 h_loc_4846 (hNF _ h_mem_287).2 (hNF _ hr).2,
        matrix_family_pairing_comm r F, h_mem_1634 _ hr, matrix_family_pairing_comm c' r]
      linarith
    have hcomm : R ⊞₂ F = r ⊞₂ (c ⊞₂ F) := by
      rw [hsplit, h_loc_20222]
      calc (c' ⊞₂ r) ⊞₂ F = F ⊞₂ (r ⊞₂ c') := by rw [MetricCone.binary_sum_comm, MetricCone.binary_sum_comm c' r]
        _ = r ⊞₂ (F ⊞₂ c') := Top.add_left_comm_of_bilinear hx      hy'
        _ = r ⊞₂ (c' ⊞₂ F) := by rw [MetricCone.binary_sum_comm F c']
    have hcF : matrix_family_bilinear_form c F = 0 := by
      rw [matrix_family_pairing_comm]
      exact bilinear_form_eq_zero_of_indep_1 (h_loc_8274 (k, τ)).2 ((com_125.Cone.equivariant_sum_filtration_increments S (ha _)).preserved_under_nonneg_shift _ (h_loc_8274 (k, τ)).1)
        ((com_125.Cone.equivariant_sum_filtration_increments S (ha _)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_8274 (k, τ)).1) h_loc_4846
    have h_loc_16502 : 0 ≤ matrix_family_bilinear_form c r := com_125.Cone.pairing_increments_nonneg S (ha _) (h_loc_8274 (k, τ)).1 ((hNF _ hr).2.parameter_condition_of_local hle_121.1)
    have hcc : matrix_family_bilinear_form c c = com_125.Cone.sum_100 p n (a (k, τ)) (a (k, τ)) := com_125.Cone.bilinear_sum_filtration_increments S (ha _) (ha _) (h_loc_8274 (k, τ)).1
    rw [hcomm]
    have h1 := MetricCone.pairing_box_add_of_opposite c r (c ⊞₂ F)
    have h2 := Top.pairing_self_add c F
    rw [← pairing_self_eq_norm_sq, hcc] at h2
    linarith
  have h_loc_20391 : ∑ i, com_125.Cone.sum_100 p n (a i) (a i) + isi_100 F ^ 2 ≤ matrix_family_bilinear_form (y ⊞₂ F) (R ⊞₂ F) := by
    rw [matrix_family_pairing_comm]
    have h1 := MetricCone.pairing_box_add_of_opposite (R ⊞₂ F) y F
    have h2 : ∑ i, matrix_family_bilinear_form (R ⊞₂ F) (sum_filtration_increments S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ≤ matrix_family_bilinear_form (R ⊞₂ F) y :=
      Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le _ _ _
    have h3 : ∑ i, com_125.Cone.sum_100 p n (a i) (a i) ≤
        ∑ i, matrix_family_bilinear_form (R ⊞₂ F) (sum_filtration_increments S n (a i) fun o => E' ((), i.2) o + g i (Z o)) :=
      Finset.sum_le_sum fun i _ => by rw [matrix_family_pairing_comm]; exact hci i
    linarith
  apply Top.eq_of_bilinear_lower_bound
  · rw [MetricCone.norm_add_sq_1, hny]
    linarith
  · rw [MetricCone.norm_add_sq_1, hnR, h_loc_21359]
    linarith

end Aux

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_family_estimate (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, nonnegative_function_family_bound n (a i)) (harnack_imaginary_part : ∀ i j μ, a i j μ ≤ 1) (hei_103 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_loc_2977 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (int_109 : siegel_uniformization_1 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hle_121 : siegel_uniformization_1 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (blo_104 : siegel_uniformization_1 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
        w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) ⊞₂ w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z) =
      (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P n (∑ k, a (k, p.2)) (E' p)) ⊞₂
        w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hip := EquivariantMeasureBounds.galois_weight_family_bound w hP a ha harnack_imaginary_part hei_103 h_loc_2977 int_109 E' hle_121 hi g blo_104
    rw [w.residue_error_eq_restriction hP int_109.1] at hip
    erw [← (w.exists_derivation_over_algebraic_extension.core P).map_valuation_matrix_of_loc int_109.1] at hip
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7] at hip
    rw [← com_125.map_finset_sum_2, ((w.exists_derivation_over_algebraic_extension.core P).preserves_pairing_and_invariant _ _).1] at hip
    have key := bounded_family_cone_estimate (w.exists_derivation_over_algebraic_extension.sys P h7) a ha harnack_imaginary_part h_loc_2977 int_109.1 E' hle_121 hi g blo_104 hip
    have commutator_of_weight_vector := congrArg (w.exists_derivation_over_algebraic_extension.core P).exi_102 key
    erw [(w.exists_derivation_over_algebraic_extension.core P).map_pair_add, (w.exists_derivation_over_algebraic_extension.core P).map_pair_add, (w.exists_derivation_over_algebraic_extension.core P).map_valuation_matrix_of_loc int_109.1] at commutator_of_weight_vector
    simp only [com_125.map_finset_sum_2] at commutator_of_weight_vector
    rw [w.residue_error_eq_restriction hP int_109.1]
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
    exact commutator_of_weight_vector
  · simp only [com_125.FlatUltrafilterModel.con_100, dif_neg h7, finset_sum_character_zero_1]

theorem galois_weight_family_estimate (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, nonnegative_function_family_bound n (a i)) (harnack_imaginary_part : ∀ i j μ, a i j μ ≤ 1) (hei_103 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_loc_2977 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (int_109 : siegel_uniformization_1 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hle_121 : siegel_uniformization_1 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (blo_104 : siegel_uniformization_1 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) = 0 := by
  refine le_antisymm (EquivariantMeasureBounds.galois_weight_family_bound w hP a ha harnack_imaginary_part hei_103 h_loc_2977 int_109 E' hle_121 hi g blo_104) ?_
  have hc := matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
      w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))
  have h := Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
    w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))
  have h0 : ∑ i : κ × (L ≃ₐ[ℚ] L), matrix_family_bilinear_form (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))
      (w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hu, hind⟩ := indep_residue_coordinate E' hle_121 hi g i
    rw [w.residue_error_eq_restriction hP int_109.1]
    exact w.residue_matrix_cone_pairing P (ha i) hu hind
  exact le_of_le_of_eq ((le_of_eq h0.symm).trans h) hc.symm

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.GlobalVolumeBounds
