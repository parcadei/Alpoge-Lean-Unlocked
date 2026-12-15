module
public import P.ReduceProjectiveInteger_M34956
public import P.ObservableRelationTrans_M85458
public import P.SiegelUniformizationRowAdd_M03355
public import P.EventFunctionalMono_M01722
public import P.FiniteUnionLeSum_M41619

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

set_option maxHeartbeats 800000 in
open Classical in
theorem supported_prime_pair_estimate (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ pair_indexed_matrix ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_loc_6168 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) (s : Option ℤ) (hs : reduce_projective_integer p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (int_109 : siegel_uniformization_1 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (h_loc_1265 : i ∉ A) (h_inj_43 : j ∉ A) (infinite_place_bounds_1 : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : thi_100 (fun ω => combine_residue_coordinates E i j s ω ≠ infinite_place_bounds_1 (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, thi_100 (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ pair_indexed_matrix) :
    ∃ (E'' : I → characteristic_locus → ZMod (p ^ n)) (L L' : characteristic_locus → ZMod (p ^ n)) (Δ : Type) (Z' : characteristic_locus → Δ),
      (siegel_uniformization_1 fun ω α => E'' α ω) ∧ projective_direction_relation (E'' i) (E'' j) (reduce_projective_integer p s) L L' ∧ Indep L Z' ∧
      (∀ α ∈ A, ∃ (Δ' : Type) (h_arg_7083 : characteristic_locus → Δ'), Indep (E'' α) h_arg_7083 ∧ observable_relation (exi_114 L Z') (exi_114 (E'' α) h_arg_7083) ∧
        observable_relation (exi_114 (E'' α) h_arg_7083) (exi_114 L Z')) ∧
      isi_100 (Cone.projective_scalar_extension N (projective_weighted_value (residue_pair_measure_1 S n b E i j))) ^ 2 ≤
        isi_100 (Cone.projective_scalar_extension N (projective_weighted_value (residue_pair_measure_1 S n b E'' i j))) ^ 2 +
          10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card I * τ) (3 * T ^ 2)) ∧
      isi_100 (Cone.projective_scalar_extension (insert (reduce_projective_integer p s) N) (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E'' i j))
              (reduce_projective_integer p s) (t • witt_lift_matrix_condition W (exi_114 L Z')))) ^ 2 -
              10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card I * τ) (3 * T ^ 2)) ≤
        isi_100 (Cone.projective_scalar_extension (insert (reduce_projective_integer p s) N) (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E i j))
          (reduce_projective_integer p s) (t • witt_lift_matrix_condition W Z))) ^ 2 := by
  classical
  have adj_101 : 0 ≤ T := by linarith
  have h_le_3142 : 0 ≤ pair_indexed_matrix := le_trans t.2 ht
  obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ n), c = s.elim 0 fun s => (s : ZMod (p ^ n)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I, ℓ = s.elim j fun _ => i := ⟨_, rfl⟩
  obtain ⟨galois_coordinate_eq, h_le_4752⟩ : ∃ galois_coordinate_eq : I, galois_coordinate_eq = s.elim i fun _ => j := ⟨_, rfl⟩
  have h_loc_2035 := PrimeResidue_3.transvection_selected_coordinate hij E s
  have hfr := fun G : I → characteristic_locus → ZMod (p ^ n) => PrimeResidue_3.reduced_transvection_formula (p := p) hij G s
  have hcs := PrimeResidue_3.selected_indices_mem_pair (i := i) (j := j) s
  have eva_108 := PrimeResidue_3.selected_indices_ne hij s
  rw [← hc, ← hℓ] at h_loc_2035
  rw [← hc] at hfr
  rw [← hℓ, ← h_le_4752] at hcs eva_108
  simp only [← hℓ, ← h_le_4752] at hfr
  set F : I → characteristic_locus → ZMod (p ^ n) := row_transvection E i j c with hF
  have h_mem_1520 : siegel_uniformization_1 fun ω α => F α ω := siegel_uniformization_row_add hij hE c
  have h_le_4315 : ℓ ∉ A := by rcases hcs.1 with h | h <;> rw [h] <;> assumption
  have h_loc_788 : galois_coordinate_eq ∉ A := by rcases hcs.2 with h | h <;> rw [h] <;> assumption
  have h_ne_zero_1014 : ∀ α ∈ A, F α = E α := fun α hα => by
    rw [hF]; funext ω; simp [row_transvection, Function.update_of_ne (fun h : α = i => h_loc_1265 (h ▸ hα))]
  set B : Finset I := insert ℓ A with hB
  have h_mem_1511 : ℓ ∈ B := Finset.mem_insert_self _ _
  have h_loc_12404 : galois_coordinate_eq ∉ B := by
    rw [hB, Finset.mem_insert, not_or]; exact ⟨eva_108, h_loc_788⟩
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem h_le_4315
  have h_loc_13737 : A.card < Fintype.card I := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => h_loc_1265 (h ▸ Finset.mem_univ i)⟩)
  have h_loc_3748 : ((A.card : ℝ) + 1) ≤ Fintype.card I := by exact_mod_cast h_loc_13737
  set x : ℝ := ((A.card : ℝ) + 1) * τ with hx
  have hx0 : 0 ≤ x := by positivity
  set E' : characteristic_locus → ({β // β ∈ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hle_121
  set RationalSymplecticTransport : characteristic_locus → ({β // β ∉ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hRs
  have hP : siegel_uniformization_1 (exi_114 E' RationalSymplecticTransport) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_mem_1520 (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n))
  obtain ⟨h_loc_19829, h_arg_12631, h_arg_8527⟩ := uniform_pair_iff.1 hP
  set κ' : Θ → ({β // β ∈ B} → ZMod (p ^ n)) := fun z β => if β.1 = ℓ then infinite_place_bounds_1 z else κ β.1 z with hκ'
  have hτ' : thi_100 (fun ω => E' ω ≠ κ' (Z ω)) ≤ x := by
    have himp : ∀ ω, ¬(F ℓ ω ≠ infinite_place_bounds_1 (Z ω)) → ¬(∃ α ∈ A, E α ω ≠ κ α (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2
      funext β
      by_cases hβ : β.1 = ℓ
      · simp only [hle_121, hκ', if_pos hβ, hβ, h1]
      · have h_le_3501 : β.1 ∈ A := (Finset.mem_insert.1 β.2).resolve_left hβ
        simp only [hle_121, hκ', if_neg hβ, h_ne_zero_1014 _ h_le_3501, h2 _ h_le_3501]
    refine (ResidueSums.measure_le_add_of_cover himp).trans ?_
    · have h2 := PrimeResidue_3.finite_union_le_sum A fun α ω => E α ω ≠ κ α (Z ω)
      have h3 : ∑ α ∈ A, thi_100 (fun ω => E α ω ≠ κ α (Z ω)) ≤ A.card * τ := by
        simpa using Finset.sum_le_sum hA
      rw [h_loc_2035]
      rw [hx]; linarith
  have h_loc_14904 : Loc (exi_114 (fun ω α => E α ω) Z) := Loc.exi_114 hE.1 int_109.1
  obtain ⟨R, h_loc_7275, h_integrable_31⟩ := exists_independent_subset_rank_bound ({β // β ∈ B} → ZMod (p ^ n)) h_loc_14904
  have h_le_3826 : Indep Z R := Indep.mono h_integrable_31.symm (FiniteMeasureModels.coordinate_pair_relation _ _) (FiniteMeasureModels.random_variable_relation_refl R)
  obtain ⟨U, Z'', h_le_1128, hf1, hf2, hpU⟩ := frame_error_of_uniformization int_109 h_loc_7275 h_le_3826 κ' h_loc_19829 hτ'
  obtain ⟨hlo_105, h_arg_6722, h_arg_3700⟩ := uniform_pair_iff.1 h_le_1128
  have h_mem_1709 : thi_100 (fun ω => U ω ≠ E' ω) ≤ 2 * x := by
    have himp : ∀ ω, ¬(U ω ≠ κ' (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) → ¬(U ω ≠ E' ω) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2; rw [h1, h2]
    exact (ResidueSums.measure_le_add_of_cover himp).trans (by linarith)
  obtain ⟨h_arg_7992, h_arg_6457, h_arg_10823, h_arg_12699⟩ :=
    ResidueSums.exists_independent_coupling (L := U) (L' := E') (V := RationalSymplecticTransport) (E := RationalSymplecticTransport) hlo_105.1 h_arg_12631.1 h_arg_12631 h_arg_8527.symm
  rw [FiniteMeasureModels.measure_eq_zero_of_forall_not (A := fun ω => RationalSymplecticTransport ω ≠ RationalSymplecticTransport ω) fun ω h => h rfl, zero_add] at h_arg_12699
  set G : I → characteristic_locus → ZMod (p ^ n) := fun α ω => if h : α ∈ B then U ω ⟨α, h⟩ else h_arg_7992 ω ⟨α, h⟩ with hG
  have h_loc_17460 : siegel_uniformization_1 fun ω α => G α ω :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv (uniform_pair_iff.2 ⟨hlo_105, h_arg_6457, h_arg_10823.symm⟩)
      (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n)).symm
  have h_loc_23403 : thi_100 (fun ω => ∃ α, G α ω ≠ F α ω) ≤ 6 * x := by
    have himp : ∀ ω, ¬(U ω ≠ E' ω) → ¬(h_arg_7992 ω ≠ RationalSymplecticTransport ω) → ¬(∃ α, G α ω ≠ F α ω) := by
      intro ω h1 h2 h3
      push_neg at h1 h2
      obtain ⟨α, hα⟩ := h3
      apply hα
      by_cases h : α ∈ B
      · simp only [hG, dif_pos h, h1, hle_121]
      · simp only [hG, dif_neg h, h2, hRs]
    exact (ResidueSums.measure_le_add_of_cover himp).trans (by linarith)
  set E'' : I → characteristic_locus → ZMod (p ^ n) := row_transvection G i j (-c) with h_loc_129
  have h_loc_7155 : siegel_uniformization_1 fun ω α => E'' α ω := siegel_uniformization_row_add hij h_loc_17460 (-c)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ ω, (∀ α, G α ω = F α ω) → ∀ α, E'' α ω = E α ω := by
    intro ω h α
    rw [h_loc_129, PrimeResidue_3.row_transvection_congr h i j (-c) α, hF, PrimeResidue_3.row_transvection_neg_cancel E hij c α ω]
  have nonvanishing_on_closed_ball_of_frequently : ∀ (s' : ZMod (p ^ n)) α, thi_100 (fun ω => row_transvection E i j s' α ω ≠ row_transvection E'' i j s' α ω) ≤
      8 * Fintype.card I * τ := by
    intro s' α
    refine (ResidueSums.event_functional_mono fun ω h => ?_).trans (h_loc_23403.trans ?_)
    · by_contra hc'
      push_neg at hc'
      exact h (PrimeResidue_3.row_transvection_congr (fun β => (exists_ad_nilpotent_eigenvector_of_row_pairings ω hc' β).symm) i j s' α)
    · rw [hx]; nlinarith
  have h_loc_19099 : ∀ (s' : ZMod (p ^ n)) α, thi_100 (fun ω => row_transvection E'' i j s' α ω ≠ row_transvection E i j s' α ω) ≤
      8 * Fintype.card I * τ := fun s' α => by simpa [ne_comm] using nonvanishing_on_closed_ball_of_frequently s' α
  have h_le_2615 : ∀ β (h : β ∈ B), G β = fun ω => U ω ⟨β, h⟩ := fun β h => by
    funext ω; simp only [hG, dif_pos h]
  have h_loc_11829 : ∀ α (hα : α ∈ A), E'' α = fun ω => U ω ⟨α, Finset.mem_insert_of_mem hα⟩ := fun α hα => by
    rw [← h_le_2615 α, h_loc_129]; funext ω
    simp [row_transvection, Function.update_of_ne (fun h : α = i => h_loc_1265 (h ▸ hα))]
  set Z' := ResidueIntegration_4.masked_observable_pair U Z'' ⟨ℓ, h_mem_1511⟩ with hZ'
  have h_le_5656 := ResidueIntegration_4.masked_pair_trace_relation U Z'' (⟨ℓ, h_mem_1511⟩ : {β // β ∈ B})
  refine ⟨E'', G ℓ, G galois_coordinate_eq, _, Z', h_loc_7155, hfr G, ?_, fun α hα => ?_, ?_, ?_⟩
  · rw [h_le_2615 ℓ h_mem_1511]; exact ResidueIntegration_4.indep_masked_observable_pair h_le_1128 _
  · have h_loc_3861 := ResidueIntegration_4.masked_pair_trace_relation U Z'' (⟨α, Finset.mem_insert_of_mem hα⟩ : {β // β ∈ B})
    refine ⟨_, ResidueIntegration_4.masked_observable_pair U Z'' ⟨α, Finset.mem_insert_of_mem hα⟩, ?_, ?_, ?_⟩
    · rw [h_loc_11829 α hα]; exact ResidueIntegration_4.indep_masked_observable_pair h_le_1128 _
    · rw [h_le_2615 ℓ h_mem_1511, h_loc_11829 α hα]; exact ResidueIntegration_4.observable_relation_trans h_le_5656.1 h_loc_3861.2
    · rw [h_le_2615 ℓ h_mem_1511, h_loc_11829 α hα]; exact ResidueIntegration_4.observable_relation_trans h_loc_3861.1 h_le_5656.2
  ·
    have h1 := PrimeResidue_3.pair_weight_error_bound S b hij hT hn hcard hb weight_le h_le_3142 hτ h_loc_6168 E E'' hE h_loc_7155 nonvanishing_on_closed_ball_of_frequently N OnePoint.infty 0
      (by rw [show isi_100 (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : I → characteristic_locus → ZMod (p ^ n),
        Function.update (projective_weighted_value (residue_pair_measure_1 S n b E₀ i j)) OnePoint.infty 0 = projective_weighted_value (residue_pair_measure_1 S n b E₀ i j) :=
      fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1] at h1
    set φ := exists_uniform_approximation_exponent (8 * Fintype.card I * τ) (3 * T ^ 2) with h_loc_3056
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have hB : 0 ≤ pair_indexed_matrix ^ 2 := sq_nonneg _
    have polynomial_relation_iff : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have s1 : pair_indexed_matrix ^ 2 * T ^ 2 * φ ≤ pair_indexed_matrix ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left polynomial_relation_iff hB) hφ
    have mul_vec_eq_zero_of_det_ne_zero : (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg adj_101 4)) hφ)
    have hY : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * pair_indexed_matrix ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ)) := by
      ring
    have spe_100 : 10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (pair_indexed_matrix ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [spe_100]
    linarith
  ·
    have h_le_2768 : (Fintype.card {β // β ∈ B} : ℝ) ≤ T := by
      rw [Fintype.card_coe, hBc]; push_cast; linarith
    have form_nonneg_of_mem : 0 ≤ (n : ℝ) * Real.log p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
    have h_le_7296 : Real.log (Fintype.card ({β // β ∈ B} → ZMod (p ^ n))) ≤ T ^ 2 := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have : (Fintype.card {β // β ∈ B} : ℝ) * (n * Real.log p) ≤ T * T :=
        mul_le_mul h_le_2768 hn form_nonneg_of_mem adj_101
      nlinarith
    have h_mem_2352 : H R ≤ T ^ 2 := (entropy_le_log_card_of_loc h_loc_7275.1).trans h_le_7296
    have h_le_6331 : H (exi_114 Z R) ≤ 3 * T ^ 2 := by
      have h1 := entropy_le_log_card_of_loc (Loc.exi_114 int_109.1 h_loc_7275.1)
      have : Nonempty Θ := ⟨Z (Classical.arbitrary characteristic_locus)⟩
      have hpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
      have h_lt_1150 : (0 : ℝ) < Fintype.card ({β // β ∈ B} → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' h_lt_1150.ne'] at h1
      have h2 : Real.log (Fintype.card Θ) ≤ 2 * T := by
        calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log hpos hΘ
          _ = 2 * T := Real.log_exp _
      nlinarith
    have hu : isi_100 (t • witt_lift_matrix_condition W (exi_114 Z R)) ≤ 2 * pair_indexed_matrix * T := by
      rw [gauss_valuation_smul]
      have hF : isi_100 (witt_lift_matrix_condition W (exi_114 Z R)) ≤ 2 * T := by
        have h1 := local_value_sq_eq (W := W) (Loc.exi_114 int_109.1 h_loc_7275.1)
        have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition W (exi_114 Z R)) := dist_nonneg
        nlinarith
      have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition W (exi_114 Z R)) := dist_nonneg
      have exc_101 : (0 : ℝ) ≤ t := t.2
      nlinarith
    have hfix : ∀ v ∈ N, bou_100 (exi_114 (fun ω α => E α ω) Z) (projective_weighted_value (residue_pair_measure_1 S n b E i j) v) := by
      intro v wed_100
      induction v using OnePoint.rec with
      | infty => exact absurd wed_100 h_loc_20540
      | coe v0 =>
        show bou_100 _ (residue_pair_measure_1 S n b E i j (v0.val : ℤ))
        have hu := siegel_uniformization_row_add hij hE (((v0.val : ℤ) : ZMod (p ^ n)))
        refine ResidueIntegration_4.bounded_parameter_mono ?_ (Cone.bounded_parameter_of_uniform S hb hu)
        intro ω ω' h
        have h1 := congrArg Prod.fst h
        funext α
        exact PrimeResidue_3.row_transvection_congr (fun β => congrFun h1 β) i j _ α
    have h3 := ResidueIntegration_4.projective_excluded_point_bound hs (projective_weighted_value (residue_pair_measure_1 S n b E i j)) int_109.1 h_loc_7275 h_integrable_31.symm h_le_3826 hfix
      (FiniteMeasureModels.coordinate_pair_relation _ _) t
    have h_loc_17884 : witt_lift_matrix_condition W (exi_114 (G ℓ) Z') = witt_lift_matrix_condition W (exi_114 Z R) := by
      rw [h_le_2615 ℓ h_mem_1511]
      exact valuation_matrix_eq_of_same_fibers (ResidueIntegration_4.observable_relation_trans h_le_5656.1 hf1) (ResidueIntegration_4.observable_relation_trans hf2 h_le_5656.2)
    rw [h_loc_17884]
    have h2 := PrimeResidue_3.pair_weight_error_bound S b hij hT hn hcard hb weight_le h_le_3142 hτ h_loc_6168 E'' E h_loc_7155 hE h_loc_19099 (insert (reduce_projective_integer p s) N)
      (reduce_projective_integer p s) _ hu
    rw [Finset.card_insert_of_notMem hs] at h2
    set φ := exists_uniform_approximation_exponent (8 * Fintype.card I * τ) (3 * T ^ 2) with h_loc_3056
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have h4 : (t : ℝ) ^ 2 * H R ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by
      have exc_101 : (0 : ℝ) ≤ t := t.2
      have : (t : ℝ) ^ 2 ≤ pair_indexed_matrix ^ 2 := pow_le_pow_left₀ exc_101 ht 2
      calc (t : ℝ) ^ 2 * H R ≤ t ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h_mem_2352 (sq_nonneg _)
        _ ≤ pair_indexed_matrix ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have matrix_comparison_of_local_data : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    have polynomial_relation_iff : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * pair_indexed_matrix ^ 2 * T ^ 2 * φ + pair_indexed_matrix ^ 2 * T ^ 2 ≤
        10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ pair_indexed_matrix ^ 2 := sq_nonneg _
      have h_le_515 : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 matrix_comparison_of_local_data) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have integral_polynomial_hypothesis_of_aux_conditions : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA' : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : pair_indexed_matrix ^ 2 * T ^ 2 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left polynomial_relation_iff hB
      have s1 : pair_indexed_matrix ^ 2 * T ^ 2 * φ ≤ pair_indexed_matrix ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right h_le_515 hA'
      have mul_vec_eq_zero_of_det_ne_zero : (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg adj_101 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * pair_indexed_matrix ^ 2 * T ^ 2 * φ + pair_indexed_matrix ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ)) + pair_indexed_matrix ^ 2 * T ^ 2 := by ring
      have spe_100 : 10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (pair_indexed_matrix ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ)) := by ring
      have finite_prime_condition_of_max_valuation_diff : 2 * (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg adj_101 4)
      rw [e2, spe_100]
      rw [finite_prime_condition_of_max_valuation_diff] at s2
      linarith
    push_cast at h2
    linarith

end com_125.Field
