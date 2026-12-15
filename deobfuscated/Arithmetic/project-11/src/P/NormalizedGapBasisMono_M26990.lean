import P.PolynomialSizeBounds_M22050
import P.OneMemWeightFiltrationZero_M61516

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1
  NumberFieldPolynomials_7.FiltrationBreakpoints.arithmetic_polynomial_bound_11
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Main

private theorem normalized_gap_basis_mono {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : theta_value_entry_nonvanishing g 𝓜 I) : theta_value_entry_nonvanishing
        g' 𝓜 I := by
  unfold theta_value_entry_nonvanishing ArithmeticPolynomials.effective_presentation_condition height_polynomial_bound Bounded_1 at *
  obtain ⟨h1, h2, hb1, hb2, ⟨h_mem_2364, h_loc_15306⟩, h_le_8493, h_loc_13604⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨h_mem_2364.trans hg, fun k => ⟨(h_loc_15306 k).1.trans hg, (h_loc_15306 k).2.trans hp⟩⟩,
    fun f => ⟨(h_le_8493 f).1.trans hg, fun k => ⟨((h_le_8493 f).2 k).1.trans hg, ((h_le_8493 f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(h_loc_13604 β).1.trans hg, (h_loc_13604 β).2.trans hp⟩⟩

private theorem quartic_le_majorant_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold power_growth_bound
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem siegel_step_complexity_bounds {a : ℕ} {G G' : ℕ → ℕ} (exists_square_parameter_configuration : SiegelGeneratorStep a G G') {g d E : ℕ}
    (con_105 : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := exists_square_parameter_configuration.1
  have h_le_4468 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (h_le_4468 x).trans (quartic_le_majorant_1 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (quartic_le_majorant_1 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (exists_square_parameter_configuration.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have h_le_1393 : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have h_loc_7876 := quartic_le_majorant_1 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (con_105.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (con_105.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem arithmetic_polynomial_bound_holds_3 : arithmetic_polynomial_bound_11 := by
  intro a G G' exists_square_parameter_configuration hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : theta_value_entry_nonvanishing (2 * g) 𝓜 I := normalized_gap_basis_mono (by omega) hV
  obtain ⟨hM, h_arg_6376, hB⟩ := hV
  unfold ArithmeticPolynomials.effective_presentation_condition height_polynomial_bound Bounded_1 at hB
  obtain ⟨E, hE, blo_104⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have con_105 : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨h_le_2509, hPb⟩ := siegel_step_complexity_bounds exists_square_parameter_configuration con_105 hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (arithmetic_polynomial_bound_11.coordinate_relation_term_3 hm1 i) : Pol_101 (padic_matrix_set_transform p) fun _ : ι => m + 1) ∈ weight_filtration_1 p _ _ 1 w :=
    fun i => by
      rw [hw, ← arithmetic_polynomial_bound_11.coordinate_relation_weight_eq (p := p) hm1 i]
      exact arithmetic_polynomial_bound_11.variable_mem_weight_filtration_const_two _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := h_arg_6376
  set h_loc_8415 : Pol_101 (padic_matrix_set_transform p) (fun _ : Φ => m + 1) :=
    X (arithmetic_polynomial_bound_11.coordinate_relation_term_3 hm1 a₁) - X (arithmetic_polynomial_bound_11.coordinate_relation_term_3 hm1 a₂) with h_le_456
  have h_loc_20070 : h_loc_8415 ∈ weight_filtration_1 p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * h_loc_8415 ^ (i : ℕ) ∈ weight_filtration_1 p (fun _ : Φ => m + 1) (padic_matrix_set_transform p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine arithmetic_polynomial_bound_11.mem_weight_filtration_mono ?_ (mul_mem_weight_filtration_add_2 hP (pow_mem_weight_filtration_4 h_loc_20070 i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans con_105)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M h_loc_14898 h_le_2281 using fun i : Fin d => blo_104 p c hc (P * h_loc_8415 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at h_le_2281
  obtain ⟨intertwining_condition, h_loc_10984⟩ : ∃ intertwining_condition : Matrix (Fin d) (Fin d) (Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = intertwining_condition i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [h_loc_10984] at h_loc_14898 h_le_2281
  let pull : (Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => m + 1) →ₐ[padic_matrix_set_transform p] Pol_101 (padic_matrix_set_transform p) fun _ : Φ => m + 1 :=
    aeval fun u => X (arithmetic_polynomial_bound_11.reindex_relation_term_2 (𝓜.fr 𝓜.root) u)
  have h_loc_7363 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S)
      (Θ : WittVector p S) (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v →
      (∀ Q, ev (padic_matrix_set_transform p) _ v (pull Q) = ev (padic_matrix_set_transform p) _ T Q) ∧ ev (padic_matrix_set_transform p) _ v h_loc_8415 = Θ.coeff 0 := by
    intro S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have h_exists_135 : vanishes_on_ideal I fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g) :=
      arithmetic_polynomial_bound_11.graded_configuration_map (WittVector.map (algebraMap (padic_matrix_set_transform p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v h_exists_135 exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2
    have hK' := hK (WittVector p S) _ T Θ v h_exists_135 exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (padic_matrix_set_transform p) (fun _ : Φ => m + 1) v).comp pull = ev (padic_matrix_set_transform p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [ev_variable, ev_variable]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [h_le_456, map_sub, ev_variable, ev_variable, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := arithmetic_polynomial_bound_11.constant_degree_atlas p (m + 1) hm1 c 𝓜.dl with hδ
  have h_loc_2440 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S) (Θ : WittVector p S)
      (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v → IsUnit (ev (padic_matrix_set_transform p) _ T δ) := fun S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings => by
    rw [hδ, arithmetic_polynomial_bound_11.eval_nested_witt_polynomial]
    exact exists_ad_nilpotent_eigenvector_of_row_pairings.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases prime_bound_le : δ = 0
  · refine ⟨1, arithmetic_polynomial_bound_11.mem_weight_filtration_mono
      (by positivity) arithmetic_polynomial_bound_11.one_mem_weight_filtration_zero_1, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have hu := h_loc_2440 S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    rw [prime_bound_le, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := intertwining_condition.charpoly with hχ
  have h_loc_9567 : ∀ k, χ.coeff k ∈ weight_filtration_1 p _ _ 1 ((d : ℝ) * b) :=
    arithmetic_polynomial_bound_11.charpoly_coeff_mem_weight_filtration intertwining_condition (Nat.cast_nonneg _) fun i j => h_loc_14898 i j
  have h_loc_7233 : δ ∈ weight_filtration_1 p _ _ 1 ((g : ℝ) * w) := by
    have h_loc_21446 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim
            (fun g => C ((c g).coeff 0)) fun i => X (arithmetic_polynomial_bound_11.coordinate_relation_term_3 hm1 i)) 𝓜.dl := rfl
    have h := arithmetic_polynomial_bound_11.eval_mem_weight_filtration_1 (p := p) 𝓜.dl
      (Sum.elim
          (fun g => C ((c g).coeff 0)) fun i => X (arithmetic_polynomial_bound_11.coordinate_relation_term_3 hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact arithmetic_polynomial_bound_11.mem_weight_filtration_mono hw0 (arithmetic_polynomial_bound_11.constant_mem_unit_weight_filtration _)
        | inr i => exact hX i
    rw [h_loc_21446]
    exact arithmetic_polynomial_bound_11.mem_weight_filtration_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => m + 1}, Q ∈ weight_filtration_1 p _ _ 1 x →
      pull Q ∈ weight_filtration_1 p (fun _ : Φ => m + 1) (padic_matrix_set_transform p) 1 x := fun hQ =>
    arithmetic_polynomial_bound_11.aeval_mem_weight_filtration_1 _
        (fun u => by rw [← arithmetic_polynomial_bound_11.weight_preserved_by_reindex (𝓜.fr 𝓜.root) u]; exact arithmetic_polynomial_bound_11.variable_mem_weight_filtration_const_two _) hQ
  set IsHypersurfacePresentation := pull δ ^ (E * p ^ m) with h_loc_9617
  have h_mem_421 : IsHypersurfacePresentation ∈ weight_filtration_1 p _ _ 1 ((E : ℝ) * g) := by
    refine arithmetic_polynomial_bound_11.mem_weight_filtration_mono (le_of_eq ?_) (pow_mem_weight_filtration_4 (hpd h_loc_7233) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(IsHypersurfacePresentation * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (IsHypersurfacePresentation * P) ^ k) with hP'
  have h_loc_23956 : P' ∈ weight_filtration_1 p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (mul_mem_weight_filtration_add_2 h_mem_421 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine arithmetic_polynomial_bound_11.mem_weight_filtration_mono ?_ (mul_mem_weight_filtration_add_2 (hpd (h_loc_9567 (k + 1))) (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 h_mem_421 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, arithmetic_polynomial_bound_11.mem_weight_filtration_mono (by exact_mod_cast h_le_2509) (h_loc_9567 0), P',
    arithmetic_polynomial_bound_11.mem_weight_filtration_mono (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) h_loc_23956, ?_, ?_⟩
  · have dif_105 : intertwining_condition.det ≠ 0 := by
      obtain ⟨coordinate_comparison, h_arg_11531, valuation_eq_one_iff_mem_and_inv, h_arg_2073, h_loc_23, h_le_5124⟩ := arithmetic_polynomial_bound_11.witt_lift_of_adjoin_root 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors prime_bound_le)
      have hpu := h_loc_7363 _ coordinate_comparison h_arg_11531 valuation_eq_one_iff_mem_and_inv h_arg_2073
      have height_bihomogeneous_le : ∀ i : Fin d, ((eval_sum_vars (fun g => WittVector.map
          (algebraMap (padic_matrix_set_transform p) (AdjoinRoot (arithmetic_polynomial_bound_11.localized_polynomial 𝓜 hm1 c))) (c g)) coordinate_comparison 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (padic_matrix_set_transform p) _ valuation_eq_one_iff_mem_and_inv P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (intertwining_condition i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := h_le_2281 i _ coordinate_comparison h_arg_11531 valuation_eq_one_iff_mem_and_inv h_arg_2073
        rw [map_mul, map_pow, hpu.2, h_le_5124] at h
        simp only [h_loc_23] at h
        rw [mul_assoc]
        exact h
      generalize h_loc_99 : ((eval_sum_vars (fun g => WittVector.map
          (algebraMap (padic_matrix_set_transform p) (AdjoinRoot (arithmetic_polynomial_bound_11.localized_polynomial 𝓜 hm1 c))) (c g)) coordinate_comparison 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (padic_matrix_set_transform p) _ valuation_eq_one_iff_mem_and_inv P) = pair_condition_1 at height_bihomogeneous_le
      have h_monic_17 := arithmetic_polynomial_bound_11.localized_polynomial_monic 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' h_monic_17).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, arithmetic_polynomial_bound_11.localized_polynomial, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' h_monic_17).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have h_loc_21243 : Algebra.leftMulMatrix bs pair_condition_1 =
          (intertwining_condition.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, height_bihomogeneous_le j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (arithmetic_polynomial_bound_11.localized_polynomial 𝓜
            hm1 c))
              (algebraMap _ _ (intertwining_condition j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (intertwining_condition j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) pair_condition_1 = algebraMap _ (Localization.Away δ) intertwining_condition.det := by
        rw [Algebra.norm_eq_matrix_det bs, h_loc_21243, Matrix.det_transpose, RingHom.map_det]
        rfl
      have eva_108 := arithmetic_polynomial_bound_11.localization_comparison_eq 𝓜 hm1 c prime_bound_le coordinate_comparison h_loc_23 pair_condition_1 fun Ω _ _ ψ hinj => by
        have is_unit_of_matrix_base_change := arithmetic_polynomial_bound_11.satisfies_presentation_map 𝓜 (WittVector.map (ψ : _ →+* Ω)) h_arg_2073
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (padic_matrix_set_transform p) (AdjoinRoot (arithmetic_polynomial_bound_11.localized_polynomial 𝓜 hm1 c))) (c
                g))) =
            fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at is_unit_of_matrix_base_change
        have hP0 := hgen Ω _ _ _ is_unit_of_matrix_base_change hinj
        have h1 : ψ (ev (padic_matrix_set_transform p) _ coordinate_comparison δ) =
            ev (padic_matrix_set_transform p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (coordinate_comparison i)) δ :=
          map_coordinate_eval ψ coordinate_comparison δ
        rw [hδ, arithmetic_polynomial_bound_11.eval_nested_witt_polynomial, arithmetic_polynomial_bound_11.eval_nested_witt_polynomial] at h1
        rw [← h_loc_99, map_mul, map_pow, h1, map_coordinate_eval]
        have hu := is_unit_of_matrix_base_change.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply eva_108
      rw [hnorm, h0, map_zero]
    intro h0
    apply dif_105
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    obtain ⟨positive_matrix_family_data, h_loc_5400⟩ := h_loc_7363 S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have h_loc_21463 : ev (padic_matrix_set_transform p) _ v IsHypersurfacePresentation =
        (eval_sum_vars (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [h_loc_9617, map_pow, positive_matrix_family_data, hδ, arithmetic_polynomial_bound_11.eval_nested_witt_polynomial]
    have height_bihomogeneous_le : ∀ i : Fin d, ∑ j, ev (padic_matrix_set_transform p) _ T (intertwining_condition i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((eval_sum_vars (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (padic_matrix_set_transform p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← h_le_2281 i S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings, map_mul, map_pow, h_loc_5400]
      ring
    generalize (eval_sum_vars
        (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at height_bihomogeneous_le h_loc_21463
    rcases Nat.eq_zero_or_pos d with has_matrix_derivative_at_ratio | h_loc_9470
    · have polynomial_condition_6 : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 has_matrix_derivative_at_ratio
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) exists_ad_nilpotent_eigenvector_of_row_pairings.2.1
      simp only [polynomial_condition_6, eval_parameter_polynomial, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have weierstrass_root_parameters : (intertwining_condition.map (ev (padic_matrix_set_transform p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (padic_matrix_set_transform p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact height_bihomogeneous_le i
    have h_loc_15655 := arithmetic_polynomial_bound_11.aeval_mul_vec_of_mul_vec_eq_smul _ w' _ weierstrass_root_parameters
      (intertwining_condition.map (ev (padic_matrix_set_transform p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at h_loc_15655
    have h0 := congrFun h_loc_15655 ⟨0, h_loc_9470⟩
    have hlt : (χ.map (ev (padic_matrix_set_transform p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (padic_matrix_set_transform p) _ T (χ.coeff (k + 1)) * (D * ev (padic_matrix_set_transform p) _ v P) ^ (k + 1) =
        (D * ev (padic_matrix_set_transform p) _ v P) *
          ∑ k ∈ Finset.range d, ev (padic_matrix_set_transform p) _ T (χ.coeff (k + 1)) * (D * ev (padic_matrix_set_transform p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, positive_matrix_family_data, h_loc_21463]
    linear_combination (-1 : S) * h0 - hs

end Main

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
