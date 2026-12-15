module

public import P.NumberFieldPolynomialCondition_M04412
public import P.ExistsNonzeroIntegerSpecialization_M67862
public import P.BoxParametrizationBot_M08473

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.local_taylor_congruence.PolynomialWeights w_arith.V.local_taylor_congruence.Affine
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
private theorem transform_variable (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    disjoint_average_norm_dist_bounds p dep K (X l) = X (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, ← MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l)]
  rfl

private theorem exists_average_norm_witness [Finite ι] (h1 : ∀ l, dep l = 1) {Q : Pol_101 K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      disjoint_average_norm_dist_bounds p dep K h = Q := by
  have := Fintype.ofFinite ι
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := MultivariatePolynomialCoefficients.exists_preimage_of_support_lift (transform_variable (p := p) h0) (R := Q) fun b _ =>
    MultivariatePolynomialCoefficients.exists_scaled_weights_with_log_bound (fun l l' hl => congrArg (fun w : RelationTerm dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl
        (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have eva_108 : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← MultivariatePolynomialCoefficients.scaled_weight_eq_degree (p := p) h0]
    exact mem_weighted_polynomial_subspace_iff.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 eva_108
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, eva_108, fun b hb => ?_, exists_weighted_homogeneous_monic_relation a ha, hh⟩
  exact_mod_cast (exists_weighted_homogeneous_monic_relation b (mem_support_iff.2 hb)).trans (exists_weighted_homogeneous_monic_relation a ha).symm

private theorem exists_updated_polynomial_atlas [Finite ι] [DecidableEq ι] [CharP K p] [Infinite K] {l : ι}
    (hl : 2 ≤ dep l) {Q : Pol_101 K dep} {γ : ℝ} {N : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ)
    (hN : γ ≤ N) (hp : N < p) :
    ∃ (Q' : Pol_101 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weighted_polynomial_subspace p _ K 1 γ' ∧
      γ' ≤ ((N + 1) * N : ℕ) ∧ atlas_algebra_map p dep _ K Q' ∈ polynomial_threshold_ideal p 2 Q := by
  have := Fintype.ofFinite ι
  let y : RelationTerm dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_loc_11100, hle₁, h_le_6526, hs₁⟩ :=
    exists_nonzero_weighted_polynomial hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := exists_supported_weighted_lift hy hy0 hQ₁ h_loc_11100 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := MultivariatePolynomialCoefficients.weight_nonneg_of_mem_ne_zero hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact threshold_ideal_le_add h_le_6526 hD'

end elimination

private theorem polynomial_atlas_depth_bound (S N : ℕ) (p : ℕ) [Fact p.Prime] (hp : (N + 1) ^ 2 ^ S < p)
    (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] (dep : ι → ℕ)
    (Q : Pol_101 K dep) (γ : ℝ) (h0 : ∀ l, 1 ≤ dep l) (hS : ∑ l, (dep l - 1) ≤ S) (hQ : Q ≠ 0)
    (hγ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hN : γ ≤ N) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ (N + 1) ^ 2 ^ S ∧
      disjoint_average_norm_dist_bounds p dep K h ∈ polynomial_threshold_ideal p (2 * S) Q := by
  classical
  induction S generalizing N dep Q γ with
  | zero =>
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_average_norm_witness h1 hQ hγ
    refine ⟨h, δ, hh, hδ, ?_, MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by positivity) _⟩
    have : δ ≤ N := Nat.cast_le.1 (h_le_5759.trans_le hN)
    simp only [pow_zero, pow_one]
    omega
  | succ S ih =>
    have h_le_6503 : N + 1 ≤ (N + 1) ^ 2 ^ (S + 1) := Nat.le_self_pow (by positivity) _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_5759, rfl⟩ := exists_average_norm_witness h1 hQ hγ
      have : δ ≤ N := Nat.cast_le.1 (h_le_5759.trans_le hN)
      exact ⟨h, δ, hh, hδ, by omega, MultivariatePolynomialCoefficients.mem_residue_set_of_plane_le (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have exc_100 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := exists_updated_polynomial_atlas exc_100 hQ hγ hN (by omega)
    obtain ⟨hle, h_loc_23187, hS'⟩ := MultivariatePolynomialCoefficients.exists_depth_decrement h0 exc_100 hS
    have exists_square_parameter_configuration : ((N + 1) * N + 1) ^ 2 ^ S ≤ (N + 1) ^ 2 ^ (S + 1) := by
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; nlinarith [Nat.zero_le N]) _
    obtain ⟨h, δ, hh, hδ, h_loc_10344, hb⟩ :=
      ih ((N + 1) * N) (exists_square_parameter_configuration.trans_lt hp) _ Q' γ' h_loc_23187 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, h_loc_10344.trans exists_square_parameter_configuration, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depth_change_preserves_polynomial_lift hle h_loc_23187 h, h2]
    exact threshold_ideal_le_add hD (depth_change_mem_threshold_ideal hle hb)

private theorem iterate_three_le_jump {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : G^[3] b ≤ jump_1 G b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 x
    change x ≤ G x
    omega
  have hmono := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family
  refine hmono ?_ b
  have h1 : G^[1] b ≤ G^[99] b := hmono (by norm_num) b
  have h2 : 2 ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 := hG.2 b
  simp only [Function.iterate_one] at h1
  omega

private theorem factorial_bound_le_third_iterate {G : ℕ → ℕ} (hG : Num_100 G) (s n k : ℕ) :
    (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) + 2 * (s + 1) * n ≤ G^[3] (s + n + k) := by
  set b := s + n + k
  set y := G b
  set z := G y
  have hy : (b + 2) ^ (b + 2) ≤ y := hG.2 b
  have hz : (y + 2) ^ (y + 2) ≤ z := hG.2 y
  have hw : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have hb2 : (b + 2) ^ 2 ≤ y := (Nat.pow_le_pow_right (by omega) (by omega)).trans hy
  have hyz : 2 ^ y ≤ z := (Nat.pow_le_pow_left (by omega) _).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hz)
  have hy2 : (y + 2) ^ 2 ≤ z := (Nat.pow_le_pow_right (by omega) (by omega)).trans hz
  have hsq : ∀ u v, u ≤ b + 2 → v ≤ b + 2 → u * v ≤ y := fun u v hu wed_100 =>
    (Nat.mul_le_mul hu wed_100).trans ((sq (b + 2)).symm.le.trans hb2)
  have hS : (s + 1) * (n - 1) ≤ y := hsq _ _ (by omega) (by omega)
  have hN : n * k ≤ y := hsq _ _ (by omega) (by omega)
  have hsn : (s + 1) * n ≤ y := hsq _ _ (by omega) (by omega)
  have ten_101 : (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) ≤ (z + 1) ^ z :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by omega) hS).trans hyz))
  have h_le_7861 : 2 * (s + 1) * n ≤ z := by
    have h1 : 2 * (s + 1) * n = 2 * ((s + 1) * n) := by ring
    have h2 : 2 * y ≤ (y + 2) ^ 2 := by nlinarith
    omega
  have hlast : (z + 1) ^ z + z ≤ (z + 2) ^ (z + 2) := by
    have h1 : (z + 1) ^ z ≤ (z + 2) ^ z := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (z + 2) ^ z := Nat.one_le_pow _ _ (by omega)
    calc (z + 1) ^ z + z ≤ (z + 2) ^ z + (z + 2) ^ z * z :=
          add_le_add h1 (Nat.le_mul_of_pos_left z h2)
      _ = (z + 2) ^ z * (z + 1) := by ring
      _ ≤ (z + 2) ^ z * (z + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (z + 2) ^ (z + 2) := by ring
  exact (show _ ≤ (z + 2) ^ (z + 2) by omega).trans hw

theorem single_step_lift_bound_holds : single_step_lift_bound := by
  intro clear G G' hG s n k hn
  have hlo_168 : Num_100 G := hG.1
  set κ := (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1))
  refine ⟨κ + 2 * (s + 1) * n, (factorial_bound_le_third_iterate hlo_168 s n k).trans
    ((iterate_three_le_jump hlo_168 _).trans (hG.2 _)), fun p _ hp K _ _ _ Q h_ne_zero_368 h_mem_811 => ?_⟩
  classical
  obtain ⟨Qs, h_arg_6595, nonvanishing_on_closed_ball_of_frequently⟩ := clear p K (Fin s) n k Q hn h_mem_811
  have h_loc_22762 : ev K _ (analytic_witt_lift p K s n) Qs = Q := by
    have h1 := nonvanishing_on_closed_ball_of_frequently (AnalyticCoordinateData K n (Fin s)) 1 (exists_universal_support_polynomial p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, eval_elimination_coordinate] at h1
    exact h1
  have h_ne_zero_758 : Qs ≠ 0 := fun h => h_ne_zero_368 (by rw [← h_loc_22762, h, map_zero])
  obtain ⟨h, δ, log_height_linear_family, hhom, h_loc_10344, h_loc_11879⟩ := polynomial_atlas_depth_bound ((s + 1) * (n - 1)) (n * k) p
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ)
    (fun _ => hn) (by simp) h_ne_zero_758 h_arg_6595 le_rfl
  have hlo_136 := exists_filtered_derivative_representation h_arg_6595 (homogeneous_transform_mem (fun _ => hn) hhom) h_loc_11879
  obtain ⟨T, hT⟩ : ∃ T : Set (AnalyticCoordinateData K n (Fin s)), T = {x | ∃ J : Mat_100 fun _ : Fin s => n,
      finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} :=
    ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : Mat_100 fun _ : Option (Fin s) => n, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weight_filtration_1 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (analytic_witt_lift p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := multi_index_weight_le (p := p) hn hI'
    obtain ⟨t, c, parabolic_lie_automorphism_exp_of_nilpotent_ad, hc⟩ := witt_coordinate_evaluation_relation (k := k)
      (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1) (Nat.succ_pos _) nonvanishing_on_closed_ball_of_frequently I
      (by push_cast at hw ⊢; linarith)
    rw [map_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_loc_7048 : c J = 0
    · rw [h_loc_7048, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_loc_7048
    have hA' : A ∈ weight_filtration_1 p _ K 1 (κ : ℝ) :=
      mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hA a ha).trans (by exact_mod_cast h_loc_10344)
    have h1 : c J ∈ weight_filtration_1 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) :=
      mem_weight_filtration_of_le_1 hn hcF (hJI.trans hw)
    have h2 := mul_mem_weight_filtration_add_2 h1 (witt_lift_preserves_weight hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (rank_le_of_weight_bound hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (analytic_witt_lift p K s n) A,
      mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (analytic_witt_lift p K s n) (disjoint_average_norm_dist_bounds p (fun _ : Option (Fin s) => n) K h) ∈
      Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (analytic_witt_lift p K s n)).toLinearMap)).2 ?_ hlo_136
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [specialization_average_bound hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : Mat_100 fun _ : Fin s => n, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : AnalyticCoordinateData K n (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J blo_104 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, exists_nonzero_integer_specialization K s h, dehomogenize_ne_zero hhom log_height_linear_family,
    (specialization_total_degree_le_3 hhom).trans (h_loc_10344.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨blo_104 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end w_arith.V.EffectiveForm_1.FiniteIndexData
