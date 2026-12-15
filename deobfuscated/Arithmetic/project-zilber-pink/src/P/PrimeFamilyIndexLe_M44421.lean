import P.EncodingSizeBounds_M89925
import P.MemIffSupportWeightLe_M28137
import P.ExistsUniformTraceBound_M44118
import P.AevalMapSubring_M19582
import P.TruncateEqIffCoeffEq_M14500

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem witt_lift_step (p : ℕ) [Fact p.Prime] (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (j : ℕ) :
    null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U (j + 1) = null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U j ⊔ witt_coordinate_submodule_1 p n k r τ γ U j :=
  rfl

theorem witt_coordinate_evaluation (p : ℕ) [Fact p.Prime] (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (w : WittCoordinateLift p ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    ∀ (j : ℕ) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n), F ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U j →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ witt_coordinate_submodule_1 p n k r τ γ U i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, eva_108 => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (eva_108 (by rw [h0, map_zero])).elim
  | j + 1, F, hF, eva_108 => by
    rw [witt_lift_step] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases analytic_polynomial_condition_of_special_linear : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact eva_108 (by rw [map_add, h, analytic_polynomial_condition_of_special_linear, add_zero])
      obtain ⟨i, hi, G, hG, hne_106⟩ := witt_coordinate_evaluation p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hne_106⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, analytic_polynomial_condition_of_special_linear⟩

theorem integer_witt_lift_degree_bound (p : ℕ) [Fact p.Prime] (y : CompatibleLevelOperators ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y) (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n F) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) F := by
  unfold exists_map_of_aeval_eq_zero_iff ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := witt_lift_truncate_congr (p := p) (S := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 ht v.1.2 v.2

private theorem prime_family_index_le (hn : 0 < n) (l : CompatibleLevelOperators ι κ φ s) : summand_degree ι κ φ n s l ≤ n := by
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | wei_130 | u
  all_goals first | exact le_rfl | exact hn

end chain

section constants
private theorem growth_term_nonneg (k s j : ℕ) : 0 ≤ tot_100 k s j := by
  unfold tot_100 centralizer_commute_image assemble_modular_levels
  split_ifs
  · exact le_rfl
  · positivity

theorem assemble_modular_levels_nonneg (k : ℕ) : 0 ≤ assemble_modular_levels k := by
  unfold assemble_modular_levels; positivity

theorem place_factor_le {k s : ℕ} (hθ : 0 < period_point_functional k s) (j : ℕ) : period_point_functional k s ≤ degree_weight_2 k s j := by
  unfold degree_weight_2
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem real_place_factor_le (k s j : ℕ) : period_point_functional k s ≤ polynomial_weight k s j := by
  unfold polynomial_weight
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => growth_term_nonneg k s i))
  unfold centralizer_commute_image; positivity

theorem degree_weight_mono {k s i j : ℕ} (hij : i ≤ j) : degree_weight_3 k s i ≤ degree_weight_3 k s j := by
  unfold degree_weight_3
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (growth_term_nonneg k s 1) (assemble_modular_levels_nonneg k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * assemble_modular_levels k) := div_nonneg (sq_nonneg _) (by have := assemble_modular_levels_nonneg k; positivity)
  linarith

private theorem polynomial_size_pos (k : ℕ) : (0 : ℝ) < constantSizeC_1 k := by
  unfold constantSizeC_1; positivity
end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem valuation_test_family_of_pos (hs : 0 < s) : valuation_test_family (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [valuation_test_family, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | wei_130 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := wei_130.1.isLt; simp only; omega)
  · trivial


theorem card_relation_term_le_2 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (RelationTerm (summand_degree ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : RelationTerm (summand_degree ι κ φ n s) ≃ Σ l, Fin (summand_degree ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, summand_degree, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem padic_height_parameter_bound {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N := by
    rw [mem_weighted_submodule_iff_support]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [finrank_adjoin_le_card_of_galois_labels] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem mem_weight_filtration_of_mem {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : Pol_101 K dep} (hR : R ∈ weight_filtration p dep K 1 (θ * N)) :
    R ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (μ * N) ∧ R ∈ weight_filtration_1 p dep K 1 (μ * N) := by
  have h_le_8814 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_iff_support_weight_le]
    intro a ha
    have h1 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
      adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
    linarith [(mem_weighted_submodule_iff_support.1 hR) a ha]
  · rw [mem_iff_support_weight_le]
    intro a ha
    linarith [(mem_weighted_submodule_iff_support.1 hR) a ha]
end count

section domain_vector_comparison
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem integer_constraint_congruent (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ)
    (hc : congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ valuation_test_family κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ summand_degree ι κ φ n s l] := by
  intro l hl
  have key : integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl i)) l = integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [valuation_test_family, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [integer_constraint_entry, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (prime_family_index_le hn l)) h

theorem polynomial_elimination_uniformity_holds : polynomial_elimination_uniformity := by
  intro h1 h_loc_7839 h1f h2 h_loc_102 hlo_156 h_loc_5274 ι κ φ _ _ _ n s k hι hκ hφ form_nonneg_of_mem hnk hsk z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    size_le_theta_pow hcong factorial_smul_divided_power weight_difference_bound h_le_3337 h_loc_15316 F hF
  by_contra eva_108
  obtain ⟨i, hi, G, hG, hne_106⟩ := witt_coordinate_evaluation p _ τ γ _ _ s F hF eva_108
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  obtain ⟨h_loc_14248, hθ, -, h_loc_12593, -, h_le_3947, -⟩ := h_loc_5274 k s hk hsk
  have h_le_1119 : 0 < N := lt_of_lt_of_le (polynomial_size_pos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have h_loc_23611 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have h_loc_20732 := h_loc_102 ι κ φ n s k hι hκ hφ form_nonneg_of_mem hnk hsk z ρ u g τ γ x p N y' h_loc_15316 (fun c => (hρ c).1) hu hp hN size_le_theta_pow
    hcong i' (fun _ => G) (fun _ => hG)
  have exi_115 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (y' (.inr (.inl L))))
      (∏ _a : Fin (polynomial_scale_index k s (i' + 1) N), exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [integer_witt_lift_degree_bound p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hne_106
  have hE := h_loc_7839 p (summand_degree ι κ φ n s) N y' (.inr (.inl L)) (period_point_functional k s) (coordinate_lattice_pair κ n x i')
    (∏ _a : Fin (polynomial_scale_index k s (i' + 1) N), exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n G) exi_115 hθ
    (fun R hR => h_loc_20732 R
      (mem_weight_filtration_of_mem p _ (valuation_test_family (ι := ι) (φ := φ) κ i') h_le_1119.le (place_factor_le hθ _) hR).1
      (mem_weight_filtration_of_mem p _ (valuation_test_family (ι := ι) (φ := φ) κ i') h_le_1119.le (real_place_factor_le k s _) hR).2)
  have hL : (BoundedLatticePairs.atom (SevenIndexConstraint.t (.inr (.inl L)) Finset.univ (period_point_functional k s)) :
      BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))) = level_lattice_pair κ n L := by
    simp only [level_lattice_pair, L, valuation_test_family_of_pos hs]
  rw [hL] at hE
  have h_loc_6123 := hlo_156 h1 h1f h2 h_loc_5274 ι κ φ n s k hι hκ hφ form_nonneg_of_mem hnk hsk z ρ u x p N y' dp dq hρ hu hp hN size_le_theta_pow hcong
    factorial_smul_divided_power weight_difference_bound h_le_3337 i'
  have h_loc_2200 : dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i') ≤ dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n L) := by
    have hsub : valuation_test_family (ι := ι) (φ := φ) κ i' ⊆ valuation_test_family (ι := ι) (φ := φ) κ L := by
      rw [show valuation_test_family (ι := ι) (φ := φ) κ L = Finset.univ from valuation_test_family_of_pos hs]; exact Finset.subset_univ _
    have h_loc_1385 := h1f p (summand_degree ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (valuation_test_family (ι := ι) (φ := φ) κ i') (valuation_test_family (ι := ι) (φ := φ) κ L)
      (period_point_functional k s * N) (integer_constraint_congruent p form_nonneg_of_mem z ρ u y' hcong i' L h_loc_23611) hsub
    exact fun Q hQ => h_loc_1385 hQ
  have integral_finset := h1 p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n L) (level_lattice_pair κ n i') (coordinate_lattice_pair κ n x i')
  have house_zero_2 := integral_finset.2.2.2.2.1 h_loc_2200
  have h_loc_16003 := integral_finset.2.2.2.2.2.1
  have hcard := card_relation_term_le_2 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (RelationTerm (summand_degree ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_le_3947)).trans hN
  have hR := volume_lower_bound_of_card_le (p := p) (dep := summand_degree ι κ φ n s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hθ h_le_1119 hb
  have hD := padic_height_parameter_bound p (summand_degree ι κ φ n s) h_le_1119
  have hei_109 : (period_point_functional k s / 2) ^ Fintype.card (RelationTerm (summand_degree ι κ φ n s)) ≤
      (Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (weight_filtration p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (period_point_functional k s * N)) : ℝ) /
        Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_le_5931 : period_point_functional k s / 2 ≤ 1 := by linarith [real_place_factor_le k s 0]
  have ten_101 : (period_point_functional k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ≤ (period_point_functional k s / 2) ^ Fintype.card (RelationTerm (summand_degree ι κ φ n s)) :=
    pow_le_pow_of_le_one (by positivity) h_le_5931 hcard
  have h_loc_7462 : degree_weight_3 k s (i' : ℕ) / (constantSizeC_1 k : ℝ) ≤ degree_weight_3 k s s / (constantSizeC_1 k : ℝ) :=
    div_le_div_of_nonneg_right (degree_weight_mono (by simp only [i']; omega)) (polynomial_size_pos k).le
  linarith
end domain_vector_comparison

end w_arith.ConstantTuple_1
