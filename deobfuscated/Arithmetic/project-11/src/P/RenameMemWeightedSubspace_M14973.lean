import P.HomCongruenceOfTraceNondegenerate_M06896
import P.CartierImageCondition_M63012
import P.OptionalVariableCoefficientFormula_M00642

open MvPolynomial
noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith Ari_102.Pri_101.PolynomialElimination_2
open w_arith.MultivariatePolynomialCoefficients (polynomial_rank_bound)

private theorem four_mul_le_sum_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem polynomial_rank_le_power_growth {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    polynomial_rank_bound (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ power_growth_bound a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have uniform_intermediate_valuation_condition_1 : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have height_bound_prod : polynomial_rank_bound (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold polynomial_rank_bound
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have log_height_add_le_of_finrank_le : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have abv_100 : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h_loc_9582 : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := h_loc_9582.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := abv_100
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have h_loc_102 := four_mul_le_sum_sq (s + 1) m
    have hlo_156 : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h_loc_5274 : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc polynomial_rank_bound (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ = power_growth_bound a k := by rw [hA]; rfl

private theorem majorant_le_ninth_iterate {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : G b ≤ G^[9] b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : power_growth_bound a x ≤ G x := hG.2 x
    unfold power_growth_bound at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 8 (G b)

private theorem rename_mem_weighted_subspace {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : IntegralPolynomialModel.polynomial_coordinate_index K n σ} (hA : A ∈ weighted_polynomial_subspace
        p _ K 1 γ) :
    rename (PolynomialDegreeBounds_1.map_relation_term_1 n e) A ∈ weighted_polynomial_subspace p _ K 1 γ := by
  refine mem_weighted_polynomial_subspace_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialDegreeBounds_1.exists_support_preimage_of_rename he hb
  rw [PolynomialDegreeBounds_1.relation_term_reindex, Pi.one_comp]
  exact mem_weighted_polynomial_subspace_iff.1 hA a ha

private theorem torus_approx_mem_threshold_ideal {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : IntegralPolynomialModel.polynomial_coordinate_index K n σ} (hR : R ∈
        polynomial_threshold_ideal p c A) :
    IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e R ∈ polynomial_threshold_ideal p c (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e A) := by
  have hle : polynomial_threshold_ideal p c A ≤ (polynomial_threshold_ideal p c (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e A)).comap (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n
      e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PolynomialDegreeBounds_1.torus_approximation_reindex p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [PolynomialDegreeBounds_1.relation_term_reindex, Pi.one_comp]
    exact hI
  exact hle hR

theorem natural_parameter_bound : natural_growth_condition_1 := by
  intro clear elim a G G' exists_square_parameter_configuration s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := polynomial_rank_bound (s + 1) m ((m + 1) * k + 1) with h_loc_12486
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (polynomial_rank_le_power_growth hsn).trans
      ((exists_square_parameter_configuration.1.2 k).trans ((majorant_le_ninth_iterate exists_square_parameter_configuration.1 k).trans (exists_square_parameter_configuration.2 k))),
    fun p _ hp K _ _ _ Q h_ne_zero_368 h_mem_811 => ?_⟩
  classical
  obtain ⟨Qs, h_arg_6595, nonvanishing_on_closed_ball_of_frequently⟩ := clear p K (Fin s) (m + 1) k Q hn h_mem_811
  have h_loc_22762 : ev K _ (PolynomialDifferential_3.extend_coordinates_one p K s (m + 1)) Qs = Q := by
    have h1 := nonvanishing_on_closed_ball_of_frequently (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) (Fin s)) 1 (exists_universal_support_polynomial p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, eval_elimination_coordinate] at h1
    exact h1
  have h_ne_zero_758 : Qs ≠ 0 := fun h => h_ne_zero_368 (by rw [← h_loc_22762, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have lie_bracket_eq_zero_of_ne : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have hlo_120 :
      IntegralPolynomialModel.torus_approximation_of_linear_maps p K (m + 1) (finSuccEquiv s) (IntegralPolynomialModel.torus_approximation_of_linear_maps p K (m + 1) (finSuccEquiv
          s).symm Qs) = Qs := by
    rw [PolynomialDegreeBounds_1.model_map_eq_rename, PolynomialDegreeBounds_1.model_map_eq_rename, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [PolynomialDegreeBounds_1.map_relation_term_1]) rfl)
  have h_loc_24509 : IntegralPolynomialModel.torus_approximation_of_linear_maps p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    h_ne_zero_758 (by rw [← hlo_120, h0, map_zero])
  have h_mem_1016 : IntegralPolynomialModel.torus_approximation_of_linear_maps p K (m + 1) (finSuccEquiv s).symm Qs ∈ weighted_polynomial_subspace p _ K 1 (((m + 1) * k :
      ℕ) : ℝ) := by
    rw [PolynomialDegreeBounds_1.model_map_eq_rename]
    exact rename_mem_weighted_subspace he h_arg_6595
  obtain ⟨h', δ, h_loc_1622, h_loc_7379, h_loc_10344, h_arg_11192⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (IntegralPolynomialModel.torus_approximation_of_linear_maps p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) h_loc_24509 h_mem_1016 (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with h_arg_10915
  have log_height_linear_family : h ≠ 0 := fun h0 =>
    h_loc_1622 ((rename_injective _ lie_bracket_eq_zero_of_ne).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := h_loc_7379.rename_isHomogeneous
  have h_loc_11879 : disjoint_average_norm_dist_bounds p (fun _ : Option (Fin s) => m + 1) K h ∈
      polynomial_threshold_ideal p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := torus_approx_mem_threshold_ideal (p := p) (K := K) (n := m + 1) lie_bracket_eq_zero_of_ne h_arg_11192
    rw [hlo_120, PolynomialDegreeBounds_1.rename_disjoint_average] at h1
    convert h1 using 2
    push_cast
    ring
  have hlo_136 := exists_filtered_derivative_representation h_arg_6595 (homogeneous_transform_mem (fun _ => hn) hhom) h_loc_11879
  obtain ⟨IndependentResidueFamily, hG⟩ : ∃ IndependentResidueFamily : Set (IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) (Fin s)), IndependentResidueFamily = {x | ∃ J : Mat_100
      fun _ : Fin s => m + 1,
      finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : Mat_100 fun _ : Option (Fin s) => m + 1, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ weight_filtration_1 p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (PolynomialDifferential_3.extend_coordinates_one p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K
          IndependentResidueFamily := by
    intro I hI A hA
    have hw := PolynomialDifferential_3.multi_index_weight_le (p := p) hn hI
    obtain ⟨t, cf, parabolic_lie_automorphism_exp_of_nilpotent_ad, hcf⟩ := PolynomialDifferential_3.witt_coordinate_evaluation_relation (k := k) nonvanishing_on_closed_ball_of_frequently I
    rw [map_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_loc_7048 : cf J = 0
    · rw [h_loc_7048, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J h_loc_7048
    have hA' : A ∈ weight_filtration_1 p _ K 1 (κ : ℝ) :=
      mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hA a ha).trans (by exact_mod_cast h_loc_10344)
    have h1 : cf J ∈ weight_filtration_1 p _ K 1 ((c : ℕ) : ℝ) := PolynomialDifferential_3.mem_weight_filtration_of_le_1 hn hcF
        (hJI.trans hw)
    have h2 := mul_mem_weight_filtration_add_2 h1 (PolynomialDifferential_3.extend_coordinates_preserves_filtration hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (PolynomialDifferential_3.rank_le_of_weight_bound hn (hJI.trans hw)).trans
        (by exact_mod_cast hc0),
      cf J * ev K _ (PolynomialDifferential_3.extend_coordinates_one p K s (m + 1)) A,
      mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (PolynomialDifferential_3.extend_coordinates_one p K s (m + 1)) (disjoint_average_norm_dist_bounds p
      (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K IndependentResidueFamily := by
    refine (Submodule.span_le
      (p := (Submodule.span K IndependentResidueFamily).comap (ev K _ (PolynomialDifferential_3.extend_coordinates_one p K s (m +
          1))).toLinearMap)).2 ?_ hlo_136
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [PolynomialDifferential_3.atlas_endomorphism_preserves_norm_bound hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : Mat_100 fun _ : Fin s => m + 1, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J blo_104 A hA hgA using hg
  refine ⟨r, J,
      fun i => f i • A i, PolynomialDifferential_3.atlas_endomorphism K s h,
          PolynomialDifferential_3.atlas_endomorphism_ne_zero hhom log_height_linear_family,
    (PolynomialDifferential_3.atlas_endomorphism_total_degree_le hhom).trans (h_loc_10344.trans (Nat.le_add_right _ _)),
        ?_,
    fun i => ⟨blo_104 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
