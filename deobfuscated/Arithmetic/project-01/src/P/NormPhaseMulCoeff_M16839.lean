import P.SystemLabelCondition_M05691
import P.NormPhaseMulCoeff_M43923

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

variable {g M : ℕ}

private theorem finite_and_card_le (hM : M ≠ 0) (p : CharacteristicPhaseAction g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.phase_pow_eq_one b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| CharacteristicPhaseAction.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (FiniteRelationWitnesses (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_phase_mul_coeff (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b : FiniteRelationWitnesses (Fin g) M) :
    ‖s.phase b * complex_relation_coefficient (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.phase_pow_eq_one b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (relation_factor_pow_eq_one _) (by positivity), one_mul]

private theorem automorphic_norm_eq (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω)
    (b : FiniteRelationWitnesses (Fin g) M) : ‖s.null Ω b‖ = ‖EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate (s.map b))‖ := by
  rw [CharacteristicPhaseAction.null, theta_value_factorization h.1, ← mul_assoc, norm_mul, norm_phase_mul_coeff hM, one_mul]

private theorem theta_null_norm_lower_bound (hM : M ≠ 0) (hL : matrix_dimension_bound_1 g ≤ M) (s : CharacteristicPhaseAction g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Med_100 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.exists_theta_norm_ge_half_1 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (automorphic_norm_eq hM _ h.exi_130 a).symm).trans (norm_le_pi_norm _ a)

private theorem torsion_phase_scale_comparison {s t : CharacteristicPhaseAction g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.PrescribedLocalFactors Ω W)
    (ht : t.PrescribedLocalFactors Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem exists_periodic_cone_chart (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (Der_100 g M) S (polynomial_size_bound_of_two_parameters g M)) (o : S), X.domain = {ξ | Adj_101 (exists_pos_period_on M ξ)} ∧
      X.domain.Nonempty ∧ X.con_100 = residue_function_set g M ∧ X.admissible_index_map id ∧ (∀ χ, relation_map_condition χ → X.system_label_condition χ) ∧
      (∀ ξ, X.value o ξ = theta_value_at_level M (exists_pos_period_on M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : Der_100 g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := finite_and_card_le (g := g) hM CharacteristicPhaseAction.torsion_phase_transformation
  let := Fintype.ofFinite {s : CharacteristicPhaseAction g M // s.torsion_phase_transformation}
  have local_pair_relation : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (Der_100 g M) {s : CharacteristicPhaseAction g M // s.torsion_phase_transformation} (polynomial_size_bound_of_two_parameters g M) :=
    { domain := {ξ | Adj_101 (exists_pos_period_on M ξ)}
      reduced := {ξ | Med_100 (exists_pos_period_on M ξ)}
      value := fun s ξ => s.1.null (exists_pos_period_on M ξ)
      pos := by unfold polynomial_size_bound_of_two_parameters; positivity
      card_sym_square_le := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      finite_and_card_torsion_phase_le := by
        rw [← Nat.card_eq_fintype_card, polynomial_size_bound_of_two_parameters]
        omega
      isOpen := is_open_period_locus
      isPreconnected := preconnected_period_domain
      differential_identity := fun ξ hξ => Med_100.exi_130 hξ
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => orbit_approximation_add hξ ht
      exists_bound_on_forms := fun s b => by
        refine ((((finite_matrix_estimate_holds g M (s.1.map b) none).mul_mem_add_filtration (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, relation_factor_pow_eq_one (s.1.map b)⟩)).mul_mem_add_filtration (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.phase_pow_eq_one b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by nlinarith))
        rw [CharacteristicPhaseAction.null, theta_value_factorization hξ.1, glued_value_none hξ.1, Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.1
        exact ⟨coordinate_values, k₁, torsion_phase_scale_comparison h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := integral_scaling_avoid_primes h₁
        obtain ⟨t, k₃, k₄⟩ := exists_characteristic_phase_action hM h₂ h₁ k₂
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.symm
        exact ⟨⟨t, k₃⟩, coordinate_values, k₁, torsion_phase_scale_comparison h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((reduced_period_matrix_domain g).reciprocal_radius_condition _ hξ).shift (by simpa using local_pair_relation) (B := polynomial_size_bound_of_two_parameters g M)
          (by rw [polynomial_size_bound_of_two_parameters]; omega) ht
        have k := matrix_tolerance_condition.exists_combined_theta_data (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [automorphic_norm_eq hM _ k, ← period_entry_none k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ polynomial_size_bound_of_two_parameters g M :=
          Nat.cast_le.2 (by rw [polynomial_size_bound_of_two_parameters]; omega)
        push_cast at e
        refine (norm_period_matrix_entry_le local_pair_relation im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (theta_null_norm_lower_bound hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := CharacteristicPhaseAction.gram_form_eq_divergence_pow (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : Adj_101 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := exists_period_of_symmetric hM h.1
    exact ⟨ξ, show Adj_101 (exists_pos_period_on M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := exists_period_of_symmetric hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine eq_zero_of_period_zero hM (Med_100.period_variation_of_differentiability hξ hL (period_matrix_is_symm v) (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * complex_relation_coefficient (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_phase_mul_coeff hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * complex_relation_coefficient (s.1.map a))⁻¹
    simp only [X, id, CharacteristicPhaseAction.null, theta_value_factorization (period_matrix_is_symm _), ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [period_map_affine] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, compact_preimage_period_matrix hM (is_compact_bounded_period_matrices g (C / (δ * (1 / 2)) / ρ)), fun ξ hξ => hξ.1.exi_130,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (theta_null_norm_lower_bound hM hL s.1 hξ.1)), fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.perturbed_intersection_bound χ hχ (torsion_card_le_degree_pow 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (theta_null_norm_lower_bound hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((automorphic_norm_eq hM _ (Med_100.exi_130 hξ) _).trans_le (Med_100.period_exponential_decay hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * period_matrix_bound (exists_pos_period_on M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e => ?_) _).symm⟩
    simpa [e] using norm_phase_mul_coeff hM s.1 j

end NumberFieldEmbeddings_1
