import P.ContDiffClmApplyOfContDiff_M11904
import P.FiniteVariableFamily_M16108
import P.ExistsSymplecticActionWithShift_M15912

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.SubexponentialWeightedAction
open Matrix Module finite_scale_index finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data RationalAndLocalMatrixData FiniteVariableFamily integral_differential_tensor_lattice)

def number_field_valuation_condition_145 : Prop := ∀ ζ : ℂ, IsAlgebraic ℚ ζ → ∃ N : ℕ, 0 < N ∧ ∀ O σ, preserves_tagged_data O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ

section
variable {k : Equ_100} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ}
theorem differential_height_data_mono (h : DifferentialHeightData k P s) (a : ∀ O, Q O → P O) (e : s ≤ s') : DifferentialHeightData k Q s' := fun S hS =>
  (h S fun v wed_100 => (hS v wed_100).imp fun O c => ⟨a O c.1, c.2⟩).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))
theorem differential_height_of_cover (wt : FiniteVariableFamily) (h : DifferentialHeightData k P s) (h' : DifferentialHeightData k P' s') (a : ∀ O, Q O → P O ∨ P' O) : DifferentialHeightData k Q (s + s') := by
  have := (wt k).1 Bool Finset.univ (fun i => cond i P P') (fun i => cond i s s') Q (by rintro (_ | _) -; exacts [h', h])
    fun O _ c => (a O c).elim (fun c => ⟨true, Finset.mem_univ _, c⟩) fun c => ⟨false, Finset.mem_univ _, c⟩
  simpa using this
theorem unit_parameter_estimate {k' : Equ_100} (h : k' ≤ k) : ∃ _ : NumberField k', finrank ℚ k' ≤ finrank ℚ k :=
  have i := IntermediateField.inclusion_injective h
  have := FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap i
  ⟨NumberField.of_module_finite ℚ _, LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion h).toLinearMap) i⟩
theorem field_height_constant_nonneg : 0 ≤ field_height_constant k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
theorem exc_101 {κ : Type} [Fintype κ] (ξ : κ → k) : 0 ≤ ht ξ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
end

theorem exists_exponential_counting_parameters {r c c' W q A A' B L H d n t : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (c0 : 0 ≤ c) (h_loc_2249 : 0 ≤ c') (bracket_quadratic_form_le : 1 ≤ q) (A1 : 1 ≤ A) (constantZero_1 : 0 ≤ B)
    (h_loc_19327 : 0 ≤ L) (t0 : 0 ≤ t) (d1 : 1 ≤ d) (n0 : 0 ≤ n) (w : 2 * r * c + 2 + c' + n ≤ W) (hA : W * q ^ 3 * A ≤ A')
    (ht : t = r * H / A' + B) (h : H ≤ c * (L + (c' + 1) * (d * q) ^ 2 + q * t)) :
    q ^ 3 * t + n ≤ L / A + W * q ^ 3 * (d ^ 2 + B) := by
  have rc : 0 ≤ r * c := mul_nonneg tendsto_inv_pow_at_top_zero c0
  have definable_formula_exists_arrays : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ bracket_quadratic_form_le (by omega)
  have eva_104 : q ≤ q ^ 3 := le_self_pow₀ bracket_quadratic_form_le (by omega)
  have d2 : 1 ≤ d ^ 2 := one_le_pow₀ d1
  have add_le_pow_add_succ : q ^ 3 ≤ q ^ 3 * A := le_mul_of_one_le_right (by positivity) A1
  have a0 : 0 < A' := lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)) hA
  obtain ⟨e, he⟩ : ∃ e, e = r * c / A' := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ div_nonneg rc a0.le
  have e1 : 2 * e * (q ^ 3 * A) ≤ 1 := by
    rw [he, show 2 * (r * c / A') * (q ^ 3 * A) = 2 * r * c * (q ^ 3 * A) / A' by ring, div_le_one a0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((mul_assoc W _ _).ge.trans hA)
  obtain ⟨F, hF⟩ : ∃ F, F = (c' + 1) * (d * q) ^ 2 := ⟨_, rfl⟩
  have fixed_subfield : 0 ≤ F := by rw [hF]; positivity
  have constraint_indicator_product : F ≤ (c' + 1) * (q ^ 3 * d ^ 2) := by
    rw [hF, mul_pow, mul_comm (d ^ 2)]; gcongr
  rw [← hF] at h
  have h1 : t ≤ e * (L + F + q * t) + B := by
    refine ht.trans_le (add_le_add ?_ le_rfl)
    rw [he, div_mul_eq_mul_div, mul_assoc]; gcongr
  have e2 : 2 * e * q ≤ 1 := (mul_le_mul_of_nonneg_left (eva_104.trans add_le_pow_add_succ) (by positivity)).trans e1
  have spe_100 : 2 * e * q ^ 3 ≤ 1 := (mul_le_mul_of_nonneg_left add_le_pow_add_succ (by positivity)).trans e1
  have h2 : t ≤ 2 * e * (L + F) + 2 * B := by nlinarith [mul_le_mul_of_nonneg_right e2 t0]
  have h3 : 2 * e * q ^ 3 * L ≤ L / A := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_right e1 h_loc_19327]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q ^ 3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right spe_100 fixed_subfield
  have g : 1 ≤ q ^ 3 * d ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) d2
  have abv_100 := mul_le_mul_of_nonneg_right (show c' + 1 + n ≤ W by linarith) (show 0 ≤ q ^ 3 * d ^ 2 by positivity)
  have h7 := mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith) (show 0 ≤ q ^ 3 * B by positivity)
  nlinarith [mul_le_mul_of_nonneg_left g n0]

theorem valuation_specialization (wt : FiniteVariableFamily) (h0 : integral_differential_tensor_lattice) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (un : number_field_valuation_condition_145) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (m0 : integer_exponent_data) (hK : K) (first_factor_relation_of_product : polynomial_analyticity_condition_1) (differential_system_pairing : field_height_constant_le_finrank_sq_add_sum) {S : DerivationEmbeddingInvariance}
    (sz : even_theta_relations_condition_6 S) (D : IsHypersurfacePresentation) : ∃ W : ℕ, ∀ y y' x (k₀ k : Equ_100) [NumberField k₀] [NumberField k] b (Q : Finset (complex_coordinate_condition D.n ℝ))
      (A A' B q : ℝ), (S.C D).GeneratedFunctionAlgebra k₀ y → k₀ ≤ k → (S.C D).GeneratedFunctionAlgebra k y' → D.ultrafilter_bounded b x → y ∈ D.analytic_sequence_of_auxiliary_hypotheses b x →
      (∀ σ u, (S.C D).GaloisLevelCompatibility σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).GaloisLevelCompatibility σ x x' v) →
      (∀ x' (k : Equ_100) [NumberField k] ξ, equivariant_coordinate_condition_1 (S.C D) x k ξ → (S.C D).GeneratedFunctionAlgebra k x' → DifferentialHeightData k (fun O => H.CoprimeTripleSequence (S.C D) x O ∨
        (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 x)) (definable_coordinate_bounds ((S.C D).θ 3 x')) O ∧ x' ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses b x) ∨
        DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y'))) (field_height_constant k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  obtain ⟨c₂, sz⟩ := sz D
  obtain ⟨c₃, differential_system_pairing⟩ := differential_system_pairing
  have valuation_specialization_of_integral_generator := @completion_limit_of_lie_relations D
  set C := S.C D with hC
  obtain ⟨AnalyticParametrization, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨N, is_compatible_lie_extension, un⟩ := un _ hζ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := by rw [hr]; positivity
  refine ⟨⌈2 * r * |c₂| + 2 + |c₃| + Real.log N⌉₊, fun y y' x k₀ k _ _ b Q A A' B q i₀ transfer_of_algebraic_independent_images i' exists_nonarchimedean_product_approximation hy hQ inv_product_pos_and_le_inv_mul_pow A1 exists_preimage_of_mem_degree_zero constantZero_1 hq hA => ?_⟩
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := exists_nonarchimedean_product_approximation.1.1
  let ρ := fun z => definable_coordinate_bounds (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := sum_abs_log_finite_places_le m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, theta_coordinates_galois_equivariant h m'⟩
  have period_function_space : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have extend_with_witnesses : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((period_function_space σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ extend_with_witnesses
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, pri_104⟩ := unit_parameter_estimate (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : Equ_100) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.GeneratedFunctionAlgebra E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg tendsto_inv_pow_at_top_zero (exc_101 _)) exists_preimage_of_mem_degree_zero) constantZero_1
  have R : ∀ (E : Equ_100) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      DifferentialHeightData E (fun O => H.CoprimeTripleSequence C x O ∨ matrix_subspace_map_condition (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine differential_height_data_mono (inv_product_pos_and_le_inv_mul_pow z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((theta_eq_iff_mem_orbit hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (AnalyticParametrization.model.ne x hx) fun _ => rfl).2.trans ?_) exists_preimage_of_mem_degree_zero) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (AnalyticParametrization.model.ne x hx) fun _ => rfl).1 tendsto_inv_pow_at_top_zero
  have cartier_operator_of_perfect_field : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast pri_104.trans d₁) (mul_le_mul (Nat.cast_le.2 (unit_parameter_estimate transfer_of_algebraic_independent_images).2) ((le_add_of_nonneg_right zero_le_one).trans cartier_operator_of_perfect_field)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := differential_system_pairing k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ RationalAndLocalMatrixData k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ extend_with_witnesses σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := period_function_space σ a
    rw [← e] at h ne ⊢
    exact differential_height_data_mono (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (differential_height_data_mono (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have spe_100 : ht ξ ≤ |c₂| * (field_height_constant k₀ + (|c₃| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg field_height_constant_nonneg t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self c₃) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ RationalAndLocalMatrixData k₀ (ρ x) \ {ρ x}))) le_rfl).trans cartier_operator_of_perfect_field) t0
    linarith
  let Adj_101 : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, eq_zero_of_forall_lie_eq_zero, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, Adj_101 σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, Adj_101 σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨map_zeta_ratio_inv_action, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (map_zeta_ratio_inv_action.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have finite_prime_condition_of_max_valuation_diff := (wt k).1 _ (T.filter fun η => ∃ σ, Adj_101 σ ∧ η = fun i => σ (ρ x i)) (fun η => matrix_subspace_map_condition (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, preserves_tagged_data O σ ∧ Adj_101 σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := theta_coordinates_galois_equivariant s.1 m
      obtain ⟨E, _, l, deriv_adjoint_exponential, analytic_condition_on_extension⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨extend_with_witnesses τ fun a ha => h a (transfer_of_algebraic_independent_images ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (deriv_adjoint_exponential.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le eq_zero_of_forall_lie_eq_zero)))))) (differential_height_data_mono (R E (transfer_of_algebraic_independent_images.trans l)
          (fun i => analytic_condition_on_extension (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => analytic_condition_on_extension (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := sum_abs_log_finite_places_le m0 s.1 hx hx (o.symm.trans e)
      exact valuation_specialization_of_integral_generator exists_alg_equiv_of_fixed_values m0 hK first_factor_relation_of_product exists_nonarchimedean_product_approximation hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine differential_height_data_mono (differential_height_of_cover wt finite_prime_condition_of_max_valuation_diff ((wt k).2.1 N is_compatible_lie_extension) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (exists_exponential_counting_parameters tendsto_inv_pow_at_top_zero (abs_nonneg _) (abs_nonneg _) (by linarith) A1 constantZero_1 field_height_constant_nonneg t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) (Nat.le_ceil _) hA ht' spe_100))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans eq_zero_of_forall_lie_eq_zero)).trans_eq (by ring)
end ArithmeticMatrix.SubexponentialWeightedAction
