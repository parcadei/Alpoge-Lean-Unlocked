import P.AffineRelationSystem_M29571

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound.PolynomialSubstitution_8
open Matrix Complex SiegelGeometry is_admissible_matrix Filter Topology
open MvPolynomial (aeval X rename)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images Le)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 InvolutionPreservingRepresentation tendsto_padic_of_pow_dvd_sub deriv_div_sub_of_eigenvectors)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open differentiable_function_integral_estimate.H (block_mem_lie_algebra_iff)

theorem integral_model_reindex {γ γ' ν ν' : Type} [Fintype ν] [Fintype ν'] {Y Y' : ℕ} {κ : γ → ℂ} {κ' : γ' → ℂ} {x v : ν' → ℂ}
    (h : PowerSeriesIntegralModel Y' κ' x v) (l : Y ≤ Y') (hκ : ∀ i, ∃ j, κ' j = κ i) (e : ν → ν') : PowerSeriesIntegralModel Y κ (x ∘ e) (v ∘ e) := by
  obtain ⟨y, a1, a2, a3, le_one_sub_inv_mul⟩ := h
  choose b hb using hκ
  have k : ∀ w : ν' → ℂ, Sum.elim κ' w ∘ Sum.map b e = Sum.elim κ (w ∘ e) := fun w => by
    rw [Sum.elim_comp_map, show κ' ∘ b = κ from funext hb]
  refine ⟨fun s => y s ∘ e, analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 a1 (e i), congrArg (· ∘ e) a2,
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 a3 (e i), fun f s h0 => ?_⟩
  simpa only [MvPolynomial.aeval_rename, k] using
    le_one_sub_inv_mul _ (zero_free_polydisc_rename (s.mono l) (Sum.map b e)) (by rwa [MvPolynomial.aeval_rename, k])

variable {ι κ : Type} [Fintype ι] {Y : ℕ}
theorem coordinate_vector_mem_span {k : Equ_100} {z v : ι → k} (h : v ∈ bounded_evaluation_submodule Y z) : block_mem_lie_algebra_iff v ∈ bounded_evaluation_submodule Y (block_mem_lie_algebra_iff z) := fun f s h0 =>
  (map_monic_division (algebraMap k ℂ) f).2.symm.trans ((congrArg _ (h f s ((algebraMap k ℂ).injective
    ((map_monic_division (v := v) (algebraMap k ℂ) f).1.trans (h0.trans (map_zero _).symm))))).trans (map_zero _))

variable {z v : ι → ℂ}
theorem ideal_power_count_le {j : ι} (h : z j ≠ 0) (a : ℕ) : exists_monic_division_degree_bound z v (X j ^ a) = z j ^ a * (a * ((z j)⁻¹ * v j)) := by
  induction a with
  | zero => simpa using coefficient_derivative_c (z := z) (v := v) 1
  | succ a ih =>
    rw [pow_succ, deriv_mul_eventually, ih, coordinate_vanishes_on_variable, map_pow, MvPolynomial.aeval_X]
    push_cast; field_simp; ring
theorem derivative_monomial_product (s : Finset κ) {m : κ → ι} (h : ∀ i, z (m i) ≠ 0) (a : κ → ℕ) :
    exists_monic_division_degree_bound z v (∏ i ∈ s, X (m i) ^ a i) = (∏ i ∈ s, z (m i) ^ a i) * ∑ i ∈ s, a i * ((z (m i))⁻¹ * v (m i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using coefficient_derivative_c (z := z) (v := v) 1
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, deriv_mul_eventually, ih, ideal_power_count_le (h i), map_pow, map_prod, MvPolynomial.aeval_X]
    ring
omit [Fintype ι] in
theorem zero_free_polydisc_monomial_1 (s : Finset κ) (m : κ → ι) (a : κ → ℕ) : ClosedProjectiveEmbedding (∏ i ∈ s, X (m i) ^ a i) (∑ i ∈ s, a i) 1 := by
  induction s using Finset.cons_induction with
  | empty => exact ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (((ClosedProjectiveEmbedding.X _).pow _).mul ih).mono (by simp) (by simp)

theorem log_deriv_sum_eq_zero_of_prod_eq_one [Fintype κ] (h : v ∈ bounded_evaluation_submodule Y z) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (hn : ∀ i, (n i).natAbs ≤ N)
    (l : Fintype.card κ * N + 1 ≤ Y) (h0 : ∀ i, z (m i) ≠ 0) (e : ∏ i, z (m i) ^ n i = 1) :
    ∑ i, n i * ((z (m i))⁻¹ * v (m i)) = 0 := by
  have p : ∀ a : κ → ℕ, (∀ i, a i ≤ N) → ClosedProjectiveEmbedding (∏ i, X (m i) ^ a i) Y 1 := fun a ha => (zero_free_polydisc_monomial_1 _ m a).mono
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ha i).trans (Nat.le_of_succ_le l)) le_rfl
  have q : ∏ i, z (m i) ^ (n i).toNat = ∏ i, z (m i) ^ (-n i).toNat := by
    rw [← one_mul (∏ i, z (m i) ^ (-n i).toNat), ← e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h0 i)]; congr 1; omega
  have := h _ (((p (fun i => (n i).toNat) fun i => by have := hn i; omega).fg_adjoin_and_is_transcendence_basis
    (p (fun i => (-n i).toNat) fun i => by have := hn i; omega)).mono le_rfl
      (one_add_one_eq_two.le.trans (le_self_pow₀ one_le_two (by omega))))
    (by simp only [map_sub, map_prod, map_pow, MvPolynomial.aeval_X, q, sub_self])
  rw [homogeneous_derivative_sub_smul, derivative_monomial_product _ h0, derivative_monomial_product _ h0, q, ← mul_sub, ← Finset.sum_sub_distrib] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  rw [← sub_mul]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg (n i)).symm
theorem bounded_monomial_relation [Fintype κ] (h : v ∈ bounded_evaluation_submodule Y z) (j : ι) (a : ℤ) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (ha : a.natAbs ≤ N)
    (hn : ∀ i, (n i).natAbs ≤ N) (l : (Fintype.card κ + 1) * N + 1 ≤ Y) (hj : z j ≠ 0) (h0 : ∀ i, z (m i) ≠ 0)
    (e : z j ^ a = ∏ i, z (m i) ^ n i) : a * ((z j)⁻¹ * v j) = ∑ i, n i * ((z (m i))⁻¹ * v (m i)) := by
  have := log_deriv_sum_eq_zero_of_prod_eq_one h (fun o : Option κ => o.elim j m) (fun o => o.elim (-a) n) (N := N)
    (Option.forall.2 ⟨(Int.natAbs_neg a).le.trans ha, hn⟩) (by rwa [Fintype.card_option]) (Option.forall.2 ⟨hj, h0⟩) (by
      simp only [Fintype.prod_option, Option.elim, ← e, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero a hj)])
  simp only [Fintype.sum_option, Option.elim, Int.cast_neg] at this
  linear_combination -this

theorem prod_zpow_eq_zpow_sum {x : ℂ} (h : x ≠ 0) (s : Finset κ) (e : κ → ℤ) : x ^ ∑ i ∈ s, e i = ∏ i ∈ s, x ^ e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ h, ih]

variable {g r M : ℕ}
theorem normalized_evaluation_eq_div {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {c₀ c₁ : FiniteRelationWitnesses g M} {z : Fin g → ℂ} (w : Fin g → ℂ) (h0 : tendsto_padic_of_pow_dvd_sub M τ c₀ z ≠ 0)
    (h1 : tendsto_padic_of_pow_dvd_sub M τ c₁ z ≠ 0) (e : FiniteRelationWitnesses g M) :
    deriv_div_sub_of_eigenvectors M τ c₀ z w e = tendsto_padic_of_pow_dvd_sub M τ e z / tendsto_padic_of_pow_dvd_sub M τ c₁ z * deriv_div_sub_of_eigenvectors M τ c₀ z w c₁ + tendsto_padic_of_pow_dvd_sub M τ c₁ z / tendsto_padic_of_pow_dvd_sub M τ c₀ z * deriv_div_sub_of_eigenvectors M τ c₁ z w e := by
  have k : ∀ c e : FiniteRelationWitnesses g M, tendsto_padic_of_pow_dvd_sub M τ c z ≠ 0 → deriv_div_sub_of_eigenvectors M τ c z w e = (deriv (fun s : ℂ => tendsto_padic_of_pow_dvd_sub M τ e (z + s • w)) 0 * tendsto_padic_of_pow_dvd_sub M τ c z -
      tendsto_padic_of_pow_dvd_sub M τ e z * deriv (fun s : ℂ => tendsto_padic_of_pow_dvd_sub M τ c (z + s • w)) 0) / tendsto_padic_of_pow_dvd_sub M τ c z ^ 2 := fun c e hc => by
    have := ((differentiable_affine_line_1 h e z w 0).hasDerivAt.fun_div (differentiable_affine_line_1 h c z w 0).hasDerivAt (by rwa [zero_smul, add_zero])).deriv
    rwa [zero_smul, add_zero] at this
  rw [k _ _ h0, k _ _ h0, k _ _ h1]
  field_simp
  ring
theorem binary_coordinate_estimate {Δ : WittCoordinateLift (g + r)} {S : WittCoordinateLift r} (h : Δ.IsSymm) (h0 : local_component_lifting Δ = 0) (hS : S.IsSymm) :
    (Δ + idempotent_glue_mul g S).IsSymm ∧ local_component_lifting (Δ + idempotent_glue_mul g S) = 0 ∧ ∀ o, nonpos_of_binary_coordinates (Δ + idempotent_glue_mul g S) o = nonpos_of_binary_coordinates Δ o ∧
      coordinate_weight_eq_one (Δ + idempotent_glue_mul g S) o = coordinate_weight_eq_one Δ o + eventually_bounded_family_relation_of_mem_adjoin S o := by
  have a2 : adjoint_conjugate_bracket_coordinates (Δ + idempotent_glue_mul g S) = adjoint_conjugate_bracket_coordinates Δ := by ext i j; simp [adjoint_conjugate_bracket_coordinates, idempotent_glue_mul]
  have a3 : (Δ + idempotent_glue_mul g S).submatrix (Fin.natAdd g) (Fin.natAdd g) = Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + S := by
    ext i j; simp [idempotent_glue_mul]
  refine ⟨h.add ((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _), ?_, fun o => ⟨by rw [nonpos_of_binary_coordinates, a2, nonpos_of_binary_coordinates], ?_⟩⟩
  · rw [← h0]; ext i j; simp [local_component_lifting, idempotent_glue_mul]
  · simp only [coordinate_weight_eq_one, a3, eventually_bounded_family_relation_of_mem_adjoin, add_mulVec, dotProduct_add, add_div]

theorem eval_matrix_exponential_polynomial (finite_product_locus_bound : number_field_absolute_value_condition_58) : number_field_absolute_value_condition_6 := by
  classical
  intro g r M k _ 𝒳 α γ _ _ _ D N κ ok hκ X' Y hN st v wed_100
  have hx : ∀ c j, block_mem_lie_algebra_iff D.x (c, j) = adjoin_image_eq_top_of_base_change c.1 D.e D.T j := ok.x
  obtain ⟨Δ, d1, d2, d3⟩ := ok.tan (block_mem_lie_algebra_iff v ∘ fun p => (D.c₀, .inl p)) (by
    have := integral_model_reindex (κ := fun o : Option (FiniteRelationWitnesses g M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) (tangent_minor_cross_identity M (D.c₀.1 none) (local_component_lifting D.T)))
      (finite_product_locus_bound _ _ k X' Y κ D.x st v wed_100) (hN.trans ((PolynomialMatrix_4.term_le_fibre_bound 4 X').trans st.le)) (Option.forall.2
        ⟨(hκ ⟨.inr none, rfl⟩).imp fun j e => (congrArg Subtype.val e).trans ok.ζ,
          fun c => (hκ ⟨.inr (some (0, c)), rfl⟩).imp fun j e => (congrArg Subtype.val e).trans (ok.u c)⟩)
      fun p => (D.c₀, .inl p)
    rwa [show (block_mem_lie_algebra_iff D.x ∘ fun p => (D.c₀, .inl p)) = fun p => is_admissible_matrix.co M D.T p / is_admissible_matrix.co M D.T (p.1, D.c₀.1 p.1) from
      funext fun p => hx _ _] at this)
  have valuation_bound_weighted_family : block_mem_lie_algebra_iff v ∈ bounded_evaluation_submodule (exists_ring_maps_with_nilpotent_images 4 X') (block_mem_lie_algebra_iff D.x) := coordinate_vector_mem_span (mem_coordinate_space_comp (mem_span_iff_zero_extension.1 wed_100) Sum.inr)
  have first_factor_relation_of_product : ∀ (c : ConjugatePeriodLattice M D.T) o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) ≠ 0 := fun c o =>
    left_ne_zero_of_mul (coefficient_eq_mul_exp (M := M) ok.mem.1 o _ ▸ c.2 o)
  have x1 : ∀ (c : ConjugatePeriodLattice M D.T) o b, block_mem_lie_algebra_iff D.x (c, .inl (o, b)) =
      tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) b (nonpos_of_binary_coordinates D.T o) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) := fun c o b => by
    rw [hx, adjoin_image_eq_top_of_base_change, Sum.elim_inl, coefficient_eq_mul_exp ok.mem.1, coefficient_eq_mul_exp ok.mem.1, mul_div_mul_right _ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)]
  have deformed_anticommutator : ∀ (c : ConjugatePeriodLattice M D.T) χ, block_mem_lie_algebra_iff D.x (c, .inr χ) = ∏ o, is_admissible_matrix.co M D.T (o, c.1 o) ^ D.e χ o := fun c χ => hx c _
  have cubic_parameter_bound : ∀ (c : ConjugatePeriodLattice M D.T) χ, block_mem_lie_algebra_iff D.x (c, .inr χ) ≠ 0 := fun c χ =>
    deformed_anticommutator c χ ▸ Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o)
  have is_compatible_lie_extension : 65536 ≤ N := ok.exi_138
  have h_mem_1919 : Fintype.card (analytic_index_space r) ≤ N := (Fintype.card_le_of_injective (β := α ⊕ differential_function_condition g r M 𝒳)
    (fun o => .inr (.inl (o, true, none))) fun a b e => by simpa using e).trans ((Nat.le_add_left _ _).trans ok.card)
  have sz : (N + 2) * N + 1 ≤ exists_ring_maps_with_nilpotent_images 4 X' := (Le.add (Le.mul (Le.add (Le.measure_singleton_eq_zero hN) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero hN)) Le.exists_exponential_counting_parameters : Le 4 X' _) st.exi_138
  have sz' : ∀ a ≤ N + 1, (a + 1) * N + 1 ≤ exists_ring_maps_with_nilpotent_images 4 X' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_right N (Nat.succ_le_succ h))).trans sz
  obtain ⟨n, s, b, n0, n1, power_growth_estimate_of_le_pow⟩ := ok.cons
  obtain ⟨f, hf⟩ : ∃ f : ConjugatePeriodLattice M D.T → 𝒳 → ℂ, ∀ c χ, f c χ = (block_mem_lie_algebra_iff D.x (c, .inr χ))⁻¹ * block_mem_lie_algebra_iff v (c, .inr χ) := ⟨_, fun _ _ => rfl⟩
  have A : ∀ c χ, f c χ = f D.c₀ χ + ∑ o, D.e χ o * (galois_double_theta_translate M D.T Δ (c.1 o) o 0 0 - galois_double_theta_translate M D.T Δ (D.c₀.1 o) o 0 0) := fun c χ => by
    have := bounded_monomial_relation valuation_bound_weighted_family (c, .inr χ) 1 (fun o : Option (analytic_index_space r) => o.elim (D.c₀, .inr χ) fun o => (D.c₀, .inl (o, c.1 o)))
      (fun o => o.elim 1 (D.e χ)) (N := N) (le_trans (by norm_num) is_compatible_lie_extension)
      (Option.forall.2 ⟨le_trans (by norm_num) is_compatible_lie_extension, (ok.e χ).2⟩)
      (sz' _ (Fintype.card_option.le.trans (Nat.succ_le_succ h_mem_1919))) (cubic_parameter_bound c χ)
      (Option.forall.2 ⟨cubic_parameter_bound _ χ, fun o => (x1 _ o _).trans_ne (div_ne_zero (first_factor_relation_of_product c o) (first_factor_relation_of_product _ o))⟩) (by
        rw [Fintype.prod_option]
        simp only [Option.elim_none, Option.elim_some, zpow_one, deformed_anticommutator]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun o _ => by rw [← mul_zpow, hx, adjoin_image_eq_top_of_base_change, Sum.elim_inl, mul_div_cancel₀ _ (D.c₀.2 o)])
    rw [Fintype.sum_option] at this
    simp only [Option.elim_none, Option.elim_some, Int.cast_one, one_mul, ← hf] at this
    refine this.trans (congrArg _ (Finset.sum_congr rfl fun o _ => congrArg _ ?_))
    have l := line_difference_eq_scaled_derivative ok.mem.2 (nonpos_of_binary_coordinates D.T o) (nonpos_of_binary_coordinates Δ o) (s := 0) (c₁ := D.c₀.1 o) (e := c.1 o)
      (by rw [zero_smul, add_zero]; exact first_factor_relation_of_product _ o) (by rw [zero_smul, add_zero]; exact first_factor_relation_of_product c o)
    rw [zero_smul, add_zero] at l
    rw [x1, show block_mem_lie_algebra_iff v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), galois_double_theta_translate, galois_double_theta_translate, add_sub_add_right_eq_sub]
    exact l
  have B : ∀ χ, n * f D.c₀ χ = ∑ μ ∈ s, D.e χ (some μ) * f D.c₀ (b μ) := fun χ => by
    have := bounded_monomial_relation valuation_bound_weighted_family (D.c₀, .inr χ) n (fun μ : s => (D.c₀, .inr (b μ))) (fun μ => D.e χ (some μ)) n1 (fun _ => (ok.e χ).2 _)
      (sz' _ ((Fintype.card_le_of_injective (β := analytic_index_space r) (fun μ : s => some μ.1)
        fun a b e => Subtype.ext (Option.some.inj e)).trans (h_mem_1919.trans N.le_succ))) (cubic_parameter_bound _ _) (fun _ => cubic_parameter_bound _ _) (by
        rw [Finset.prod_coe_sort s fun μ => block_mem_lie_algebra_iff D.x (D.c₀, .inr (b μ)) ^ D.e χ (some μ)]
        simp only [deformed_anticommutator, ← Finset.prod_zpow, ← _root_.zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun o _ => ?_
        rw [mul_comm, power_growth_estimate_of_le_pow, prod_zpow_eq_zpow_sum (D.c₀.2 o)]
        exact Finset.prod_congr rfl fun μ _ => by rw [mul_comm])
    simp only [← hf] at this
    exact this.trans (Finset.sum_coe_sort s fun μ => (D.e χ (some μ) : ℂ) * f D.c₀ (b μ))
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝒳 → ℂ, ∀ χ, φ χ = f D.c₀ χ - ∑ o, D.e χ o * galois_double_theta_translate M D.T Δ (D.c₀.1 o) o 0 0 := ⟨_, fun _ => rfl⟩
  have C : ∀ χ, n * φ χ = ∑ μ ∈ s, D.e χ (some μ) * φ (b μ) := fun χ => by
    simp only [hφ, mul_sub, B, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, power_growth_estimate_of_le_pow, Int.cast_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨S, s1, s2⟩ := exists_symmetric_matrix_with_coordinates (fun o : analytic_index_space r => o.elim 0 fun μ => if μ ∈ s then φ (b μ) / (n * (2 * Real.pi * I)) else 0) rfl
  have F : ∀ χ, ∑ o, D.e χ o * (2 * Real.pi * I * eventually_bounded_family_relation_of_mem_adjoin S o) = φ χ := fun χ => by
    have n' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n0
    have := two_pi_I_ne_zero
    refine mul_left_cancel₀ n' ?_
    rw [C, Fintype.sum_option, s2, Option.elim_none, mul_zero, mul_zero, zero_add, Finset.mul_sum,
      ← Finset.sum_subset s.subset_univ fun μ _ h => by rw [s2, Option.elim_some, if_neg h]; ring]
    refine Finset.sum_congr rfl fun μ h => ?_
    rw [s2, Option.elim_some, if_pos h]
    generalize 2 * (Real.pi : ℂ) * I = p at this ⊢
    field_simp
  obtain ⟨e1, e2, spe_100⟩ := binary_coordinate_estimate d1 d2 s1
  refine ⟨_, e1, e2, fun c => ⟨fun ⟨o, p⟩ => ?_, fun χ => ?_⟩⟩
  · have := valuation_bound_weighted_family (X (c, .inl (o, p)) * X (D.c₀, .inl (o, c.1 o)) - X (D.c₀, .inl (o, p)))
      (WeightedIrreducibilityBounds.mono (Y := 2) ((((ClosedProjectiveEmbedding.X _).mul (ClosedProjectiveEmbedding.X _)).fg_adjoin_and_is_transcendence_basis ((ClosedProjectiveEmbedding.X _).mono one_le_two le_rfl)).mono le_rfl (by norm_num))
        (le_trans (by nlinarith) sz))
      (by simp only [map_sub, map_mul, MvPolynomial.aeval_X, x1, div_mul_div_cancel₀ (first_factor_relation_of_product c o), sub_self])
    rw [homogeneous_derivative_sub_smul, deriv_mul_eventually, coordinate_vanishes_on_variable, coordinate_vanishes_on_variable, coordinate_vanishes_on_variable, MvPolynomial.aeval_X, MvPolynomial.aeval_X, x1, x1,
      show block_mem_lie_algebra_iff v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), show block_mem_lie_algebra_iff v (D.c₀, .inl (o, p)) = _ from d3 (o, p)] at this
    rw [(spe_100 _).1]
    refine mul_left_cancel₀ (div_ne_zero (first_factor_relation_of_product c o) (first_factor_relation_of_product D.c₀ o)) ?_
    have q := normalized_evaluation_eq_div (show local_component_lifting D.T ∈ exi_130 g from ok.mem.2) (nonpos_of_binary_coordinates Δ o) (first_factor_relation_of_product D.c₀ o) (first_factor_relation_of_product c o) p
    change _ * block_mem_lie_algebra_iff v (c, .inl (o, p)) = _
    dsimp only at this ⊢
    linear_combination this + q
  · have l : ∀ o, galois_double_theta_translate M D.T (Δ + idempotent_glue_mul g S) (c.1 o) o 0 0 = galois_double_theta_translate M D.T Δ (c.1 o) o 0 0 + 2 * Real.pi * I * eventually_bounded_family_relation_of_mem_adjoin S o := fun o => by
      rw [galois_double_theta_translate, galois_double_theta_translate, (spe_100 o).1, (spe_100 o).2]; ring
    refine (hf c χ).symm.trans ?_
    simp only [A c χ, l, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, F, hφ]
    ring

end differentiable_function_integral_estimate.rational_matrix_bound.PolynomialSubstitution_8
