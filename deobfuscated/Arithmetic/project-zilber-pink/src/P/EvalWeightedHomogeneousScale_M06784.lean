import P.NormSqMulPowLeSumOfSquares_M28955

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)

section
variable {κ : Type} {n N : ℕ} {α : Fin n → κ →₀ ℕ}
theorem linear_combination_congruence (x : κ → ℂ) (a : Fin n →₀ ℕ) : local_congruence_of_intertwining (compare_compatible_matrix_images α x) a = local_congruence_of_intertwining x (linearCombination ℕ α a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, monomial_eval_add, monomial_eval_add, h, h']
  | single i e => rw [Finsupp.linearCombination_single, local_congruence_smul, monomial_single_eq_pow]; rfl
theorem degree_linear_combination (h : ∀ i, degree (α i) = N) (a : Fin n →₀ ℕ) : degree (linearCombination ℕ α a) = degree a * N := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, map_add, map_add, h, h', add_mul]
  | single i e => rw [Finsupp.linearCombination_single, map_nsmul, h, Finsupp.degree_single, smul_eq_mul]
theorem rep (a : Fin n →₀ ℕ) : ∀ e, degree a = e → ∃ j : Fin e → Fin n, linearCombination ℕ α a = ∑ i, α (j i) := by
  induction a using Finsupp.induction_linear with
  | zero => rintro _ rfl; exact ⟨Fin.elim0, by simp⟩
  | add a b h h' =>
    rintro _ rfl
    obtain ⟨j, hj⟩ := h _ rfl
    obtain ⟨j', hj'⟩ := h' _ rfl
    rw [map_add, map_add]
    exact ⟨Fin.append j j', by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hj, hj']⟩
  | single i e =>
    rintro _ rfl
    exact ⟨fun _ => i, by simp⟩
end

theorem eval_weighted_homogeneous_scale (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) {s : analytic_index_space r → ℂ} (s0 : ∀ o, s o ≠ 0) :
    ∃ T' ∈ theta_coordinate_value_pow_four_transform g r, ∃ t : ℂ, (fun k => s k.1 * co M T k) = t • co M T' := by
  choose w hw using fun o => (⟨_, ex_log_div_two_pi_i (s0 o)⟩ : ∃ w, ex w = s o)
  obtain ⟨S, auxiliary_polynomial_substitution_1, e⟩ := exists_symmetric_weight_form w
  refine ⟨_, (idempotent_glue_coefficient l evr_100 h auxiliary_polynomial_substitution_1).1, ex (w none), funext fun k => ?_⟩
  rw [Pi.smul_apply, (idempotent_glue_coefficient l evr_100 h auxiliary_polynomial_substitution_1).2, ← hw, e, determinant_product_equations_add, smul_eq_mul, mul_assoc]

theorem matrix_submodule_of_admissible_weight (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) (good : analytic_number_field_condition_1) (combine_algebra_blocks : admissible_weight) (cl : intermediate_field_matrix_condition_8) : matrix_submodule_hypothesis := by
  refine fun g => ThresholdIndexedPath.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 auxiliary_polynomial_substitution_1 => ?_
  classical
  have b := combine_algebra_blocks g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := exists_ideal_of_rational_blocks G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (analytic_index_space r → ℤ) →ₗ[ℤ] (configuration_permutation_subgroup 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ configuration_permutation_subgroup 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (is_admissible_complex_matrix g r M →₀ ℕ) := {β | ∀ v ∈ configuration_permutation_subgroup 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (analytic_index_space r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [differential_height_of_entry_bound, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have is_compatible_lie_extension : 0 < Fintype.card (analytic_index_space r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (analytic_index_space r) * (K + 1) = N at dA is_compatible_lie_extension
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, reindex_sigma_of_admissible⟩ : ∃ α : Fin n → is_admissible_complex_matrix g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', monomial_compatibility 𝔲 (α i) (α i') := fun i i' => exponent_relation_iff.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : analytic_index_space r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => reindex_sigma_of_admissible (det_rename_update_eq_update_row c fun _ => K + 1) fun v _ => by rw [weight_eq_sum_1, degree_update_eq]
  choose ι hι using fun c (k : is_admissible_complex_matrix g r M) => reindex_sigma_of_admissible (det_rename_update_eq_update_row c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [weight_eq_sum_1, map_add, degree_update_eq, normalized_inverse_data_single, up]
  choose matrix_family_bilinear_form hp using fun c i => reindex_sigma_of_admissible (det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares (α i))) fun v h => by rw [← hα i v h, weight_eq_sum_1, degree_update_eq, weight_eq_sum_1]
  have matrix_lift_compatibility : ∀ c β, β + degree β • α (i₀ c) = det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, normalized_inverse_data_single, rename_single_eq_single]
      conv_lhs => rw [← up k.1]
      simp only [map_add, rename_single_eq_single, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (analytic_index_space r → ℤ)), ∃ (m : ℕ) (d : analytic_index_space r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ det_rename_update_eq_update_row c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (analytic_index_space r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : analytic_index_space r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ det_rename_update_eq_update_row c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := reindex_sigma_of_admissible (det_rename_update_eq_update_row c fun o => (K + 1 + a o).toNat) fun v wed_100 => by
        rw [weight_eq_sum_1, degree_update_eq, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v wed_100, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_loc_21736, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_loc_21736]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have mul_vec_antilinear_ne_zero : ∀ {x : is_admissible_complex_matrix g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, local_congruence_of_intertwining x (det_rename_update_eq_update_row c d) ≠ 0 := fun h d => by
    rw [monomial_eval_eq_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : Finset (is_admissible_complex_matrix g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, monomial_compatibility 𝔲 β β') →
      ∃ (γ : is_admissible_complex_matrix g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : analytic_index_space r → ℕ), ∀ o, norm_sq_mul_pow_le_sum_of_squares β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (norm_sq_mul_pow_le_sum_of_squares β₀), fun o => _ - norm_sq_mul_pow_le_sum_of_squares β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (det_rename_update_eq_update_row c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (norm_sq_mul_pow_le_sum_of_squares β o : ℤ) - norm_sq_mul_pow_le_sum_of_squares β₀ o) ((hφ _).2 fun v wed_100 => by
        have := exponent_relation_iff.1 (hs β hβ β₀ hβ₀) v wed_100
        rw [weight_eq_sum_1, weight_eq_sum_1, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) = det_rename_update_eq_update_row c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [matrix_lift_compatibility]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨det_rename_update_eq_update_row c d₀ + m • α (i₀ c), degree z₀, monomial_ne_zero_iff.1 (by
      rw [monomial_eval_add, local_congruence_smul, h₀]; exact mul_ne_zero (mul_vec_antilinear_ne_zero hc _) (pow_ne_zero _ (mul_vec_antilinear_ne_zero hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right is_compatible_lie_extension ?_)
    rw [← degree_linear_combination dg, ← degree_linear_combination dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : analytic_index_space r → FiniteRelationWitnesses g M, ∀ i, (∀ x : is_admissible_complex_matrix g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → local_congruence_of_intertwining x (α i) ≠ 0) → i ∈ V, auxiliary_polynomial_substitution_1,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, relation_term_self_adjoint_projection⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, family_projection_1, hρ⟩ => ?_, ?_⟩,
    fun π i => reindex_sigma_of_admissible _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact mul_vec_antilinear_ne_zero hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => local_congruence_of_intertwining (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 relation_term_self_adjoint_projection i (hc i h)
    have log_deriv_sum_eq_zero_of_prod_eq_one : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → local_congruence_of_intertwining y z = local_congruence_of_intertwining y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right is_compatible_lie_extension (by rw [← degree_linear_combination dg, ← degree_linear_combination dg, e])))) fun T _ => by
          rw [map_sub, eval_monomial_eq_coeff_mul, eval_monomial_eq_coeff_mul, linear_combination_congruence, linear_combination_congruence, e, sub_self]
      rwa [map_sub, eval_monomial_eq_coeff_mul, eval_monomial_eq_coeff_mul, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, weighted_idempotent_presentation⟩ := exists_log_in_span (Set.range fun o i => (norm_sq_mul_pow_le_sum_of_squares (α i) o : ℚ)) (fun i => y (matrix_family_bilinear_form c i))
      (fun i => hc _ fun x _ h => hp c i ▸ mul_vec_antilinear_ne_zero h _) fun p q h => by
        have := log_deriv_sum_eq_zero_of_prod_eq_one (∑ i, Finsupp.single (matrix_family_bilinear_form c i) (p i)) (∑ i, Finsupp.single (matrix_family_bilinear_form c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (det_rename_update_eq_update_row c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (norm_sq_mul_pow_le_sum_of_squares (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [local_character_sum, monomial_single_eq_pow] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have frame_residual : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ mul_vec_antilinear_ne_zero h _
    have mixed_anticommutator_eq_scaled_delta : ∀ k, (∀ x : is_admissible_complex_matrix g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (ex_pow_succ_ne_zero _) (hc _ fun x a a' => by
      rw [hι, monomial_eval_add, monomial_single_eq_pow, pow_one]; exact mul_ne_zero (mul_vec_antilinear_ne_zero a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      mixed_anticommutator_eq_scaled_delta _ fun x a _ => a u h⟩, fun o => ⟨c o, mixed_anticommutator_eq_scaled_delta _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_bind_2]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change local_congruence_of_intertwining _ _ = 0
              rw [h₀, monomial_eval_eq_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := eval_weighted_homogeneous_scale (M := M) l evr_100 hT fun o => mul_ne_zero (ex_pow_succ_ne_zero (τ o))
              (mul_vec_antilinear_ne_zero this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← homogeneous_ideal_vanishes_smul hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change local_congruence_of_intertwining _ _ = _; rw [hι, monomial_eval_add, monomial_single_eq_pow, pow_one])
        rw [map_mul, eval_X, eval_bind_2] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left frame_residual
    refine ⟨T, hT, div_eq_of_homogeneous_elimination_1 (compatible_images_preserve_relation dg par) (polarization_symm ⟨y (i₀ c) ^ N, pow_ne_zero _ frame_residual, funext fun i => ?_⟩)⟩
    have := log_deriv_sum_eq_zero_of_prod_eq_one (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (matrix_family_bilinear_form c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← matrix_lift_compatibility, dg])
    simp only [monomial_eval_add, monomial_single_eq_pow, pow_one, monomial_map_domain] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, weighted_idempotent_presentation]
    refine (monomial_mul_1 _ _ _).trans ?_
    rw [monomial_exp_eq_exp_weight, weight_eq_sum_1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', monomial_compatibility 𝔲 β β' → local_congruence_of_intertwining (co M T') β * local_congruence_of_intertwining (co M T) β' = local_congruence_of_intertwining (co M T') β' * local_congruence_of_intertwining (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := exists_field_endomorphism_of_stable_prime (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, compare_compatible_matrix_images α (co M T') (j i) = ρ ^ e * ∏ i, compare_compatible_matrix_images α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (local_congruence_of_intertwining (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (monomial_compatible_of_eq (by simp))
    obtain ⟨w, hw, weighted_idempotent_presentation⟩ := exists_log_in_span (configuration_permutation_subgroup 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← monomial_eval_eq_prod]
        rw [div_eq_div_iff (mul_vec_antilinear_ne_zero hc _) (mul_vec_antilinear_ne_zero hc _)]
        exact cr _ _ (exponent_relation_iff.2 fun v wed_100 => by rw [weight_eq_sum_1, weight_eq_sum_1, degree_update_eq, degree_update_eq, h v wed_100])
    obtain ⟨a, S, m, e2⟩ := exists_affine_subspace_representation hw
    obtain ⟨m', spe_100⟩ := idempotent_glue_coefficient l evr_100 hT (symmetric_of_mem_extended_subspace auxiliary_polynomial_substitution_1 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, ex_pow_succ_ne_zero a, funext fun k => by
      rw [e1, Pi.smul_apply, spe_100, weighted_idempotent_presentation, e2, determinant_product_equations_add, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (mem_product_bottom_iff l auxiliary_polynomial_substitution_1 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine div_eq_of_homogeneous_elimination_1 ?_ (compatible_images_preserve_relation dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (mem_product_bottom_iff l auxiliary_polynomial_substitution_1 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, ex_pow_succ_ne_zero (sq_box_card_le_pow (α (i₀ c)) S), funext fun i =>
      (local_congruence_twist_eq_phase_mul l evr_100 hT (symmetric_of_mem_extended_subspace auxiliary_polynomial_substitution_1 m) (α i)).trans (by rw [box_card_independent_of_basis (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end is_admissible_matrix.C
