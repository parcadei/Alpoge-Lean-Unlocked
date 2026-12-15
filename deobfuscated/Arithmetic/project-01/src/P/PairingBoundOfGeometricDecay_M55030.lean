import P.UniformHypersurfaceHypotheses_M11232
import P.ExistsUniformValuationBoundOfIsAlgebra_M06740

set_option autoImplicit false
noncomputable section
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set UniformBounds_1 UniformBounds_1.ValuationBasis_1
open DynamicalSetting_1 (base_field)

namespace ProjectiveVarieties_1.K.ValuationTowers

theorem mat_100 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {s w b J x p : Γ} {j m : ℕ} (wei_121 : 0 < w) (tez_100 : w ≤ 1) (l : j ≤ m)
    (q : s * w ^ j ≤ b * (J * x) ^ m) (h : x * p ≤ w) : s * p ^ m ≤ b * J ^ m := by
  refine le_of_mul_le_mul_right ?_ (pow_pos wei_121 m)
  calc s * p ^ m * w ^ m ≤ s * p ^ m * w ^ j := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' tez_100 l)
    _ = s * w ^ j * p ^ m := mul_right_comm _ _ _
    _ ≤ b * (J * x) ^ m * p ^ m := mul_le_mul' q le_rfl
    _ = b * J ^ m * (x * p) ^ m := by simp only [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' h m)

variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}

theorem pairing_bound_of_geometric_decay (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (pow : UniformBounds_1.differential_span_height_comparison) (diag : absolute_value_extension_condition_35) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (h_loc_11233 : OrthogonalTripotentDecomposition t D₀) (definable_relation_of_terms : OrthogonalTripotentDecomposition y D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : is_valuation_minimal k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (local_condition_of_not_dvd : IsTranscendenceBasis k u) (exists_ring_maps_with_nilpotent_images : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : DerivationEmbeddingFamily ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    {ν : filtered_power_submodule Ω R} (good : embedding_representation_bound k ν t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (eval_complexity_bound D₀ u) * eval_complexity_bound D w ^ (n + 1)) ^ m) ∈ O := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨IsTraceDualFrame, transform_polynomial_pair⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial h_loc_11233.fg local_condition_of_not_dvd
  obtain ⟨canonical_transform, witt_linear_map⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial definable_relation_of_terms.fg exists_ring_maps_with_nilpotent_images
  have eventually_eq_of_equal_invariants := (wei_130 exists_homogeneous_of_bounded_polynomial h_loc_11233 transform_polynomial_pair).1
  have derivation_coordinate_eq_sum := (wei_130 exists_homogeneous_of_bounded_polynomial definable_relation_of_terms witt_linear_map).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R definable_relation_of_terms.fg exists_iterate_stable_prime_subset L _ ι P
  have coordinate_bound_of_growth := extension_valuation_condition.trans h_loc_11233.fg fL
  obtain ⟨E, even_coordinate_form⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial fL (tb κ y definable_relation_of_terms.tb)
  obtain ⟨lie_word_valuation_family, specialize_bivariate_coeffs_2⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial coordinate_bound_of_growth (is_transcendence_basis_tower h_loc_11233.tb even_coordinate_form.tb)
  obtain ⟨D₁, f₁⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial coordinate_bound_of_growth (is_transcendence_basis_tower local_condition_of_not_dvd (tb κ w exists_ring_maps_with_nilpotent_images))
  obtain ⟨d1, -⟩ := diag k Ω R τ κ u w canonical_transform h_loc_11233.fg local_condition_of_not_dvd witt_linear_map exists_iterate_stable_prime_subset O i₀ hd n L ι P
  have e := weighted_monomial_mem (fun _ => AlgHom.id Ω R) a φ p β (eval_complexity_bound D₀ u) (eval_complexity_bound D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' h_loc_12522 => ?_
  obtain ⟨bounded_complexity_of_uniform_implication, -, ⟨ϖ, un⟩, -, le, -⟩ := dvd_of_frequently_pow_dvd k L coordinate_bound_of_growth _ O' _ _ h_loc_12522.1
  obtain ⟨x, hx, q⟩ := good lie_word_valuation_family specialize_bivariate_coeffs_2 O' bounded_complexity_of_uniform_implication ϖ un
  have hb := height_le_of_valuation_extension (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← h_loc_12522.2 0]
    simp) hβ
  have exi_122 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((dot_one_pos_of_nonneg _ _).trans_le hb)
  have hx1 : O'.valuation (eval_complexity_bound D₁ x * algebraMap Ω L p) ≤ O'.valuation ϖ := un.2.2 _ (hp ▸ (le D₁ f₁ x).2 hx)
  rw [(wei_130 exists_homogeneous_of_bounded_polynomial specialize_bivariate_coeffs_2 f₁).2 x, eval_sum_elim_eq_algebra_map_mul rel h_loc_11233 even_coordinate_form specialize_bivariate_coeffs_2, exists_uniform_valuation_bound_of_is_algebraic definable_relation_of_terms ι even_coordinate_form, map_mul, map_pow, map_mul] at q
  rw [weighted_monomial_mem, sub_is_relative_derivation_iff _ (mul_ne_zero (pow_ne_zero _ exi_122) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 eventually_eq_of_equal_invariants)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 derivation_coordinate_eq_sum)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  rw [map_mul] at hx1
  exact mat_100 (O'.valuation.pos_iff.2 un.1) un.2.1.le (Nat.sub_le _ _)
    (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) hx1

omit [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [CharZero k] in
theorem map_sub_sum_zsmul {O : ValuationSubring R} {u : κ → R} {i : κ} (h : is_valuation_minimal k O u i) (e : τ ≃ κ) : is_valuation_minimal k O (u ∘ e) (e.symm i) :=
  ⟨h.1.comp_equiv e, by simpa using h.2.1, fun P n v => by
    classical
    rw [← MvPolynomial.aeval_rename]
    refine h.2.2 _ (fun z => n (MvPolynomial.rename_injective _ e.injective (z.trans (map_zero _).symm))) fun m => v ?_
    obtain ⟨j, a, rfl⟩ := MvPolynomial.mem_vars_rename _ _ m
    simpa using a⟩

end ProjectiveVarieties_1.K.ValuationTowers

namespace ProjectiveVarieties_1.K
open ValuationTowers

theorem elimination_data_of_valuation_bounds : UniformHypersurfaceHypotheses → valuation_norm_bound_2 → weighted_sum_mem_valuation_subring → absolute_value_extension_condition_35 → PolynomialEliminationData := by
  intro o subgroup_image_eq_orbit dg adjoin_bound_of_polynomial_relation Ω R _ _ _ _ _ _ d r q t z D y μ fg tb exists_valuation_comparison_family ge permuted_coordinate_valuation_gap definable_vector_combination
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  obtain ⟨ν, auxiliary_polynomial_substitution_1, n1, power_growth_estimate_of_le_pow⟩ := subgroup_image_eq_orbit Ω R d r q t z D y μ fg tb exists_valuation_comparison_family ge permuted_coordinate_valuation_gap definable_vector_combination
  obtain ⟨m, m0, c, l, r', b, ψ, hψ, H⟩ := o.uniform_bound_of_submodule_bound Ω R _ _ t z D ν fg tb exists_valuation_comparison_family ge auxiliary_polynomial_substitution_1
  obtain ⟨l', b', hb'⟩ := dg Ω R d r q t z D y μ fg tb exists_valuation_comparison_family ge permuted_coordinate_valuation_gap definable_vector_combination l r' b ψ
  obtain ⟨D₀, f₀⟩ := exists_fraction_of_adjoin_eq o.exists_homogeneous_of_bounded_polynomial fg tb
  have coordinate_bound_of_growth := extension_valuation_condition.trans fg exists_valuation_comparison_family.fg
  have key : ∀ O : ValuationSubring R, ∃ γ ≠ (0 : R), ∀ (n : ℕ) (u : Fin n → R) i, is_valuation_minimal base_field O u i → ¬ Over Ω O →
      ∀ s, embedding_family_condition base_field Ω R (Fin (s + 1)) fun _ _ _ _ _ ι => ∀ a : (Fin (s + 1) → Fin r') → Ω,
        embedding_representation_bound base_field ν t z ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) →
          EtaleSolution D O (m * (s + 1)) (∑ J, a J • ∏ i, ψ (J i)) (O.valuation γ) := fun O => by
    by_cases h : (∃ (n : ℕ) (u : Fin n → R) (i : Fin n), is_valuation_minimal base_field O u i) ∧ ¬ Over Ω O
    swap
    · exact ⟨1, one_ne_zero, fun n u i a b => (h ⟨⟨n, u, i, a⟩, b⟩).elim⟩
    obtain ⟨⟨n, v, i, wed_100⟩, no⟩ := h
    obtain ⟨e⟩ := Cardinal.eq.1 ((is_transcendence_basis_tower tb exists_valuation_comparison_family.tb).cardinalMk_eq wed_100.1)
    obtain ⟨u, w, i₀, hd, hd₀, h_arg_6119, exists_ring_maps_with_nilpotent_images⟩ := (o.finite_bounds_of_algebraic_bounds base_field Ω R coordinate_bound_of_growth _ _ t _ O _ tb (map_sub_sum_zsmul wed_100 e)).resolve_left no
    obtain ⟨β, -, exi_122, eβ⟩ := exists_valuation_eq_height b (O.comap (algebraMap Ω R))
    obtain ⟨IsTraceDualFrame, transform_polynomial_pair⟩ := exists_fraction_of_adjoin_eq o.exists_homogeneous_of_bounded_polynomial fg hd₀.1
    obtain ⟨canonical_transform, witt_linear_map⟩ := exists_fraction_of_adjoin_eq o.exists_homogeneous_of_bounded_polynomial exists_valuation_comparison_family.fg exists_ring_maps_with_nilpotent_images
    have eventually_eq_of_equal_invariants := (map_ne_zero (algebraMap Ω R)).2 (wei_130 o.exists_homogeneous_of_bounded_polynomial f₀ transform_polynomial_pair).1
    have derivation_coordinate_eq_sum := (wei_130 o.exists_homogeneous_of_bounded_polynomial exists_valuation_comparison_family witt_linear_map).1
    have evr_100 := (map_ne_zero (algebraMap Ω R)).2 exi_122
    have p0 := (map_ne_zero (algebraMap Ω R)).2 h_arg_6119.1
    refine ⟨algebraMap Ω R β ^ c * algebraMap Ω R (eval_complexity_bound D₀ u) ^ m / algebraMap Ω R (u i₀) ^ m, by positivity,
      fun _ _ _ _ _ s L _ _ _ _ ι P a g => ⟨w, fun j => (o.dvd_of_frequently_pow_dvd base_field R coordinate_bound_of_growth _ O _ _ hd).2.1 (.inr j), ?_⟩⟩
    have := pairing_bound_of_geometric_decay o.exists_homogeneous_of_bounded_polynomial o.dvd_of_frequently_pow_dvd o.rel o.pow adjoin_bound_of_polynomial_relation f₀ exists_valuation_comparison_family ge hd hd₀.1 exists_ring_maps_with_nilpotent_images P g eβ.ge rfl
    rw [← map_pow O.valuation, ← map_mul, ← sub_is_relative_derivation_iff _ (by positivity)]
    convert this using 1
    rw [mul_pow, ← pow_mul, mul_comm (s + 1)]
    field_simp
  choose γ symmetric_shear_conjugation hγ using key
  refine ⟨m, m0, l' + r, Fin.append b' z, fun O => if ∀ i, Fin.append b' z i ∈ O then 1 else γ O, fun O => ⟨?_, fun h => ite_eq_left h⟩,
    fun s => ?_⟩
  · beta_reduce
    split_ifs
    exacts [one_ne_zero, symmetric_shear_conjugation O]
  obtain ⟨L, _, _, ι, P⟩ := o.pow.1 Ω R exists_valuation_comparison_family.fg (Fin (s + 1))
  let _ : Algebra base_field L := ((algebraMap Ω L).comp (algebraMap base_field Ω)).toAlgebra
  have : IsScalarTower base_field Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨_, ne, ?_, fun O n u i hd no => ?_⟩
  · have bounded_analytic_chart_of_prime := o.intermediate_valuation_condition_holds_4 Ω R exists_valuation_comparison_family.fg _ z D exists_valuation_comparison_family μ
    obtain ⟨U, hU⟩ := (bounded_analytic_chart_of_prime (m * (s + 1)) fun _ => 1).1
    have pr : ∀ (n : ℕ) (J : Fin (n + 1) → Fin r'), ConvexEquivariantParametrization D μ (m * (n + 1)) (fun _ => 1) (∏ i, ψ (J i)) := fun n => by
      have one : ∀ j, ConvexEquivariantParametrization D μ m (fun _ => 1) (ψ j) := fun j O bounded_complexity_of_uniform_implication => n1 O bounded_complexity_of_uniform_implication ▸ hψ j O bounded_complexity_of_uniform_implication
      induction n with
      | zero => exact fun J => by simpa using one (J 0)
      | succ n ih =>
        intro J
        rw [Fin.prod_univ_castSucc, mul_add_one]
        simpa only [mul_one] using ((bounded_analytic_chart_of_prime _ _).2.2 _ (ih fun i => J i.castSucc)).1 _ _ _ (one (J (Fin.last _)))
    exact (hU _).1 (sum_mem fun J _ => U.smul_mem _ ((hU _).2 (pr s J)))
  beta_reduce
  split_ifs with h
  swap
  · exact hγ O n u i hd no s L ι P a good
  obtain ⟨fL, -, -, h_loc_25147, -⟩ := o.pow.2 Ω R exists_valuation_comparison_family.fg ge L _ ι P
  obtain ⟨lie_word_valuation_family, specialize_bivariate_coeffs_2⟩ := exists_fraction_of_adjoin_eq o.exists_homogeneous_of_bounded_polynomial (extension_valuation_condition.trans fg fL) (is_transcendence_basis_tower tb (h_loc_25147 _ z exists_valuation_comparison_family.tb))
  have mem := hb' m s L ι P a lie_word_valuation_family specialize_bivariate_coeffs_2 (fun O' bounded_complexity_of_uniform_implication h1 h2 => by
    have := bounded_complexity_of_uniform_implication.1
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O'
    have un : siegel_uniformization_1 O' ϖ := ⟨fun e => ir.ne_zero (Subtype.ext e), (O'.valuation_lt_one_iff ϖ).1 ir.not_isUnit, fun x hx => by
      have m := (O'.valuation_lt_one_iff ⟨x, (O'.valuation_le_one_iff x).1 hx.le⟩).2 hx
      rw [ir.maximalIdeal_eq, Ideal.mem_span_singleton'] at m
      exact (O'.valuation_le_iff _ _).2 (m.imp fun _ e => congrArg Subtype.val e)⟩
    have := good lie_word_valuation_family specialize_bivariate_coeffs_2 O' bounded_complexity_of_uniform_implication ϖ un
    rw [power_growth_estimate_of_le_pow _ L ι O' h2, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    exact this.mono (pow_le_one' (pointed_extension_bound le_rfl fun i => (O'.valuation_le_one_iff _).2 (h1 i)) c)) O
    (o.dvd_of_frequently_pow_dvd base_field R coordinate_bound_of_growth _ O _ _ hd).1.2 fun i => by simpa using h (Fin.castAdd r i)
  have derivation_coordinate_eq_sum : eval_complexity_bound D z = 1 := by
    rw [eval_complexity_bound, ← Matrix.det_one (n := Fin r)]
    exact congrArg _ (Matrix.ext fun a b => (exists_valuation_comparison_family.dual a b).trans Matrix.one_apply.symm)
  exact ⟨z, fun i => by simpa using h (Fin.natAdd l' i), by simpa [derivation_coordinate_eq_sum] using mem⟩

end ProjectiveVarieties_1.K
