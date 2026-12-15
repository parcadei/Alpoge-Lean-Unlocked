import P.ExPowSuccNeZero_M22192
import P.EventuallyScaleEstimateOfLiftAndShadow_M84734

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.MatrixSpecialization
open Matrix Complex SiegelGeometry.scaled_corrections_mem_valuation_subring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.scalar_extension_condition_1 (matrix_submodule)

theorem exists_rank_bound_of_valuation_le {E L D : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L] [Fintype D]
    (K : IntermediateField E L) [FiniteDimensional E K] (P : (K →ₐ[E] L) → D → Prop) (h1 : ∀ ι, ∃ d, P ι d)
    (h2 : ∀ ι ι' d, P ι d → P ι' d → ι = ι') : Module.finrank E K ≤ Fintype.card D := by
  choose f hf using h1
  rw [← AlgHom.card E K L]
  exact Fintype.card_le_of_injective f fun a b e => h2 a b _ (hf a) (e ▸ hf b)
theorem exists_complex_aut_between_embeddings_1 (aut : F.zilber_pink_height_bound_13) {K : Type} [Field K] [Countable K] (a b : K →+* ℂ) :
    ∃ s : ℂ ≃+* ℂ, ∀ x, s (a x) = b x := by
  obtain ⟨s, hs⟩ := (aut a.fieldRange a.rangeRestrictFieldEquiv.symm.injective.countable).1
    (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun x => (hs (a.rangeRestrictFieldEquiv x)).trans
    (congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply x))⟩
theorem bounded_doubled_coordinates_congr (t0 : mv_polynomial_growth_condition_1) {M l : ℕ} (analytic_at_of_local_condition : 0 < l) (c₀ : FiniteRelationWitnesses g M) (τ : WittCoordinateLift g) {a b : IntegralLieBracketBasis g}
    (h : ∀ i, ((32 * l ^ 2 : ℕ) : ℤ) ∣ a i - b i) : bounded_doubled_coordinates l c₀ τ a = bounded_doubled_coordinates l c₀ τ b := by
  rw [bounded_doubled_coordinates, bounded_doubled_coordinates, scaled_matrix_action, scaled_matrix_action, rational_characteristic_eq t0 (by omega) fun i => Dvd.dvd.trans ⟨1, by push_cast; ring⟩ (h i)]
theorem residue_factor_eq_pow {l : ℕ} (n : ℤ) : not_mem_of_residue_relations (2 * l) n = ex (1 / (32 * l ^ 2 : ℕ)) ^ n := by
  rw [not_mem_of_residue_relations, ex, ex, ← exp_int_mul]
  congr 1; push_cast; ring
abbrev IsHypersurfacePresentation (g M l : ℕ) := Fin (8 * M ^ 2) × (power_series_order_ideal g × power_series_order_ideal g → Fin (32 * l ^ 2))
def exists_ring_maps_with_nilpotent_images {M l : ℕ} (c₀ : FiniteRelationWitnesses g M) (τ : WittCoordinateLift g) (d : IsHypersurfacePresentation g M l) (a : IntegralLieBracketBasis g) : ℂ :=
  ex (1 / (8 * M ^ 2)) ^ d.1.1 * bounded_doubled_coordinates l c₀ τ ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a)
theorem theta_evaluation_galois_compatibility (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (t0 : mv_polynomial_growth_condition_1) {M l : ℕ} (lv : Ari_100 g M) (analytic_at_of_local_condition : 0 < l) {c₀ : FiniteRelationWitnesses g M} {τ : WittCoordinateLift g}
    (h : τ ∈ exi_130 g) (n0 : number_field_evaluation_estimate M τ c₀ ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (r : ∀ c, σ (tangent_minor_cross_identity M c₀ τ c) = tangent_minor_cross_identity M c₀ τ c) : ∃ d : IsHypersurfacePresentation g M l, ∀ a, σ (bounded_doubled_coordinates l c₀ τ a) = exists_ring_maps_with_nilpotent_images c₀ τ d a := by
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have eip_100 : 0 < 8 * M ^ 2 := by positivity
  have local_property_of_uniform_presentations : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, -, -, k, hk⟩ := uniform_points_of_local_bounds_2 g M lv σ c₀ τ h τ h n0 z r
  have map_zeta_ratio_inv_action : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (ex_one_div_is_primitive_root eip_100).pow_eq_one
  replace hk := hk l _ local_property_of_uniform_presentations dvd_rfl
  generalize u _ = A at hk
  have exi_122 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨(⟨_, Nat.mod_lt k eip_100⟩, fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (exi_122 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩), fun a => ?_⟩
  rw [hk, exists_ring_maps_with_nilpotent_images, ← pow_eq_pow_mod k map_zeta_ratio_inv_action]
  refine congrArg _ (bounded_doubled_coordinates_congr t0 analytic_at_of_local_condition _ _ (dvd_mul_vec_sub (fun i j => ?_) a))
  rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (exi_122 _)]
  exact Int.dvd_self_sub_emod

theorem ideal_degree_of_height_bound (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (aut : F.zilber_pink_height_bound_13) (t0 : mv_polynomial_growth_condition_1) : height_bound_condition_3 := by
  intro g M m n lv
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + (8 * M ^ 2 + 7 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)))), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G local_congruence_of_intertwining log_product_ratio_le_matrix_bound analytic_at_of_local_condition ⟨⟨s1, s2, n1, power_growth_estimate_of_le_pow, specialize_integer_variables, map_partial_sum⟩, definable_coordinate_bounds, auxiliary_polynomial_substitution_1⟩
  have local_property_of_uniform_presentations : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨local_property_of_uniform_presentations.ne'⟩
  have pr := ex_one_div_is_primitive_root local_property_of_uniform_presentations
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := local_congruence_of_intertwining.basis.isAlgebraic_field
  have submodule_size_bound : Countable (matrix_submodule T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have extension_set_of_finset : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (matrix_submodule T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [definable_coordinate_bounds, definable_coordinate_bounds, residue_factor_eq_pow, residue_factor_eq_pow, zpow_natCast, e])⟩)
  have f2 : ∀ (U : IntegralLieBracketBasis g → L) τ, (∀ a, G.j (U a) = bounded_doubled_coordinates l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    ArithmeticMatrixTheory.finite_range_of_local_constancy U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact bounded_doubled_coordinates_congr t0 analytic_at_of_local_condition _ _ fun i => ⟨b i, by simp⟩)
  have map_ring_bifiltration_exp_mul_exp := ((f1.union (f2 _ _ fun a => (auxiliary_polynomial_substitution_1 a).1)).union (f2 _ _ fun a => (auxiliary_polynomial_substitution_1 a).2)).to_subtype
  let E := IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (matrix_submodule T) := by
    rw [IntermediateField.adjoin_adjoin_left, GeneralPosition_1.K, ← Set.union_assoc, ← Set.union_assoc]
  have deriv_adjoint_exponential : FiniteDimensional (matrix_submodule T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have transform_generated_degree : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := exists_rank_bound_of_valuation_le (D := Fin (32 * l ^ 2) × IsHypersurfacePresentation g M l × IsHypersurfacePresentation g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = exists_ring_maps_with_nilpotent_images c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = exists_ring_maps_with_nilpotent_images c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := exists_complex_aut_between_embeddings_1 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := theta_evaluation_galois_compatibility uniform_points_of_local_bounds_2 t0 lv analytic_at_of_local_condition s1 n1 (σ := s) (specialize_integer_variables ▸ fx _) fun c => (map_partial_sum c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := theta_evaluation_galois_compatibility uniform_points_of_local_bounds_2 t0 lv analytic_at_of_local_condition s2 power_growth_estimate_of_le_pow (σ := s) (specialize_integer_variables ▸ fx _) fun c => (map_partial_sum c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, definable_coordinate_bounds, residue_factor_eq_pow, map_zpow₀, e],
        fun a h => by rw [hs, (auxiliary_polynomial_substitution_1 a).1, hd], fun a h => by rw [hs, (auxiliary_polynomial_substitution_1 a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (matrix_submodule T) E K, (Module.finrank_mul_finrank (matrix_submodule T) E K).ge.trans ?_⟩
  have evr_100 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have blm_100 : Fintype.card (IsHypersurfacePresentation g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left evr_100 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (local_congruence_of_intertwining.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul evr_100 (Nat.mul_le_mul blm_100 blm_100)))

end SiegelGeometry.MatrixSpecialization
