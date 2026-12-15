import P.MeasureBoundOfPrimeDecomposition_M57609
import P.OneLeRelationPrimePow_M19143

open scoped BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm weighted_span_value)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound exists_field_extension_of_integral)

section Images
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem map_inf_le_map_inf_comap (f : M.toint_102.admissible_endomorphisms) (B C : M.Sub Unit) :
    B.transform_submodule f ⊓ C ≤ (B ⊓ Sub.transform_submodule_2 f C).transform_submodule f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem valuation_rel_map_comap (f : M.toint_102.admissible_endomorphisms) (B C : M.Sub Unit) :
    eta_100 B - eta_100 (B ⊓ Sub.transform_submodule_2 f C) ≤ Con_101.rel (B.transform_submodule f) C := by
  have exists_det_difference_representation : B ⊓ Sub.transform_submodule_2 f C ⊓ Sub.transform_submodule_2 f ⊥ = B ⊓ Sub.transform_submodule_2 f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.transform_submodule_galois_connection f).monotone_u bot_le)]
  have hB := submodule_measure_eq_image_add_kernel f B
  have hU := submodule_measure_eq_image_add_kernel f (B ⊓ Sub.transform_submodule_2 f C)
  have h_loc_2541 := subspace_measure_strict_mono.monotone (map_inf_le_map_inf_comap f B C)
  rw [exists_det_difference_representation] at hU
  rw [Con_101.rel, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
  linarith

end Images

theorem prime_sum_measure_criterion : prime_sum_measure_criterion_1 := by
  intro scale _ len nonproportional_of_distinct_unit_residues res mab_100 word kernel scalar_mul_matrix_eq_zero p _ ι _ _ dep n a e σ S z T x K hT hx hK h_loc_15940
  set P := idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ
  obtain ⟨hΔ, hN, heN, h_mem_331, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (RelationTerm dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.field_tower_derivation_property_of_uniformity
  have lie_103 : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have h_le_2024 : 3 * (Fintype.card (RelationTerm dep) : ℝ) ≤ 2 * Fintype.card (RelationTerm dep) * P.Δ := by nlinarith
  have h_le_2796 : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (RelationTerm dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ relation_multiplicity_div_pow p t β ∧ relation_multiplicity_div_pow p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.lifted_constraint_subspace
  set U := Z.G.fg_adjoin_and_is_transcendence_basis H ⊓ Sub.transform_submodule_2 f C
  have hsum : ∀ t ∈ H, ∑ β, relation_multiplicity_div_pow p t β ≤ Fintype.card (RelationTerm dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (relation_multiplicity_div_pow p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toPolynomialMonodromyData ⌈P.N⌉₊
  have hei_109 : U ≤ Z.G.fg_adjoin_and_is_transcendence_basis {t | relation_term_multiplicity_weight p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.span_mono_of_nonzero_mem fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, relation_term_multiplicity_weight, Pi.one_apply, one_mul]
      linarith)
  have h_loc_5765 := scalar_mul_matrix_eq_zero p ι dep n a e σ S ρ z K U hK h_loc_15940 hei_109 ((Sub.transform_submodule_galois_connection f _ _).2 inf_le_right)
  have h_loc_24452 := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => h_loc_5765 _ (by
      rw [Pri_101.prime_power_bound_condition.PolynomialCoefficientMeasures.weighted_span_value_one]
      have := hsum t ht
      change ∑ β, relation_multiplicity_div_pow p t β < _
      linarith)
  have height_bound_scaled_monomial : weighted_depth_bound dep n a e - 3 / 2 * (Fintype.card (RelationTerm dep) : ℝ) / σ ≤
      eta_100 (Z.G.fg_adjoin_and_is_transcendence_basis H) - eta_100 (Z.G.fg_adjoin_and_is_transcendence_basis H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have h_loc_2541 : (Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f ≤ Z.L.lift (thr_101 S.X.toTranslatedThresholdFamily P (.t z T x)) := by
    refine le_trans ?_ (mab_100 p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (MatrixMeasure_10.transform_submodule_mono f (Z.G.span_mono_of_nonzero_mem fun t ht _ => ?_))
    have hcard : ((exists_field_extension_of_integral dep T).card : ℝ) ≤ Fintype.card (RelationTerm dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (exists_field_extension_of_integral dep T)
      (fun β => relation_multiplicity_div_pow p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have h_loc_6434 : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx lie_103.le
    have : ((exists_field_extension_of_integral dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (RelationTerm dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ exists_field_extension_of_integral dep T, (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, h_loc_4432, -⟩ := nonproportional_of_distinct_unit_residues p ι dep n a e σ S
  obtain ⟨⟨h_loc_10103, hKM⟩, -, h_loc_15247⟩ := word p ι dep n a e σ S K hK
  have h_le_1759 : thr_101 S.X.toTranslatedThresholdFamily P (.t z T x) ≤ S.X.M P := sup_le inf_le_left h_loc_4432
  have hlift := (len p (RelationTerm dep) _ S.Ω Z.N _ _ _ S.X.toTranslatedThresholdFamily P Z.G _ Z.L _ _ h_le_1759).1
    (hK0.trans le_sup_right) (hK0.trans h_loc_10103) hKM
  have hrel : eta_100 (Z.G.fg_adjoin_and_is_transcendence_basis H) - eta_100 U ≤ Con_101.rel ((Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f) C :=
    valuation_rel_map_comap f (Z.G.fg_adjoin_and_is_transcendence_basis H) C
  have h_le_6833 : Con_101.rel (Z.L.lift (K.eval (thr_101 S.X.toTranslatedThresholdFamily P))) C ≤
      (matrix_list_prod_bound K : ℝ) * (5 * (Fintype.card (RelationTerm dep) : ℝ) / σ) := h_loc_15247
  have hmono := Con_101.rel_monotone_left h_loc_2541 C
  have h_loc_16003 := Con_101.rel_triangle_1 (Z.L.lift (thr_101 S.X.toTranslatedThresholdFamily P (.t z T x)))
    (Z.L.lift (K.eval (thr_101 S.X.toTranslatedThresholdFamily P))) C
  have habs : -(1 / (4 * σ)) ≤
      Con_101.rel (thr_101 S.X.toTranslatedThresholdFamily P (.t z T x)) (K.eval (thr_101 S.X.toTranslatedThresholdFamily P)) -
      Con_101.rel (Z.L.lift (thr_101 S.X.toTranslatedThresholdFamily P (.t z T x)))
        (Z.L.lift (K.eval (thr_101 S.X.toTranslatedThresholdFamily P))) :=
    (abs_le.1 hlift.1).1
  have hlo_101 : 3 / 2 * (Fintype.card (RelationTerm dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (RelationTerm dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((matrix_list_prod_bound K : ℝ) + 1) * (5 * (Fintype.card (RelationTerm dep) : ℝ) / σ) =
      (matrix_list_prod_bound K : ℝ) * (5 * Fintype.card (RelationTerm dep) / σ) + 5 * Fintype.card (RelationTerm dep) / σ := by ring
  linarith

end w_arith.PrimeSumEstimates
