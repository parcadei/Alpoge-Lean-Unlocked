import P.MeasureBoundOfPrimeDecomposition_M57609
import P.TransformSubmoduleMono_M07586
import P.HomogeneousIdealLinearSpecialization_M89801

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial Ari_100 TranslatedThresholdFamily HomogeneousEliminationData polynomial_expression_bound_map_of_monomials exists_bounded_eliminant_of_invariant_family admissible_polynomial_family_estimate elliptic_quotient_parameter transform_germ_unique exists_field_extension_of_integral)
open Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5 (preserves_edge_data measurable_set_level_ge linear_form_right_zero
  linear_form_right_single linear_form_diagonal_single cell_bound_eq_measure_real sum_indicator_mul_eq_sum)

section Sets
variable {B : Type}

private theorem bounded_product_compl_eq_union (P : HomogeneousEliminationData) : P.represents_uniformized_map \ P.BoundedProductRing = P.represents_uniformized_map ∩
    ((⋃ β : B, {ω : Ari_100 B | P.A + P.Δ ≤ elliptic_quotient_parameter ω β}) ∪ ⋃ β : B, {ω : Ari_100 B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [HomogeneousEliminationData.represents_uniformized_map, HomogeneousEliminationData.BoundedProductRing, HomogeneousEliminationData.prime_arithmetic_families, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨wed_100, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (wed_100 β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem bounded_product_subset_represents (P : HomogeneousEliminationData) : (P.BoundedProductRing : Set (Ari_100 B)) ⊆ P.represents_uniformized_map :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section h_arg_1154
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}

private theorem action_fixes_matrix_data (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, eta_100 (g S) = eta_100 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.matrix_submodule P) = X.matrix_submodule P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → preserves_edge_data X.C g {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} := fun s t c h =>
    ⟨measurable_set_level_ge s t c, by rw [← X.value_zero_eq_one, hg, X.fix z s t c h]⟩
  have v : ∀ β c, preserves_edge_data X.C g {ω | c ≤ elliptic_quotient_parameter ω β} := fun β c => by
    simpa only [linear_form_diagonal_single] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, preserves_edge_data X.C g {ω : Ari_100 B | c ≤ (ω β).2} := fun β c => by
    simpa only [linear_form_right_single] using level 0 (Pi.single β 1) c zero_le
  have M : preserves_edge_data X.C g P.represents_uniformized_map := by
    have : P.represents_uniformized_map = ⋂ β : B, ({ω : Ari_100 B | P.A ≤ elliptic_quotient_parameter ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [HomogeneousEliminationData.represents_uniformized_map]
    rw [this]
    exact .nonempty_closed_convex_intersection fun β => (v β P.A).intertwining_of_right_inverse (x β 0)
  have K : preserves_edge_data X.C g (P.represents_uniformized_map \ P.BoundedProductRing) := by
    rw [bounded_product_compl_eq_union]
    exact M.intertwining_of_right_inverse ((preserves_edge_data.auxiliary_bounds_of_cover fun β => v β _).homogeneous_ideal_linear_specialization (preserves_edge_data.auxiliary_bounds_of_cover fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem measure_eq_measure_inter_bounded_ring (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) {E : Set (Ari_100 B)}
    (hE : MeasurableSet E) :
    eta_100 (X.C.cell E ⊓ X.M P) - eta_100 (X.C.cell E ⊓ X.matrix_submodule P) = (admissible_polynomial_family_estimate j κ).real (E ∩ P.BoundedProductRing) := by
  have hM := P.measurable_set_arithmetic_family (B := B)
  have hK := hM.diff (P.measurable_set_bounded_product_ring (B := B))
  rw [TranslatedThresholdFamily.M, TranslatedThresholdFamily.matrix_submodule, ← X.C.cell_inter _ _ hE hM, ← X.C.cell_inter _ _ hE hK,
    cell_bound_eq_measure_real X (hE.inter hM), cell_bound_eq_measure_real X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (bounded_product_subset_represents P))
      (hE.inter P.measurable_set_bounded_product_ring)]
  ring

private theorem measure_level_set_comparison (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    eta_100 (X.Y z s t c ⊓ X.M P) - eta_100 (X.Y z s t c ⊓ X.matrix_submodule P) =
      (admissible_polynomial_family_estimate j κ).real ({ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω} ∩ P.BoundedProductRing) := by
  obtain ⟨g, len, hg, hM, hK⟩ := action_fixes_matrix_data X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.value_zero_eq_one]
  exact measure_eq_measure_inter_bounded_ring X P (measurable_set_level_ge s t c)
end h_arg_1154

private theorem injective_of_is_unit_endomorphism {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (preserves_product_and_polynomial p)}
    {f : M.toint_102.admissible_endomorphisms} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.toint_102.admissible_endomorphisms).1) fun x => ?_
  calc (↑u⁻¹ : M.toint_102.admissible_endomorphisms).1 ((u : M.toint_102.admissible_endomorphisms).1 x)
      = ((↑u⁻¹ * ↑u : M.toint_102.admissible_endomorphisms)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem prime_measure_polynomial_estimate : measured_polynomial_condition := by
  intro _ shift len linear_functional_bound_of_thresholds nonproportional_of_distinct_unit_residues p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (Pri_101.PolynomialElimination_2.RelationTerm dep)
  set P := idempotent_glue_mul b n a e σ
  obtain ⟨h_loc_11628, h_loc_4432, -⟩ := nonproportional_of_distinct_unit_residues p ι dep n a e σ S
  have hKM : S.X.matrix_submodule P ≤ S.X.M P := h_loc_11628.trans h_loc_4432
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    injective_of_is_unit_endomorphism ((shift p ι dep S.Z.toPolynomialMonodromyData).2 _ (hd.aeval_sum_eq_zero_iff_coeff z))
  set U := exists_field_extension_of_integral dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (Pri_101.PolynomialElimination_2.RelationTerm dep → ℕ) :=
    {t | ∑ β ∈ U, (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (exists_bounded_eliminant_of_invariant_family U) 0 c
  have hQ : (S.Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f ≤ S.Z.L.lift Y := by
    refine (Sub.transform_submodule_galois_connection f).l_le (S.Z.G.functional_sub_le_of_replacement fun t ht => (Sub.transform_submodule_galois_connection f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - relation_multiplicity_div_pow p t β) +
        ∑ β ∈ U, (relation_multiplicity_div_pow p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have h_le_928 : S.Z.L.lift Y ≤ S.Z.L.lift (thr_101 S.X.toTranslatedThresholdFamily P (.t z T θ)) := by
    rw [← S.Z.L.lift_inf_sup Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le h_loc_11628)
  simp only [ThresholdEliminationBounds.lifted_constraint_subspace, thr_101]
  refine ⟨sup_le (hQ.trans h_le_928) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (transform_germ_unique dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toTranslatedThresholdFamily P S.Z.G (relation_multiplicity_div_pow p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.matrix_submodule P) (S.X.Pol_101 P) (sup_le inf_le_right hKM)).1 le_sup_right h_loc_11628 h_loc_4432).2
  have join : Y ⊓ S.X.M P ⊔ S.X.matrix_submodule P ⊔ S.X.Pol_101 P = S.X.M P ⊓ Y ⊔ S.X.Pol_101 P := by
    rw [sup_assoc, sup_eq_right.2 h_loc_11628, inf_comm]
  rw [join, S.Z.L.lift_inf_sup] at two
  have h_loc_16661 := (S.Z.L.length Y).2
  have h_loc_1496 := measure_level_set_comparison S.X.toTranslatedThresholdFamily P (fun β => z β.1.1) (exists_bounded_eliminant_of_invariant_family U) 0 c
  set E' := {ω : Ari_100 (Pri_101.PolynomialElimination_2.RelationTerm dep) | c + 9 * U.card ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family U) 0 ω}
  have mE' : MeasurableSet E' := measurable_set_level_ge _ _ _
  have h_loc_12873 := (S.Z.L.length (S.X.C.cell E')).1
  have h_loc_20131 := measure_eq_measure_inter_bounded_ring S.X.toTranslatedThresholdFamily P mE'
  have sums_1 : ∀ ω : Ari_100 (Pri_101.PolynomialElimination_2.RelationTerm dep), polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [linear_form_right_zero, sum_indicator_mul_eq_sum]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.fg_adjoin_and_is_transcendence_basis H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.span_mono_of_nonzero_mem fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, h_loc_8553⟩ := ht
    have coefficient_linear_map_3 : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← sums_1]; exact hω
    have theta_addition_condition_of_plane_curve : ∀ β ∈ U, relation_multiplicity_div_pow p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (h_loc_8553 β)).1
      simp only [HomogeneousEliminationData.y] at this
      linarith
    have total := Finset.sum_le_sum theta_addition_condition_of_plane_curve
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have h_loc_4756 : eta_100 ((S.Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f) = eta_100 (S.Z.G.fg_adjoin_and_is_transcendence_basis H) :=
    MatrixMeasure_10.measure_map_injective inj _
  have h_loc_11784 := ratio_multiplier_mono hsub
  have h_loc_16055 := linear_functional_bound_of_thresholds _ (transform_germ_unique dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family U) 0 ω} ∩ P.BoundedProductRing ⊆ (E' ∩ P.BoundedProductRing) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have h_loc_10146 : c ≤ polynomial_expression_bound_map_of_monomials (exists_bounded_eliminant_of_invariant_family U) 0 ω := hω
      rw [sums_1] at h_loc_10146 deep
      exact .inr ⟨h_loc_10146, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have exi_200 := Con_101.rel_triangle_1 (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.Pol_101 P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.Pol_101 P)) ((S.Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f ⊔ S.Z.L.lift (S.X.Pol_101 P))
  have sup := Con_101.rel_finset_sup_le_integral (S.Z.L.lift Y) ((S.Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f) (S.Z.L.lift (S.X.Pol_101 P))
  have h_loc_22539 : Con_101.rel (S.Z.L.lift Y) ((S.Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f) =
      eta_100 (S.Z.L.lift Y) - eta_100 ((S.Z.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f) := by
    rw [Con_101.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end w_arith.PrimeSumEstimates
