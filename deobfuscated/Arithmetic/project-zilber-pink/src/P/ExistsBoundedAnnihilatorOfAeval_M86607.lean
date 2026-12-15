import P.ExistsUniformTraceBound_M96703
import P.NormalizedWeightCoordinates_M71329
import P.ExistsFactorialUnitThreshold_M26471
import P.WittCoordinateLift_M45598
import P.EventualLinearChangeHeightCriterion_M46262

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index finite_scale_index.RankedValueSpace PolynomialMethods.Y
theorem dependent_map_iff {R R' : ℕ} {z : ℂ} (h : is_dependent_over_set R z) (l : R ≤ R') : is_dependent_over_set R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Int.ofNat_le.2 l), h.2.2.2⟩
theorem summable_norm_exp_terms {n R R' : ℕ} {L : IntegralLieBracket n} (h : projective_point_field_condition L R) (l : R ≤ R') : projective_point_field_condition L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
def norm_sq_mul_pow_le_sum_of_squares {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
class LocalScaleSystem extends Sc where
  differential_valuations_of_series_eval : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s K N}, integral_matrix_polynomial_bound.IntegerRingDomain C s K N → BoundedCoefficientFamily
  has_deriv_at_linear_exp_action : IsHypersurfacePresentation → BoundedCoefficientFamily
  lc : DerivationEmbeddingInvariance → IsHypersurfacePresentation → BoundedCoefficientFamily
  mul_mem_both : ∀ S D R, (lc S D).p R → (S.C D).r 3 ≤ R ∧ is_dependent_over_set R ((S.C D).ζ 3)
instance : Sized_1 ℂ := ⟨fun z => ⟨(is_dependent_over_set · z), dependent_map_iff⟩⟩
instance (n : ℕ) : Sized_1 (IntegralLieBracket n) := ⟨fun L => ⟨projective_point_field_condition L, summable_norm_exp_terms⟩⟩
instance (D : IsHypersurfacePresentation) : Sized_1 D.LevelIndexedCoordinateFamily := ⟨fun C => WeightedIrreducibilityBounds (C.r 3)⟩
instance : Sized_1 (IntermediateField ℚ ℂ) := ⟨fun E => .reindex_bounded_family fun R => ∃ ζ, is_dependent_over_set R ζ ∧ E = .adjoin ℚ {ζ}⟩
instance (n l : ℕ) : Sized_1 (multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l) := ⟨fun H => WeightedIrreducibilityBounds H.L⟩
instance : Sized_1 integral_matrix_polynomial_bound.ValuativeRankOneBounds := ⟨fun s => WeightedIrreducibilityBounds s.L⟩
instance : Sized_1 HomogeneousMonomialCircuit := ⟨fun s => WeightedIrreducibilityBounds s.s⟩
variable [LocalScaleSystem] {S : BoundedCoefficientFamily} {i j k R : ℕ}
instance : Sized_1 IsHypersurfacePresentation := ⟨fun D => (BoundedCoefficientFamily.reindex_bounded_family (HeightGrowthBounds D)).eve_100 (LocalScaleSystem.has_deriv_at_linear_exp_action D)⟩
instance {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (s K N) : Sized_1 (integral_matrix_polynomial_bound.IntegerRingDomain C s K N) := ⟨LocalScaleSystem.differential_valuations_of_series_eval⟩
instance {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) : Sized_1 (LocalSubgroupData D C) := ⟨fun g => (WeightedIrreducibilityBounds g.toHomogeneousMonomialCircuit).eve_100 ((WeightedIrreducibilityBounds g.H₀).eve_100 ((WeightedIrreducibilityBounds g.P₀).eve_100 ((WeightedIrreducibilityBounds g.N₀).eve_100
  (.all fun a : g.𝒢 => WeightedIrreducibilityBounds a.1))))⟩
def CompatibleTorsionAction (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) : BoundedCoefficientFamily := LocalScaleSystem.lc S D

theorem ackermann_le_tuple_bound (k R : ℕ) : A k R ≤ complex_scalar_tuple_condition k R := (ack_mono_right 6 : Monotone (ack 6)).iterate_le_of_le Sc.le k R
theorem root_coroot_comap_bound (R : ℕ) : ContainsSpecialLinear_1 (complex_scalar_tuple_condition 2 R) := (has_normalized_inverse_data.bounded_projection_nat_cast (S := .top) (a := 65536)).le R trivial
theorem generated_subring_le (j R : ℕ) : A j (complex_scalar_tuple_condition 2 R) ≤ complex_scalar_tuple_condition (j + 2) R := (ackermann_le_tuple_bound j _).trans (iterate_add_2 j 2 R).ge
theorem normalized_inverse_data_comp {T U : BoundedCoefficientFamily} (j : ℕ) (h : ∀ R, ContainsSpecialLinear_1 R → T.p R → U.p (A j R)) [x : has_normalized_inverse_data S T i] : has_normalized_inverse_data S U (Nat.add (Nat.add j 2) i) :=
  ⟨fun R s => U.mono (h _ (root_coroot_comap_bound _) (T.mono (x.le R s) (le_expanded_bound_of_level_le 2 _))) ((generated_subring_le j _).trans (iterate_add_2 (j + 2) i R).ge)⟩
theorem exi_101 {β : Type} {F : β → BoundedCoefficientFamily} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinear_1 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : determinant_product_equations S k F P :=
  .reindex_bounded_family o fun R s => (h _ (root_coroot_comap_bound R) (S.mono s (le_expanded_bound_of_level_le 2 R))).imp fun c h => ⟨(F c).mono h.1 ((generated_subring_le j R).trans (valuation_bound_mono_3 Le.le le_rfl)), h.2⟩
theorem determinant_product_of_degree {β γ : Type} {F : β → BoundedCoefficientFamily} {G : γ → BoundedCoefficientFamily} {P : β → γ → Prop} (j : ℕ) (o : ∃ c d, P c d)
    (h : ∀ R, ContainsSpecialLinear_1 R → S.p R → ∃ c, (F c).p (A j R) ∧ ∃ d, (G d).p (A j R) ∧ P c d) [Le (Nat.add j 2) k] :
    determinant_product_equations S k F fun c => determinant_product_equations S k G (P c) := by
  obtain ⟨c, a, b⟩ := (exi_101 (S := S) (k := k) (F := fun x : β × γ => (F x.1).eve_100 (G x.2)) (P := fun x => P x.1 x.2) j
    (let ⟨c, d, h⟩ := o; ⟨(c, d), h⟩) fun R b s => let ⟨c, u, d, v, w⟩ := h R b s; ⟨(c, d), ⟨u, v⟩, w⟩).ex
  exact .intro c.1 (b := ⟨fun R s => (a.le R s).1⟩) (.intro c.2 (b := ⟨fun R s => (a.le R s).2⟩) b)
theorem weighted_basis_extension_bound {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {P : ℕ → Prop} (o : ∃ c, P c) (h : growth_subalgebra.Sc R H.L → 99 ≤ R → ∃ c ≤ growth_subalgebra.CompatibleLevelOperators R j, P c) (b : ContainsSpecialLinear_1 R)
    (s : ((WeightedIrreducibilityBounds n).eve_100 ((WeightedIrreducibilityBounds l).eve_100 (WeightedIrreducibilityBounds H))).p R) (e : j < 99 := by decide) : ∃ c : ℕ, (WeightedIrreducibilityBounds c).p (A 1 R) ∧ P c :=
  (h s.2.2 (growth_subalgebra.lower_bound_of_contains_special_linear b)).imp fun _ h => ⟨h.1.trans (growth_subalgebra.refinement_bound_le b (e.trans_le (growth_subalgebra.lower_bound_of_contains_special_linear b))), h.2⟩
theorem graded_fraction_generators_exist : GradedFractionGenerators (A 9) := ⟨(ack_mono_right 6 : Monotone (ack 6)).iterate 9, fun _ => le_rfl⟩
theorem determinant_equations_of_frame {X : Prop} {P} {e : X = growth_subalgebra.box_parametrization_principle P} (o : X) (h : growth_subalgebra.Non_101 (A 9) X e) [Le 11 k] (n l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l) (σ : growth_subalgebra.Std H) :
    determinant_product_equations ((WeightedIrreducibilityBounds n).eve_100 ((WeightedIrreducibilityBounds l).eve_100 ((WeightedIrreducibilityBounds H).eve_100 S))) k WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ Λ, P H c Λ :=
  exi_101 9 ((e ▸ o) n l H σ) fun R b s => h n l H σ R b s.2.2.1
theorem determinant_product_equations_finite {α : Type} {T : α → BoundedCoefficientFamily} {P : α → ℕ → Prop} {s : Set α} (f : s.Finite) (h : ∀ a, determinant_product_equations (T a) j WeightedIrreducibilityBounds (P a))
    (b : ∀ a ∈ s, has_normalized_inverse_data S (T a) i) : determinant_product_equations S (Nat.add j i) WeightedIrreducibilityBounds fun c => ∀ a ∈ s, ∃ c' ≤ c, P a c' :=
  .intro (f.toFinset.sup fun a => (h a).choose) (b := ⟨fun R t => Finset.sup_le fun a m =>
    have := b a (f.mem_toFinset.1 m); (has_normalized_inverse_data.measure_singleton_eq_zero (U := T a) (i := j) (T := WeightedIrreducibilityBounds (h a).choose)).le R t⟩) fun a m =>
    ⟨_, Finset.le_sup (f := fun a => (h a).choose) (f.mem_toFinset.2 m), (h a).chosen_determinant_solution_spec⟩
theorem finite_upper_bound_equations {α : Type} [Sized_1 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i)
    [h : ∀ a, has_normalized_inverse_data (S.eve_100 (WeightedIrreducibilityBounds a)) (WeightedIrreducibilityBounds (c a)) j] : determinant_product_equations S (Nat.add j i) WeightedIrreducibilityBounds fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (le_expanded_bound_of_level_le i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (iterate_add_2 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem analytic_matrix_criterion {β γ : Type} {F : β → BoundedCoefficientFamily} {G : γ → BoundedCoefficientFamily} {P : β → γ → Prop} (h : determinant_product_equations S k F fun c => determinant_product_equations S k G (P c)) :
    ∃ c, EtaleSolution S (F c) k ∧ ∃ d, EtaleSolution S (G d) k ∧ P c d := h.ex.imp fun _ h => ⟨h.1, h.2.ex⟩
instance {α : Type} [Fintype α] [has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card α + 1)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card (Option α))) i :=
  .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (Fintype.card α + 1)) fun _ h => Fintype.card_option.trans_le h
section
variable {n : ℕ} {L : IntegralLieBracket n} [has_normalized_inverse_data S (WeightedIrreducibilityBounds L) i]
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds L.c) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds L) fun _ h a b c => Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2 a b c)
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds (scaled_mul_mem_filtration L ℤ).det) (Nat.add (Nat.add 1 2) i) := normalized_inverse_data_comp (T := WeightedIrreducibilityBounds L) 1 fun _ b h =>
  ((growth_subalgebra.separating_projections_det (growth_subalgebra.lower_bound_of_contains_special_linear b) h.1 (growth_subalgebra.Sc.scaled_mul_mem_filtration h)).exists_ring_maps_with_nilpotent_images (k := 2) (growth_subalgebra.lower_bound_of_contains_special_linear b) (by nlinarith [growth_subalgebra.lower_bound_of_contains_special_linear b])).trans
    (growth_subalgebra.refinement_bound_le b ((by decide : 2 < 99).trans_le (growth_subalgebra.lower_bound_of_contains_special_linear b)))
end
section
variable {D : IsHypersurfacePresentation} [has_normalized_inverse_data S (WeightedIrreducibilityBounds D) i]
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds D.L) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds D) fun _ ⟨⟨_, l, h⟩, _⟩ => summable_norm_exp_terms h.2.1 l
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds D.n) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds D.L) fun _ h => h.1
end
instance {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds C) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (C.r 3)) i := x
instance {Z : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} [has_normalized_inverse_data S (CompatibleTorsionAction Z D) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Z.C D)) i := .eval_inclusion_eq_comp_map (T := CompatibleTorsionAction Z D) fun _ h => (LocalScaleSystem.mul_mem_both _ _ _ h).1
instance {Z : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} [has_normalized_inverse_data S (CompatibleTorsionAction Z D) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds ((Z.C D).ζ 3)) i := .eval_inclusion_eq_comp_map (T := CompatibleTorsionAction Z D) fun _ h => (LocalScaleSystem.mul_mem_both _ _ _ h).2
instance {z : ℂ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds z) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (IntermediateField.adjoin ℚ {z})) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds z) fun R h => ⟨R, le_rfl, z, h, rfl⟩
def has_matrix_derivative_at : Prop := determinant_product_equations .top (arithmetic_function_family_of_intertwining 1) WeightedIrreducibilityBounds (norm_sq_mul_pow_le_sum_of_squares fun h : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis => h)
instance {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds H) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds H.L) i := x
section
variable {s : HomogeneousMonomialCircuit} [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds s) i]
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds s.s) i := x
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds s.H) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds s) fun _ h => show projective_point_field_condition s.H.L _ from s.hH.2.1 ▸ h
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds s.l) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds s) fun _ h => (growth_subalgebra.index_le_size s.hH.1).trans h.1
end
section
variable {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds s) i]
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds s.N) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds s) fun _ h => h.1
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds s.L) i := x
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds s.m) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds s.N) fun _ h => le_trans (by
  simpa using (Fintype.card_congr s.low).trans_le (Fintype.card_subtype_le _)) h
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {g : LocalSubgroupData D C} [has_normalized_inverse_data S (WeightedIrreducibilityBounds g) i]
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds g.toHomogeneousMonomialCircuit) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds g) fun _ h => h.1
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds g.N₀) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds g) fun _ h => h.2.2.2.1
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds g.r) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds g.N₀) fun _ h => (Nat.le_of_dvd g.matrix_specialization_of_nonzero_coord.2.1 ((dvd_mul_left _ _).trans g.matrix_specialization_of_nonzero_coord.2.2.1)).trans h
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds g.H₀) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds g) fun _ h => h.2.1
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds g.l₀) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds g.H₀) fun _ h => (growth_subalgebra.index_le_size g.exists_generators_and_derivations.1).trans h.1
instance : has_normalized_inverse_data S (WeightedIrreducibilityBounds g.P₀) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds g) fun _ h => h.2.2.1
theorem normalized_inverse_of_mem_1 {a} (m : a ∈ g.𝒢) : has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds g) fun _ h => h.2.2.2.2 ⟨a, m⟩

end PolynomialMethods.ArithmeticPolynomial_4
