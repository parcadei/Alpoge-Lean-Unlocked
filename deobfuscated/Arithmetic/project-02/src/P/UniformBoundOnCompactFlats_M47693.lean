module
public import P.FieldVectorMatrixCondition_M92795
public import P.FiberIffExistsEtaleSolution_M99656
public import P.AevalSmulOfIsHomogeneous_M20489

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace polynomial_bound_reduction

def chart_vanishing_ideal_1 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span (insert (MvPolynomial.X b - 1) (Set.range σ))

def quotient_evaluation_at_solution {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type} [CommRing R]
    [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0) :
    MvPolynomial (Fin (n + 1)) k ⧸ chart_vanishing_ideal_1 σ b →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    have hle : chart_vanishing_ideal_1 σ b ≤ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] R) := by
      rw [chart_vanishing_ideal_1, Ideal.span_le]
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.2 (by simp [hxb])
      · exact RingHom.mem_ker.2 (hx j)
    exact RingHom.mem_ker.1 (hle ha)

theorem normalized_aeval_relation {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type}
    [CommRing R] [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0)
    (p : MvPolynomial (Fin (n + 1)) k) : quotient_evaluation_at_solution σ b x hxb hx (Ideal.Quotient.mk _ p) = aeval x p :=
  rfl

theorem chart_quotient_relations {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    (Ideal.Quotient.mk (chart_vanishing_ideal_1 σ b) (MvPolynomial.X b) = 1) ∧
      ∀ j, aeval (fun l => Ideal.Quotient.mk (chart_vanishing_ideal_1 σ b) (MvPolynomial.X l)) (σ j) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← map_one (Ideal.Quotient.mk (chart_vanishing_ideal_1 σ b)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← PolynomialFiberCharts.quotient_aeval, aeval_X_left_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

theorem uniform_bound_on_compact_flats {T : PolynomialGroupFunctor ρ} (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) {t : ℕ} (E : AdditiveGroupFunctorLift T t)
    (b : Fin (r + 1)) : ∃ (m : ℕ) (g a : Fin m → MvPolynomial (Fin (r + 1)) k),
      (∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
        ∑ i, aeval x (a i) * aeval x (g i) = 1) ∧
      ∀ i (R : Type) [CommRing R] [Algebra k R] (P : T.WittCoordinateLift R) (x : Fin (r + 1) → R), T.EtaleSolution P b x →
        IsUnit (aeval x (g i)) → ∃ Q : E.WittCoordinateLift R, E.proj Q = P := by
  classical
  obtain ⟨h_arg_9331, hx₀⟩ := chart_quotient_relations ρ b
  obtain ⟨P₀, hP₀⟩ := T.exists_etale_solution (hT b) h_arg_9331 hx₀
  obtain ⟨s, hs, hQ⟩ := E.lift P₀
  obtain ⟨t', polynomial_criterion_of_level_bounds, mem_base_of_mem_dvr_localizations⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hs)
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 mem_base_of_mem_dvr_localizations
  let e := t'.equivFin
  refine ⟨t'.card, fun i => (Ideal.Quotient.mk_surjective (e.symm i).1).choose,
    fun i => (Ideal.Quotient.mk_surjective (c (e.symm i))).choose, ?_, ?_⟩
  · intro R _ _ x hxb hx
    have key : ∀ p, aeval x p = quotient_evaluation_at_solution ρ b x hxb hx (Ideal.Quotient.mk _ p) := fun p => rfl
    simp only [key, (Ideal.Quotient.mk_surjective _).choose_spec]
    rw [← map_one (quotient_evaluation_at_solution ρ b x hxb hx), ← hc, map_sum]
    simp only [smul_eq_mul, map_mul]
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  · intro i R _ _ P x hx hu
    obtain ⟨hxb, h_lt_1343⟩ := T.etale_solution_reindex_iff hx
    obtain ⟨Q, hQ'⟩ := hQ _ (polynomial_criterion_of_level_bounds (e.symm i).2)
    have exi_115 : IsUnit (quotient_evaluation_at_solution ρ b x hxb h_lt_1343 (e.symm i).1) := by
      rw [← (Ideal.Quotient.mk_surjective (e.symm i).1).choose_spec, normalized_aeval_relation]
      exact hu
    let φ := IsLocalization.Away.liftAlgHom (S := Localization.Away (e.symm i).1) _ exi_115
    have hφ : φ.comp (IsScalarTower.toAlgHom k _ (Localization.Away (e.symm i).1)) =
        quotient_evaluation_at_solution ρ b x hxb h_lt_1343 := by
      ext a
      simp [φ, IsLocalization.Away.liftAlgHom_apply]
    refine ⟨E.map φ Q, ?_⟩
    rw [E.proj_map, hQ', T.map_map, hφ]
    have h := T.etale_solution_map_iff (quotient_evaluation_at_solution ρ b x hxb h_lt_1343) hP₀
    have hxx : (fun l => quotient_evaluation_at_solution ρ b x hxb h_lt_1343 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = x :=
      funext fun l => by rw [normalized_aeval_relation, aeval_X]
    rw [hxx] at h
    exact T.ext h hx

def transport_additive_lift (F : PolynomialFiberCharts ρ) (hρ : Homogeneous_1 ρ) {T : PolynomialGroupFunctor ρ} (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) {t : ℕ}
    (E : AdditiveGroupFunctorLift T t) : AdditiveGroupFunctorLift (F.group hρ T hT) t where
  WittCoordinateLift := E.WittCoordinateLift
  group := E.group
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  proj := E.proj
  proj_map := E.proj_map
  witt_transform_of_linear_independent := E.witt_transform_of_linear_independent
  map_units_compatibility := E.map_units_compatibility
  algebra_map_injective h := E.algebra_map_injective h
  exact := E.exact
  lift := E.lift

theorem etale_chart_unit_condition (F : PolynomialFiberCharts ρ) (hρ : Homogeneous_1 ρ) {T : PolynomialGroupFunctor ρ} (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j)
    {t : ℕ} (E : AdditiveGroupFunctorLift T t)
    (hE : ∀ d (R : Type) [CommRing R] [Algebra k R] (P : T.WittCoordinateLift R) (x : Fin (r + 1) → R), T.EtaleSolution P (F.exists_chart_for_parameter_fiber d) x →
      IsUnit (aeval x (F.Φ d)) → ∃ Q : E.WittCoordinateLift R, E.proj Q = P) :
    (transport_additive_lift F hρ hT E).field_vector_matrix_condition := by
  intro d
  obtain ⟨h_diff_64, hz⟩ := chart_quotient_relations F.cubic_splitting_height_estimate d
  obtain ⟨P₀, hP₀⟩ := (F.group hρ T hT).exists_etale_solution trivial h_diff_64 hz
  obtain ⟨-, x, u, hx, hzu⟩ := id hP₀
  have hu : IsUnit (aeval x (F.Φ d)) := IsUnit.of_mul_eq_one_right u (by rw [← hzu d]; exact h_diff_64)
  obtain ⟨Q₀, h_monic_37⟩ := hE d _ P₀ x hx hu
  refine ⟨fun R _ _ z => E.map (quotient_evaluation_at_solution F.cubic_splitting_height_estimate d z.1 z.2.1 z.2.2) Q₀, ?_, ?_⟩
  · intro R _ _ z
    change (F.group hρ T hT).EtaleSolution (E.proj (E.map _ Q₀)) d z.1
    rw [E.proj_map, h_monic_37]
    have h := (F.group hρ T hT).etale_solution_map_iff (quotient_evaluation_at_solution F.cubic_splitting_height_estimate d z.1 z.2.1 z.2.2) hP₀
    have h_loc_20426 : (fun l => quotient_evaluation_at_solution F.cubic_splitting_height_estimate d z.1 z.2.1 z.2.2 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = z.1 :=
      funext fun l => by rw [normalized_aeval_relation, aeval_X]
    rw [h_loc_20426] at h
    exact h
  · intro R S _ _ _ _ f z y hzy
    change E.map f (E.map _ Q₀) = E.map _ Q₀
    rw [E.map_map]
    have hcomp : f.comp (quotient_evaluation_at_solution F.cubic_splitting_height_estimate d z.1 z.2.1 z.2.2) = quotient_evaluation_at_solution F.cubic_splitting_height_estimate d y.1 y.2.1 y.2.2 := by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, normalized_aeval_relation, aeval_X, hzy l]
    rw [hcomp]

theorem chart_identity_of_normalized_coordinates {T : PolynomialGroupFunctor ρ} {m : Fin (r + 1) → ℕ} (a g : ∀ b, Fin (m b) → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ b (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a b i) * aeval x (g b i) = 1) : Nonempty (Σ b, Fin (m b)) := by
  obtain ⟨j, x, hx⟩ := T.cover (0 : T.WittCoordinateLift k)
  obtain ⟨hxj, h_lt_1343⟩ := T.etale_solution_reindex_iff hx
  have h := hga j k x hxj h_lt_1343
  rcases Nat.eq_zero_or_pos (m j) with h0 | h0
  · haveI : IsEmpty (Fin (m j)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h zero_ne_one
  · exact ⟨⟨j, ⟨0, h0⟩⟩⟩

end polynomial_bound_reduction

theorem AdditiveGroupFunctorLift.smooth_polynomial_group_lift (hρ : Homogeneous_1 ρ) {T : PolynomialGroupFunctor ρ} (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) {t : ℕ}
    (X : AdditiveGroupFunctorLift T t) :
    ∃ (r₁ n₁ : ℕ) (ρ₁ : Fin n₁ → MvPolynomial (Fin (r₁ + 1)) k) (T₁ : PolynomialGroupFunctor ρ₁) (X₁ : AdditiveGroupFunctorLift T₁ t)
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.WittCoordinateLift R ≃+ X₁.WittCoordinateLift R), Homogeneous_1 ρ₁ ∧ (∀ j, T₁.AnalyticGroupCoordinatesAtOne j) ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.WittCoordinateLift R),
        φ S (X.map f P) = X₁.map f (φ R P)) ∧ X₁.field_vector_matrix_condition := by
  choose m g a hga hlift using polynomial_bound_reduction.uniform_bound_on_compact_flats hT X
  obtain ⟨F, hF⟩ := uniform_chart_polynomial_identity hρ g a hga (polynomial_bound_reduction.chart_identity_of_normalized_coordinates (T := T) a g hga)
  refine ⟨F.r₁, F.polynomial_data_card, F.cubic_splitting_height_estimate, F.group hρ T hT, polynomial_bound_reduction.transport_additive_lift F hρ hT X,
    fun R _ _ => AddEquiv.refl _, F.homogeneous_cubic_splitting hρ, fun _ => trivial, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  refine polynomial_bound_reduction.etale_chart_unit_condition F hρ hT X fun d R _ _ P x hx hu => ?_
  obtain ⟨i, hi⟩ := hF d
  obtain ⟨h, hh⟩ := hi R x (T.etale_solution_reindex_iff hx).1
  exact hlift _ i R P x hx (isUnit_of_mul_isUnit_left (hh ▸ hu))

end Corollaries_1.LogCotangent_1
