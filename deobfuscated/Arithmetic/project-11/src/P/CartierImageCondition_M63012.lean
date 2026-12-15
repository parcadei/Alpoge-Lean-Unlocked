import P.MemWeightFiltrationMono_M23824

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def map_relation_term_1 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : RelationTerm fun _ : σ => n) : RelationTerm fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

private theorem relation_term_map_injective {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (map_relation_term_1 n e) := fun v w h => by
  have h₁ := congrArg (fun u : RelationTerm fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : RelationTerm fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem relation_term_reindex (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : Mat_100 fun _ : σ => n) : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain (map_relation_term_1 n e) a) = finrank_adjoin_le_card_of_galois_labels p (ω ∘ e) a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index
    (h := fun (i : RelationTerm fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * exists_monic_division_degree_bound p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem exists_support_preimage_of_rename {R : Type} [CommRing R] {σ ι : Type} {n : ℕ}
    {e : σ → ι} (he : Function.Injective e) {A : MvPolynomial (RelationTerm fun _ : σ => n) R}
    {b : Mat_100 fun _ : ι => n} (hb : b ∈ (rename (map_relation_term_1 n e) A).support) :
    ∃ a ∈ A.support, b = Finsupp.mapDomain (map_relation_term_1 n e) a := by
  classical
  rw [support_rename_of_injective (relation_term_map_injective he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem rename_mem_weight_filtration_of_le {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : IntegralPolynomialModel.polynomial_coordinate_index K n σ} (hA : A ∈ weight_filtration_1 p _ K (ω ∘ e) γ) : rename (map_relation_term_1 n e) A ∈ weight_filtration_1
        p _ K ω γ := by
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename he hb
  rw [relation_term_reindex]
  exact mem_iff_support_weight_le.1 hA a ha

private theorem rename_mem_weighted_submodule_1 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : IntegralPolynomialModel.polynomial_coordinate_index K n σ} (hA : A ∈ weighted_polynomial_submodule_1 p _ K (ω ∘ e) γ) : rename (map_relation_term_1 n e) A ∈ weighted_polynomial_submodule_1
        p _ K ω γ := by
  refine mem_filtration_iff_support.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename he hb
  rw [relation_term_reindex]
  exact mem_filtration_iff_support.1 hA a ha

omit [Fact p.Prime] in
private theorem universal_polynomial_coeff_reindex {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (map_relation_term_1 n e) ((exists_universal_support_polynomial p (fun _ : σ => n) R s).coeff j) =
      (exists_universal_support_polynomial p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
private theorem map_universal_support_coeff {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ)
    (j : ℕ) : MvPolynomial.map g ((exists_universal_support_polynomial p (fun _ : σ => n) R s).coeff j) =
      (exists_universal_support_polynomial p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem model_map_eq_rename (e : σ → ι) : IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e = rename (map_relation_term_1 n e) := by
  refine algHom_ext fun v => ?_
  have wed_100 : v.1.2 < n := v.2
  simp only [IntegralPolynomialModel.torus_approximation_of_linear_maps, ev, aeval_X, rename_X, exists_universal_support_polynomial, WittVector.coeff_mk, wed_100, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem eval_reindex_relation_terms {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : WittCoordinateLift p ι S)
    (A : IntegralPolynomialModel.polynomial_coordinate_index K n σ) : ev K _ x (rename (map_relation_term_1 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

private theorem witt_rename_ev {κ : Type} (e : σ → ι) (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n σ)) (F :
    IntegralPolynomialModel.polynomial_coordinate_index K n κ) :
    IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e (ev K _ r F) =
      ev K _ (fun i => WittVector.map (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e).toRingHom (r i)) F := by
  have key : (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i =>
        WittVector.map (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

private def rename_polynomial_tower (e : σ → ι) :
    Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n σ)
        (fun _ : σ => n) →+* Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) (fun _ : ι => n) :=
  (rename (R := IntegralPolynomialModel.polynomial_coordinate_index K n ι) (map_relation_term_1 n e)).toRingHom.comp
    (MvPolynomial.map (rename (R := K) (map_relation_term_1 n e)).toRingHom)

private theorem rename_polynomial_tower_compatibility (e : σ → ι) (A : IntegralPolynomialModel.polynomial_coordinate_index K n σ) :
    eventually_distance_bound_of_rationality p _ K (rename (map_relation_term_1 n e) A) = rename_polynomial_tower K e (eventually_distance_bound_of_rationality p _ K A) := by
  have h₁ (s : σ) : WittVector.map (rename_polynomial_tower K e)
      (WittCoordinateLift.map (C : IntegralPolynomialModel.polynomial_coordinate_index K n σ →+* Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n σ)
          (fun _ : σ => n)) (exists_universal_support_polynomial p (fun _ : σ => n) K) s) =
      WittCoordinateLift.map (C : IntegralPolynomialModel.polynomial_coordinate_index K n ι →+* Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι)
          (fun _ : ι => n)) (exists_universal_support_polynomial p (fun _ : ι => n) K)
        (e s) := by
    ext j
    simp only [WittCoordinateLift.map, WittVector.map_coeff, rename_polynomial_tower, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, rename_C, universal_polynomial_coeff_reindex]
  have h₂ (s : σ) : WittVector.map (rename_polynomial_tower K e) (exists_universal_support_polynomial p
      (fun _ : σ => n) (IntegralPolynomialModel.polynomial_coordinate_index K n σ) s) =
      exists_universal_support_polynomial p (fun _ : ι => n) (IntegralPolynomialModel.polynomial_coordinate_index K n ι) (e s) := by
    ext j
    simp only [WittVector.map_coeff, rename_polynomial_tower, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [map_universal_support_coeff, universal_polynomial_coeff_reindex]
  have key : (eventually_distance_bound_of_rationality p (fun _ : ι => n) K).toRingHom.comp (rename (map_relation_term_1 n e)).toRingHom =
      (rename_polynomial_tower K e).comp (eventually_distance_bound_of_rationality p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [rename_polynomial_tower, eventually_distance_bound_of_rationality, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, eventually_distance_bound_of_rationality, ev,
        aeval_X]
      rw [← WittVector.map_coeff (rename_polynomial_tower K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem torus_approximation_reindex {e : σ → ι} (he : Function.Injective e) (I : Mat_100 fun _ : σ => n)
    (A : IntegralPolynomialModel.polynomial_coordinate_index K n σ) :
    IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e (D p K I A) = D p K (Finsupp.mapDomain (map_relation_term_1 n e) I)
        (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e A) := by
  rw [model_map_eq_rename]
  change rename (map_relation_term_1 n e) ((eventually_distance_bound_of_rationality p _ K A).coeff I) = (eventually_distance_bound_of_rationality p _ K (rename (map_relation_term_1 n e) A)).coeff _
  rw [rename_polynomial_tower_compatibility]
  simp only [rename_polynomial_tower, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (relation_term_map_injective he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem rename_disjoint_average (e : σ → ι) (h : MvPolynomial σ K) :
    IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e (disjoint_average_norm_dist_bounds p _ K h) = disjoint_average_norm_dist_bounds p _ K (rename e h) := by
  rw [model_map_eq_rename]
  have key : (rename (map_relation_term_1 n e)).comp (disjoint_average_norm_dist_bounds p (fun _ : σ => n) K) =
      (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, rename_X, map_pow, universal_polynomial_coeff_reindex]
  exact DFunLike.congr_fun key h

private theorem monic_plane_model_pullback {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : WittCoordinateLift p κ
    (IntegralPolynomialModel.polynomial_coordinate_index K n σ))
    (r' : WittCoordinateLift p κ' (IntegralPolynomialModel.polynomial_coordinate_index K n ι)) (k : ℕ) (lie_bracket_eq_zero_of_ne : Function.Injective e')
    (hr : ∀ i, IntegralPolynomialModel.witt_congruent n (WittVector.map (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e).toRingHom (r i)) (r'
        (e' i))) :
    (w_arith.associated_submodule_2 p K n k r).map (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n e).toLinearMap ≤ w_arith.associated_submodule_2 p
        K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨hF₁, hF₂⟩ := Submodule.mem_inf.1 hF
  refine ⟨rename (map_relation_term_1 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_mem_weighted_submodule_1 p K lie_bracket_eq_zero_of_ne 1 1 (by rwa [Pi.one_comp])
  · exact rename_mem_weight_filtration_of_le p K lie_bracket_eq_zero_of_ne 1 k (by rwa [Pi.one_comp])
  · simp only [AlgHom.toLinearMap_apply]
    rw [eval_reindex_relation_terms, witt_rename_ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

theorem cartier_image_condition_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    IntegralPolynomialModel.witt_submodule_map_le_of_injective p K n := by
  intro σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (map_relation_term_1 n e) I, ?_, torus_approximation_reindex p K he I⟩,
    fun S _ _ x A => by rw [model_map_eq_rename]; exact eval_reindex_relation_terms p K e x A, rename_disjoint_average p K e,
    fun e' r r' k lie_bracket_eq_zero_of_ne hr => monic_plane_model_pullback p K e e' r r' k lie_bracket_eq_zero_of_ne hr⟩
  · rw [model_map_eq_rename]
    exact rename_mem_weight_filtration_of_le p K he τ γ hA
  · rw [relation_term_reindex, Pi.one_comp]

end ExplicitBounds_1.PolynomialDegreeBounds_1
