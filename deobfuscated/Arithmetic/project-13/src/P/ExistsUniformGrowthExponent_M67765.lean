import P.ValuationPowDegreeLeOfTotalDegreeLe_M23488
import P.PullbackLinearOperator_M34589
import P.ExistsValuationAdaptedCoordinates_M61759

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

def map_relation_term_1 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : RelationTerm fun _ : σ => n) : RelationTerm fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem relation_term_map_injective {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (map_relation_term_1 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : RelationTerm fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : RelationTerm fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem relation_term_reindex (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : Mat_100 fun _ : σ => n) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain (map_relation_term_1 n e) a) = finrank_adjoin_le_card_of_galois_labels p (ω ∘ e) a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : RelationTerm fun _ : ι => n) (c : ℕ) =>
      c • (ω i.1.1 * exists_monic_division_degree_bound p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem exists_support_preimage_of_rename {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (RelationTerm fun _ : σ => n) R} {b : Mat_100 fun _ : ι => n}
    (hb : b ∈ (rename (map_relation_term_1 n e) A).support) : ∃ a ∈ A.support, b =
        Finsupp.mapDomain (map_relation_term_1 n e) a := by
  classical
  rw [support_rename_of_injective (relation_term_map_injective he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem rename_mem_weight_filtration_of_le {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : AnalyticCoordinateData K n σ}
    (hA : A ∈ weight_filtration_1 p _ K (ω ∘ e) γ) : rename (map_relation_term_1 n e) A ∈ weight_filtration_1 p _ K ω γ := by
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename he hb
  rw [relation_term_reindex]
  exact mem_iff_support_weight_le.1 hA a ha

theorem rename_mem_weighted_submodule_1 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : AnalyticCoordinateData K n σ}
    (hA : A ∈ weighted_polynomial_submodule_1 p _ K (ω ∘ e) γ) : rename (map_relation_term_1 n e) A ∈ weighted_polynomial_submodule_1 p _ K ω γ := by
  refine mem_filtration_iff_support.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename he hb
  rw [relation_term_reindex]
  exact mem_filtration_iff_support.1 hA a ha

omit [Fact p.Prime] in
theorem universal_polynomial_coeff_reindex {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (map_relation_term_1 n e) ((exists_universal_support_polynomial p (fun _ : σ => n) R s).coeff j) =
        (exists_universal_support_polynomial p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem map_universal_support_coeff {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((exists_universal_support_polynomial p (fun _ : σ => n) R s).coeff j) =
        (exists_universal_support_polynomial p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem model_map_eq_rename (e : σ → ι) : pull p K n e = rename (map_relation_term_1 n e) := by
  refine algHom_ext fun v => ?_
  have wed_100 : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, wed_100, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem eval_reindex_relation_terms {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : WittCoordinateLift p ι S) (A : AnalyticCoordinateData K n σ) :
    ev K _ x (rename (map_relation_term_1 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem witt_rename_ev {κ : Type} (e : σ → ι) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n σ)) (F : AnalyticCoordinateData K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i =>
        WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def rename_polynomial_tower (e : σ → ι) : Pol_101 (AnalyticCoordinateData K n σ) (fun _ : σ => n) →+* Pol_101 (AnalyticCoordinateData K n ι) (fun _ : ι => n) :=
  (rename (R := AnalyticCoordinateData K n ι) (map_relation_term_1 n e)).toRingHom.comp
      (MvPolynomial.map (rename (R := K) (map_relation_term_1 n e)).toRingHom)

theorem rename_polynomial_tower_compatibility (e : σ → ι) (A : AnalyticCoordinateData K n σ) :
    eventually_distance_bound_of_rationality p _ K (rename (map_relation_term_1 n e) A) = rename_polynomial_tower K e (eventually_distance_bound_of_rationality p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (rename_polynomial_tower K e)
      (WittCoordinateLift.map (C : AnalyticCoordinateData K n σ →+* Pol_101 (AnalyticCoordinateData K n σ) (fun _ : σ => n))
      (exists_universal_support_polynomial p (fun _ : σ => n) K) s) = WittCoordinateLift.map (C : AnalyticCoordinateData K n ι →+* Pol_101 (AnalyticCoordinateData K n ι) (fun _ : ι => n))
      (exists_universal_support_polynomial p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [WittCoordinateLift.map, WittVector.map_coeff, rename_polynomial_tower, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, universal_polynomial_coeff_reindex]
  have h₂ : ∀ s : σ, WittVector.map (rename_polynomial_tower K e) (exists_universal_support_polynomial p (fun _ : σ => n) (AnalyticCoordinateData K n σ) s) =
      exists_universal_support_polynomial p (fun _ : ι => n) (AnalyticCoordinateData K n ι) (e s) := by
    intro s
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

theorem torus_approximation_reindex {e : σ → ι} (he : Function.Injective e) (I : Mat_100 fun _ : σ => n) (A : AnalyticCoordinateData K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (map_relation_term_1 n e) I) (pull p K n e A) := by
  rw [model_map_eq_rename]
  show rename (map_relation_term_1 n e) ((eventually_distance_bound_of_rationality p _ K A).coeff I) = (eventually_distance_bound_of_rationality p _ K (rename (map_relation_term_1 n e) A)).coeff _
  rw [rename_polynomial_tower_compatibility]
  simp only [rename_polynomial_tower, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (relation_term_map_injective he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem rename_disjoint_average [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (disjoint_average_norm_dist_bounds p _ K h) = disjoint_average_norm_dist_bounds p _ K (rename e h) := by
  rw [model_map_eq_rename]
  have key : (rename (map_relation_term_1 n e)).comp (disjoint_average_norm_dist_bounds p (fun _ : σ => n) K) =
      (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, rename_X, map_pow, universal_polynomial_coeff_reindex]
  exact DFunLike.congr_fun key h

theorem monic_plane_model_pullback {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : WittCoordinateLift p κ (AnalyticCoordinateData K n σ))
    (r' : WittCoordinateLift p κ' (AnalyticCoordinateData K n ι)) (k : ℕ) (lie_bracket_eq_zero_of_ne : Function.Injective e')
    (hr : ∀ i, w_arith.exists_symplectic_action_with_shift.Core.MonicPlaneModel n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (w_arith.associated_submodule_2 p K n k r).map (pull p K n e).toLinearMap ≤ w_arith.associated_submodule_2 p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (map_relation_term_1 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_mem_weighted_submodule_1 p K lie_bracket_eq_zero_of_ne 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact rename_mem_weight_filtration_of_le p K lie_bracket_eq_zero_of_ne 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [eval_reindex_relation_terms, witt_rename_ev]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

theorem w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.cartier_image_condition_1 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    w_arith.exists_symplectic_action_with_shift.cartier_image_condition.polynomial_elimination_condition_8 p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (map_relation_term_1 n e) I, ?_, fun A =>
      torus_approximation_reindex p K he I A⟩,
    fun S _ _ x A => by rw [model_map_eq_rename]; exact eval_reindex_relation_terms p K e x A, fun h => rename_disjoint_average p K e h,
    fun e' r r' k lie_bracket_eq_zero_of_ne hr => monic_plane_model_pullback p K e e' r r' k lie_bracket_eq_zero_of_ne hr⟩
  · rw [model_map_eq_rename]
    exact rename_mem_weight_filtration_of_le p K he τ γ hA
  · rw [relation_term_reindex, Pi.one_comp]

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

def relation_term_weight_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mat_100 dep) : ℕ :=
  Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) I

def bounded_adjoint_spans (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (Mat_100 dep) :=
  (finite_bounded_adjoint_span (p := p) (dep := dep) b).toFinset

def bou_104 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (Mat_100 dep) :=
  (bounded_adjoint_spans p dep t).filter fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def extend_analytic_coordinates {ζ : Type} (k : ℕ) (R : AnalyticCoordinateData K n ζ) : AnalyticCoordinateData K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((exists_universal_support_polynomial p (fun _ : Option ζ => n) K none).coeff
      0 ^ (n * (p ^ (n - 1) * k - relation_term_weight_2 p a)) *
    ev K _ (fun w => exists_universal_support_polynomial p (fun _ : Option ζ => n) K (some w) * witt_vector_shift n
        (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

end

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def witt_coordinate_span_1 {ι κ : Type} (w : ℝ) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) : Submodule K (AnalyticCoordinateData K n ι) :=
  (weighted_polynomial_subspace p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def coordinate_witt_vector : WittVector p (AnalyticCoordinateData K n (α ⊕ β)) := witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den

def extended_variable_polynomial : WittCoordinateLift p (α ⊕ β) (AnalyticCoordinateData K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -witt_vector_shift n (coordinate_witt_vector p K n den)

def exists_uniform_growth_exponent [Finite α] [Finite β] (t : ℕ) : AnalyticCoordinateData K n (α ⊕ β) →ₗ[K] AnalyticCoordinateData K n (α ⊕ β) :=
  ∑ I ∈ bou_104 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((coordinate_witt_vector p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - relation_term_weight_2 p I)) *
      ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

def witt_shift_product_teichmuller_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S),
  MonicPlaneModel n (D * witt_vector_shift n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def monomial_relation_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (AnalyticCoordinateData K n ι)),
  (∀ j < n, D.coeff j ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (witt_vector_shift n D).coeff j ∈ weight_filtration_1 p _ K ω
      (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-witt_vector_shift n D).coeff j ∈ weight_filtration_1 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def relation_coeff_weight_filtration : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ)
  (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      ∀ j < n,
    (coordinate_witt_vector p K n (β := β) den).coeff j ∈ weight_filtration_1 p _ K τ
        (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ weight_filtration_1 p _ K τ
        (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def weighted_witt_coordinate_span_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι κ : Type) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (i : κ)
  (Z : WittVector p (AnalyticCoordinateData K n ι)) (ω : ι → ℝ) (γ : ℝ),
      (∀ j < n, Z.coeff j ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ witt_coordinate_span_1 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * weight_filtration_1 p _ K ω
      (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def extended_variable_coeff_mem_filtered_span : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (extended_variable_polynomial p K n den num (.inr l)).coeff j ∈
      witt_coordinate_span_1 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * weight_filtration_1 p _ K 1
          (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def witt_coeff_filtration_of_monomial_relations : Prop := monomial_relation_condition → relation_coeff_weight_filtration → weighted_witt_coordinate_span_bound → extended_variable_coeff_mem_filtered_span

def cleared_monomial_sum_vanishes : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ)
  (A : AnalyticCoordinateData K n (α ⊕ β)),
  0 < n → sum_coordinate_data p K n (β := β) den ≠ 0 → A ∈ weight_filtration_1 p _ K 1 b → flag_vanishing_condition p K n den num A →
  ∑ I ∈ bounded_adjoint_spans p (fun _ : α ⊕ β => n) b, D p K I A * ((coordinate_witt_vector p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - relation_term_weight_2 p I)) * ev K _ (extended_variable_polynomial p K n den num)
        (monomial I 1)) = 0

def monomial_vanishing_of_elimination : Prop := witt_shift_product_teichmuller_condition → cleared_monomial_sum_vanishes

def witt_operator_pull_mul : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ)
  (N : AnalyticCoordinateData K n α) (A : AnalyticCoordinateData K n (α ⊕ β)),
  exists_uniform_growth_exponent p K n den num t (pull p K n .inl N * A) =
      pull p K n .inl N * exists_uniform_growth_exponent p K n den num t A

def witt_operator_one_eq_den_pow : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ),
      0 < n → 0 < t →
  exists_uniform_growth_exponent p K n den num t 1 = sum_coordinate_data p K n (β := β) den ^ (n * t)

def polynomial_reduction_condition_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : AnalyticCoordinateData K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      A ∈ weight_filtration_1 p _ K τ γ →
    exists_uniform_growth_exponent p K n den num t A ∈ weight_filtration_1 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def polynomial_elimination_property_6 : Prop := monomial_relation_condition → relation_coeff_weight_filtration → polynomial_reduction_condition_26

def witt_denominator_weight_filtration_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → sum_coordinate_data p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : AnalyticCoordinateData K n (α ⊕ β)), t ≤ b → A ∈ weight_filtration_1 p _ K 1 b → flag_vanishing_condition p K n den num A →
    sum_coordinate_data p K n (β := β) den ^ (n * (b - t)) * exists_uniform_growth_exponent p K n den num t A ∈
      wronskian_bounds_of_group_data p K n t b (rel p K n den num) * weight_filtration_1 p _ K 1 (b + n * c * b : ℕ)

def witt_filtration_condition_1 : Prop := cleared_monomial_sum_vanishes → extended_variable_coeff_mem_filtered_span → relation_coeff_weight_filtration → witt_denominator_weight_filtration_condition

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

theorem polynomial_relation_in_prime_char (hE : witt_shift_product_teichmuller_condition) (hD : monomial_relation_condition) (hR : relation_coeff_weight_filtration)
    (hW : weighted_witt_coordinate_span_bound)
    (hC : witt_coeff_filtration_of_monomial_relations) (hT : monomial_vanishing_of_elimination) (hP : witt_operator_pull_mul) (h1 : witt_operator_one_eq_den_pow)
    (h_loc_13804 : polynomial_elimination_property_6) (hRT : witt_filtration_condition_1) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), finite_pair_condition p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_loc_16210
  exact ⟨exists_uniform_growth_exponent p K n den num t, fun N A => hP p K n α β den num t N A,
      h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => h_loc_13804 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum h_loc_16210 b A
        hb hA hV⟩

theorem valuation_criterion_of_polynomial_bounds_1
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), finite_pair_condition p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), witt_weight_filtration_derivative_bound p K n)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), witt_coordinate_filtered_span_condition p K n)
    (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), polynomial_elimination_condition_8 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), chart_good_locus p K n) : GrowthDualityHypotheses :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n,
      hC p K n⟩

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

theorem polynomial_substitution_condition_holds_1 : witt_coeff_filtration_of_monomial_relations := by
  intro hInv lattice_period_condition_holds h_loc_16911 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (coordinate_witt_vector p K n (β := β) den).coeff j ∈
      weight_filtration_1 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (lattice_period_condition_holds p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have int_109 := fun j hj => (hInv p K n (α ⊕ β) 1 c (coordinate_witt_vector p K n (β := β) den) hD j hj).2
  exact h_loc_16911 p K n (α ⊕ β) β (rel p K n den num) l (-witt_vector_shift n (coordinate_witt_vector p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) int_109 j hj

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

end

end
