import P.MemBinaryPadicWeightFiltrationOfLe_M92024
import P.WittCoordinateEqFrobeniusPow_M25719
import P.TotalDegreeXLeOne_M83430
import P.MemBinaryWeightFiltrationOfLe_M67784
import P.IntegralPolynomialModelProperty_M85731
import P.MemBinaryPadicWeightFiltrationOfLe_M50092

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open IntegralPolynomialModel (polynomial_coordinate_index witt_vector_mv_polynomial_eval torus_approximation_of_linear_maps sum_variable_polynomial vanishes_on_witt_graph)

section PrimeFamilyCompatibility

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private def constant_arity_term {ι : Type} (hn : 0 < n) (l : ι) : RelationTerm fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
private theorem universal_polynomial_coeff_zero {ι : Type} (hn : 0 < n) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 = X (constant_arity_term hn l) := by
  simp [exists_universal_support_polynomial, hn, constant_arity_term]

omit [Fact p.Prime] in
private theorem eval_universal_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : WittCoordinateLift p ι S) (l : ι) : ev K _ x ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [universal_polynomial_coeff_zero hn]
  exact ev_variable (K := K) x _

theorem eval_witt_coordinate {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : WittCoordinateLift p ι S) (l : ι) : ev K _ x (integral_model_variable p K n l) = witt_ghost_component p n S (x l) := by
  rw [integral_model_variable, map_pow, eval_universal_coeff_zero hn, witt_coordinate_eq_frobenius_pow]

theorem coordinate_weight_bound {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    integral_model_variable p K n l ∈ weight_filtration_1 p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [integral_model_variable, universal_polynomial_coeff_zero hn, X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [exists_monic_division_degree_bound, constant_arity_term, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem coordinate_mem_weight_filtration_1 {ι : Type} (hn : 0 < n) (l : ι) :
    integral_model_variable p K n l ∈ weight_filtration_1 p (fun _ : ι => n) K 1 1 :=
  coordinate_weight_bound hn 1 l

theorem mem_weight_filtration_of_le_3 {ι : Type} {ω : ι → ℝ} {A : polynomial_coordinate_index K n ι} {c t₀ : ℝ}
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ weighted_polynomial_subspace p _ K 1 c) : A ∈ weight_filtration_1 p _ K ω (t₀ * c) := by
  refine Alg_101.meb_100 (ω' := fun _ => t₀) hω le_rfl
    (mem_iff_support_weight_le.2 fun a ha => le_of_eq ?_)
  rw [← mem_weighted_polynomial_subspace_iff.1 h a ha]
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem witt_evaluation_constant_coefficient {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (e : α → ι) (x : WittCoordinateLift p ι S) (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (witt_vector_mv_polynomial_eval p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (witt_vector_mv_polynomial_eval p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff]
    · simp [witt_vector_mv_polynomial_eval, eval_universal_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem witt_eval_specialize {γ α S : Type} [CommRing S] [Algebra K S]
    (c : γ → WittVector p K) (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    witt_vector_mv_polynomial_eval p K x (specialize c F) =
      eval_sum_vars (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (witt_vector_mv_polynomial_eval p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      eval_sum_vars (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [witt_vector_mv_polynomial_eval, eval_sum_vars]
  exact DFunLike.congr_fun h F

theorem eval_witt_eq_aeval_frobenius {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : WittCoordinateLift p ι S) (h : MvPolynomial ι K) :
    ev K _ x (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K h) = aeval (fun l => witt_ghost_component p n S (x l)) h := by
  have : (ev K _ x).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K) = aeval fun l => witt_ghost_component p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, aeval_X]
    exact eval_witt_coordinate hn x l
  exact DFunLike.congr_fun this h

theorem coeff_pow_mem_weight_filtration [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weight_filtration_1 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((witt_ghost_component p n (polynomial_coordinate_index K n α)).comp
          (WittVector.map (algebraMap K (polynomial_coordinate_index K n α))))
        (fun a => integral_model_variable p K n a) F := by
    rw [← witt_coordinate_eq_frobenius_pow, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((witt_ghost_component p n (polynomial_coordinate_index K n α)).comp
      (WittVector.map (algebraMap K (polynomial_coordinate_index K n α)))) (F.coeff a) =
        C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [witt_coordinate_eq_frobenius_pow, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le
    (ExplicitBounds_1.PolynomialElimination_2.fin_prod_mem_weight_filtration_mul _ _ (fun l => (a l : ℝ) * 1)
      fun l _ => pow_mem_weight_filtration_4 (coordinate_mem_weight_filtration_1 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

end PrimeFamilyCompatibility

section Homogenize

variable {K : Type} [Field K] {σ : Type}

def exists_homogeneous_extension (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

private theorem degree_le_mul_of_mem_support {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ} (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem homogenize_is_homogeneous {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) : (exists_homogeneous_extension e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degree_le_mul_of_mem_support he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_weighted_homogenization_1 {S : Type} [CommRing S] [Algebra K S] {e : ℕ}
    {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S)
    (hx : ∀ l, x (some l) = x none * t l) : aeval x (exists_homogeneous_extension e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [exists_homogeneous_extension, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degree_le_mul_of_mem_support he ha
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
    Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogeneous_extension_ne_zero_1 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    (h0 : h ≠ 0) : exists_homogeneous_extension e h ≠ 0 := by
  intro H
  have := aeval_weighted_homogenization_1 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
    (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm

end Homogenize

section System

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem witt_evaluation_lift_existence {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : polynomial_coordinate_index K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : WittCoordinateLift p (α ⊕ β) S),
      (witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) den * x (.inr l) =
        witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    vanishes_on_witt_graph p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have is_unit_of_matrix_base_change : ∀ F, witt_vector_mv_polynomial_eval p K (WittCoordinateLift.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) F) := by
    intro F
    have : witt_vector_mv_polynomial_eval p K (WittCoordinateLift.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff]
      · simp [witt_vector_mv_polynomial_eval, WittCoordinateLift.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (WittCoordinateLift.map (j : S →+* AlgebraicClosure S) x)
    (by rw [is_unit_of_matrix_base_change, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, ← hrel l, map_mul]; rfl)
  rw [← map_coordinate_eval] at key
  exact hj (by rw [key, map_zero])

theorem cancel_inverse_factors {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem witt_coeff_zero_ne_zero_of_mul_eq_one {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem torsion_translate_injective {σ ν φ : Type} :
    Function.Injective (polynomial_index_family.exists_torsion_scalar_translate (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [polynomial_index_family.exists_torsion_scalar_translate]

def optional_variable_index_1 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Option ζ → polynomial_index_family ι φ ⊕ polynomial_index_type_of_two_types ζ φ
  | none => .inl (polynomial_index_family.exists_denominator_of_polynomial_relation f s)
  | some i => .inr (some (f, s, i))

theorem variable_inclusion_injective {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (optional_variable_index_1 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [optional_variable_index_1]

variable (p K n) {ι ζ φ : Type} [Fintype φ]

def extend_coordinate_data (j : Fin 4) (s : Bool) (R' : φ → polynomial_coordinate_index K n (Option ζ)) :
    polynomial_coordinate_index K n (polynomial_index_family ι φ ⊕ polynomial_index_type_of_two_types ζ φ) :=
  ∑ f, integral_model_variable p K n (.inl (.inr (.inl (f, j)))) * torus_approximation_of_linear_maps p K n (optional_variable_index_1 s f) (R' f)

def extend_coordinate_data_1 (R' : φ → polynomial_coordinate_index K n (Option ζ)) :
    polynomial_coordinate_index K n (polynomial_index_family ι φ ⊕ polynomial_index_type_of_two_types ζ φ) :=
  integral_model_variable p K n (.inl (.inr (.inr 1))) * extend_coordinate_data p K n 2 true R'

def combine_coordinate_data (R' : φ → polynomial_coordinate_index K n (Option ζ)) :
    polynomial_coordinate_index K n (polynomial_index_family ι φ ⊕ polynomial_index_type_of_two_types ζ φ) :=
  extend_coordinate_data p K n 3 false R' + integral_model_variable p K n (.inr none) * extend_coordinate_data p K n 2 true R'

def lift_analytic_coordinates {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ polynomial_index_family (σ ⊕ ν) φ) ℤ) (A' : polynomial_coordinate_index K n (Option σ)) :
    polynomial_coordinate_index K n (polynomial_index_family (σ ⊕ ν) φ) :=
  (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    torus_approximation_of_linear_maps p K n polynomial_index_family.exists_torsion_scalar_translate A'

end System

theorem polynomial_numerator_substitution {γ σ ν ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ polynomial_index_family (σ ⊕ ν) φ) ℤ)
    (num : polynomial_index_type_of_two_types ζ φ → MvPolynomial (Option γ ⊕ polynomial_index_family (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : CompatiblePolynomialPresentation 𝒜 (n * k) e den cof num) :
    ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), (∀ g, c' (some g) = c' none * c g) →
      ∀ (m : ℕ) (Q A : Fin m → polynomial_coordinate_index (PrimeLocalAnalysis.padic_matrix_set_transform p) n σ)
        (R : Fin m → φ → polynomial_coordinate_index (PrimeLocalAnalysis.padic_matrix_set_transform p) n ζ) (h : MvPolynomial σ (PrimeLocalAnalysis.padic_matrix_set_transform p)),
        h ≠ 0 → h.totalDegree ≤ e → disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i →
      (∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧
        ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k ∧ 𝒜.uniform_atlas_condition p n c f (Q i) (R i f)) →
      ∀ (τ : polynomial_index_family (σ ⊕ ν) φ ⊕ polynomial_index_type_of_two_types ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (polynomial_index_family.exists_denominator_of_polynomial_relation f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
          ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ k', witt_polynomial_weight_bound p _ n (specialize c' den) (fun l => specialize c' (num l))
        polynomial_index_family.exists_torsion_scalar_translate (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e
        k'' := by
  classical
  obtain ⟨h_arg_6635, h_loc_15881, -⟩ := specialization_degree_and_height (Option γ) (polynomial_index_family (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + h_arg_6635, fun p _ c' c hc m Q A R h h0 he h_loc_16210 h_le_1577 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, positive_matrix_family_data, h_loc_20170⟩ := integral_polynomial_model_property p (PrimeLocalAnalysis.padic_matrix_set_transform p) n
  choose R' hR' using fun i f => h_loc_20170 k (R i f) hn ((h_le_1577 i).2 f).1
  choose A' hA' using fun i => h_loc_20170 k (A i) hn (h_le_1577 i).1
  have hk : ((n * k + 2 + h_arg_6635 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have lie_103 : (0 : ℝ) ≤ h_arg_6635 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_1137 : ∀ i f b, torus_approximation_of_linear_maps p _ n (optional_variable_index_1 (ι := σ ⊕ ν) b f) (R' i f) ∈
      weight_filtration_1 p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (positive_matrix_family_data _ (variable_inclusion_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (hR' i f).1)
  have h_loc_17797 : ∀ i j b, extend_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weight_filtration_1 p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_1137 i f b)
  have h_loc_3702 : ∀ i f, torus_approximation_of_linear_maps p _ n (optional_variable_index_1 (ι := σ ⊕ ν) true f) (R' i f) ∈
      weight_filtration_1 p (fun _ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (positive_matrix_family_data _ (variable_inclusion_injective true f)).1 τ _ _ (mem_weight_filtration_of_le_3 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
      (x : WittCoordinateLift p (polynomial_index_family (σ ⊕ ν) φ ⊕ polynomial_index_type_of_two_types ζ φ) S),
      (witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        witt_vector_mv_polynomial_eval p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (extend_coordinate_data_1 p _ n (R' i) -
        integral_model_variable p _ n (.inl (.inr (.inr 0))) * combine_coordinate_data p _ n (R' i)) = 0) ∧
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (sum_variable_polynomial p _ n (β := polynomial_index_type_of_two_types ζ φ) (specialize c' den) *
          disjoint_average_norm_dist_bounds p _ _ (rename (fun s => Sum.inl (polynomial_index_family.exists_torsion_scalar_translate s)) (exists_homogeneous_extension e h)) -
        ∑ i, torus_approximation_of_linear_maps p _ n Sum.inl (lift_analytic_coordinates p _ n c' cof (A' i)) * extend_coordinate_data_1 p _ n (R' i)) =
        0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    simp only [witt_eval_specialize] at h0 hrel
    set cS : Option γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c' g)
    set cc : γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
    have hden : IsUnit (eval_sum_vars cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨h_arg_681, h_loc_3586⟩ := hN.exists_left_inv
    have h_loc_23925 : h_arg_681 * x (.inl (.inl none)) = 1 := h_loc_3586
    set t : σ ⊕ ν → WittVector p S := fun l => h_arg_681 * x (.inl (.inl (some l)))
    have h_loc_15872 : ∀ g, cS (some g) = cS none * cc g := fun g => by
      simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_loc_23925
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -eval_sum_vars cc t (𝒜.W.coeff 0) with h_arg_6060
    have hΘ : eval_parameter_polynomial cc t Θ 𝒜.W = 0 := by
      rw [eval_parameter_polynomial, 𝒜.monic.eq_X_add_C hW]
      simp [h_arg_6060]
    obtain ⟨hunit, local_valuation_transfer_of_variable_family, h_loc_8005⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_loc_15872 ht hΘ
    obtain ⟨-, -, hD, hB, h_loc_6260, -, -⟩ := hunit.1 hden
    obtain ⟨hz, number_field_polynomial_4⟩ := (h_loc_8005 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz number_field_polynomial_4 local_valuation_transfer_of_variable_family h_loc_6260
    obtain ⟨h_loc_9331, h_mem_583⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (Q i) =
        witt_ghost_component p n S (h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.β f)) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _
              (fun j => h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((h_le_1577 i).2 f).2 S t Θ _ _ (witt_coeff_zero_ne_zero_of_mul_eq_one hD) hΘ
        (fun j => cancel_inverse_factors h_mem_583 _) (cancel_inverse_factors h_mem_583 _)
    have h_loc_10036 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (polynomial_index_family.exists_denominator_of_polynomial_relation f b)) * (h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f j)) :=
            fun f b j => by
      linear_combination h_loc_9331 * hz f b j - x (.inr (some (f, b, j))) * h_mem_583
    have h_loc_16840 : ∀ i f b, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (torus_approximation_of_linear_maps p _ n (optional_variable_index_1 b f) (R' i f)) =
        witt_ghost_component p n S (x (.inl (polynomial_index_family.exists_denominator_of_polynomial_relation f b))) ^ (n * k) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun j => h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f j)) (R i f) :=
      fun i f b => by
      rw [(positive_matrix_family_data _ (variable_inclusion_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ optional_variable_index_1 b f) _ (witt_coeff_zero_ne_zero_of_mul_eq_one (h_loc_6260 f b))
        (fun j => h_loc_10036 f b j)
    have hd : witt_ghost_component p n S h_loc_9331 * witt_ghost_component p n S (eval_sum_vars cc t 𝒜.D) = 1 := by
      rw [← map_mul, h_mem_583, map_one]
    have constraint_indicator_product : ∀ i f b, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (torus_approximation_of_linear_maps p _ n (optional_variable_index_1 b f) (R' i f)) *
        witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) =
          witt_ghost_component p n S (x (.inl (polynomial_index_family.exists_denominator_of_polynomial_relation f b))) ^ (n * k) *
          witt_ghost_component p n S (eval_sum_vars cc t 𝒜.D) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _
              (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
      rw [h_loc_16840, hQ i f, map_mul]
      linear_combination -(witt_ghost_component p n S (x (.inl (polynomial_index_family.exists_denominator_of_polynomial_relation f b))) ^ (n * k) *
        witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun j => h_loc_9331 * eval_parameter_polynomial cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (torus_approximation_of_linear_maps p _ n (optional_variable_index_1 b f) (R' i f))) *
          ∏ f, witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) =
        witt_ghost_component p n S (triple_coordinate_term (n * k) (x ∘ Sum.inl) (eval_sum_vars cc t 𝒜.D)
          (fun f => eval_parameter_polynomial cc t Θ (𝒜.β f)) j b) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [triple_coordinate_term, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f'))) * constraint_indicator_product i f b
    have height_bound_prod : ∏ f, witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (witt_ghost_component p n S)).ne_zero
    have h_loc_3845 := congrArg (witt_ghost_component p n S) number_field_polynomial_4
    have h_loc_7666 := congrArg (witt_ghost_component p n S) local_valuation_transfer_of_variable_family
    simp only [map_mul, map_add, map_pow, map_prod] at h_loc_3845 h_loc_7666
    have h_loc_12600 : ∀ i (j : Fin 4) b,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (extend_coordinate_data p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, witt_ghost_component p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (torus_approximation_of_linear_maps p _ n (optional_variable_index_1 b f) (R' i f)) :=
              fun i j b => by
      simp only [extend_coordinate_data, map_sum, map_mul, eval_witt_coordinate hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, extend_coordinate_data_1, combine_coordinate_data, map_mul, map_add, map_mul, h_loc_12600, h_loc_12600,
        eval_witt_coordinate hn, eval_witt_coordinate hn, eval_witt_coordinate hn]
      refine (mul_left_inj' height_bound_prod).1 ?_
      rw [zero_mul]
      linear_combination witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        witt_ghost_component p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        witt_ghost_component p n S (x (.inl (.inr (.inr 0)))) * witt_ghost_component p n S (x (.inr none)) * hL i 2 true +
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (Q i) * h_loc_3845
    ·
      have h_loc_17985 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x
          (sum_variable_polynomial p _ n (β := polynomial_index_type_of_two_types ζ φ) (specialize c' den)) =
          witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) den) := by
        rw [sum_variable_polynomial, map_pow, witt_evaluation_constant_coefficient hn Sum.inl,
            witt_eval_specialize]
        rfl
      have h_loc_13085 := eval_witt_eq_aeval_frobenius (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hn (fun l => t (.inl l)) h
      have h_loc_6965 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : polynomial_index_family (σ ⊕ ν) φ ⊕ polynomial_index_type_of_two_types ζ φ => n) x
          (disjoint_average_norm_dist_bounds p _ _ (rename (fun s => Sum.inl (polynomial_index_family.exists_torsion_scalar_translate s)) (exists_homogeneous_extension e h))) =
          witt_ghost_component p n S (x (.inl (.inl none))) ^ e *
            ∑ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) *
              ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (Q i) := by
        rw [eval_witt_eq_aeval_frobenius hn, aeval_rename, aeval_weighted_homogenization_1 he _ (fun l => witt_ghost_component p n S (t (.inl l)))
          (fun l => by
            change witt_ghost_component p n S (x (.inl (.inl (some (.inl l))))) =
              witt_ghost_component p n S (x (.inl (.inl none))) * witt_ghost_component p n S (t (.inl l))
            rw [ht', map_mul])]
        rw [← h_loc_13085, h_loc_16210, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x
          (torus_approximation_of_linear_maps p _ n Sum.inl (lift_analytic_coordinates p _ n c' cof (A' i))) =
          witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) cof) *
            (witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(positive_matrix_family_data _ Sum.inl_injective).2.2.1, lift_analytic_coordinates, map_mul, map_pow,
          witt_evaluation_constant_coefficient hn (fun a => a), (positive_matrix_family_data _ torsion_translate_injective).2.2.1,
          witt_eval_specialize, (hA' i).2.2 S ((x ∘ Sum.inl) ∘ polynomial_index_family.exists_torsion_scalar_translate)
            (fun l => t (.inl l)) (witt_coeff_zero_ne_zero_of_mul_eq_one hN) (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, h_loc_17985, h_loc_6965, map_sum]
      simp only [map_mul, hAv, extend_coordinate_data_1, eval_witt_coordinate hn, h_loc_12600]
      refine (mul_left_inj' height_bound_prod).1 ?_
      rw [zero_mul]
      have hs : (∑ i, witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) cof) *
            (witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i)) *
            (witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, witt_ghost_component p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (torus_approximation_of_linear_maps p _ n (optional_variable_index_1 true f) (R' i f)))) *
            ∏ f, witt_ghost_component p n S (eval_parameter_polynomial cc t Θ (𝒜.β f)) =
          witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) cof) * witt_ghost_component p n S (x (.inl (.inl none))) ^
            (n * k) * witt_ghost_component p n S (x (.inl (.inr (.inr 1)))) *
            witt_ghost_component p n S (triple_coordinate_term (n * k) (x ∘ Sum.inl) (eval_sum_vars cc t 𝒜.D)
              (fun f => eval_parameter_polynomial cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) *
              ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (witt_ghost_component p n S (eval_sum_vars cS (x ∘ Sum.inl) cof) *
          witt_ghost_component p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) *
          witt_ghost_component p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (A i) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t (.inl l)) (Q i)) * h_loc_7666 - hs
  refine ⟨m, fun i => extend_coordinate_data_1 p _ n (R' i), fun i => combine_coordinate_data p _ n (R' i),
    fun i => lift_analytic_coordinates p _ n c' cof (A' i), exists_homogeneous_extension e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogeneous_extension_ne_zero_1 he h0, homogenize_is_homogeneous he,
    witt_evaluation_lift_existence fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_weight_bound hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weight_filtration_add_2 (mem_binary_padic_weight_filtration_of_le (coordinate_weight_bound hn τ _) (hτ f).2.1) (h_loc_3702 i f))) (le_of_eq ?_)
    ring
  · exact mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 i 2 true)) (by linarith)
  · exact add_mem (mem_binary_padic_weight_filtration_of_le (h_loc_17797 i 3 false) (by linarith))
      (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 i 2 true)) (by linarith))
  · refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coeff_pow_mem_weight_filtration hn _)
      ((positive_matrix_family_data _ torsion_translate_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (hA' i).1))) ?_
    have := h_loc_15881 (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ h_arg_6635 := by exact_mod_cast this
    linarith
  · exact witt_evaluation_lift_existence fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
